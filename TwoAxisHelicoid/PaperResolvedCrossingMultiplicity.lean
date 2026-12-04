import TwoAxisHelicoid.PaperCompactMultipleCurveResolution
import Mathlib.Data.Set.Card

/-! Multiplicity of the actual parametrized branches after an ordinary crossing is smoothed. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology
open scoped Topology ContDiff Manifold

/-- Points attained by distinct parameters, including two different components. -/
def spinCurveMultipleImage {X Y : Type*} (A : X → Y) : Set Y :=
  {p | ∃ a b, a ≠ b ∧ A a = p ∧ A b = p}

private theorem multipleImage_sum {X Z Y : Type*} (f : X → Y) (g : Z → Y)
    (sep : ∀ a b, f a ≠ g b) :
    spinCurveMultipleImage (Sum.elim f g) = spinCurveMultipleImage f ∪ spinCurveMultipleImage g := by
  ext p
  constructor
  · rintro ⟨a,b,ne,ea,eb⟩
    cases a with
    | inl a =>
      cases b with
      | inl b => exact Or.inl ⟨a,b,fun h=>ne (congrArg Sum.inl h),ea,eb⟩
      | inr b => exact (sep a b (ea.trans eb.symm)).elim
    | inr a =>
      cases b with
      | inl b => exact (sep b a (eb.trans ea.symm)).elim
      | inr b => exact Or.inr ⟨a,b,fun h=>ne (congrArg Sum.inr h),ea,eb⟩
  · rintro (⟨a,b,ne,ea,eb⟩|⟨a,b,ne,ea,eb⟩)
    · exact ⟨Sum.inl a,Sum.inl b,fun h=>ne (Sum.inl.inj h),ea,eb⟩
    · exact ⟨Sum.inr a,Sum.inr b,fun h=>ne (Sum.inr.inj h),ea,eb⟩

private theorem multipleImage_of_inj {X Y : Type*} (f : X → Y) (inj : Function.Injective f) :
    spinCurveMultipleImage f = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro p ⟨a,b,ne,ea,eb⟩
  exact ne (inj (ea.trans eb.symm))

def spinCutExterior {X : Type*} (i j : ℝ → X) (δ : ℝ) : Set X :=
  (i '' Ioo (-2*δ) (2*δ) ∪ j '' Ioo (-2*δ) (2*δ))ᶜ

/-- Each seam endpoint belongs to the retained exterior. We consequently use open
parameter intervals for the two new branches, counting each seam endpoint exactly once. -/
def spinResolvedMap {X Y : Type*} (A : X → Y) (B : Set X) (f g : ℝ → Y) :
    B ⊕ (Ioo (-1:ℝ) 2 ⊕ Ioo (-1:ℝ) 2) → Y :=
  Sum.elim (fun a=>A a.val) (Sum.elim (fun t=>f t.val) (fun t=>g t.val))

private theorem retained_multiple_image {X Y : Type*} (A : X → Y) (B : Set X) (p : Y)
    (exc : ∀ a∈B,A a ≠ p)
    (keep : ∀ a,A a ∈ spinCurveMultipleImage A → A a ≠ p → a∈B) :
    spinCurveMultipleImage (fun a : B=>A a.val) = spinCurveMultipleImage A \ {p} := by
  ext q
  constructor
  · rintro ⟨a,b,ne,ea,eb⟩
    exact ⟨⟨a.val,b.val,fun h=>ne (Subtype.ext h),ea,eb⟩,fun h=>exc a.val a.property (ea.trans h)⟩
  · rintro ⟨hq,ne⟩
    obtain ⟨a,b,ab,ea,eb⟩ := hq
    have haq : A a∈spinCurveMultipleImage A := ea ▸ ⟨a,b,ab,ea,eb⟩
    have hbq : A b∈spinCurveMultipleImage A := eb ▸ ⟨a,b,ab,ea,eb⟩
    exact ⟨⟨a,keep a haq (fun e=>ne (ea.symm.trans e))⟩,
      ⟨b,keep b hbq (fun e=>ne (eb.symm.trans e))⟩,fun h=>ab (congrArg Subtype.val h),ea,eb⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

omit [IsManifold 𝓘(ℂ) ω Y] in
private theorem resolved_multiple_image {X : Type} (A : X → Y) (B : Set X)
    {u v : ℝ → Y} {W : Set Y} (R : SurfaceCrossingResolution u v W)
    (avoid : ∀ t∈Ioo (-1:ℝ) 2,∀ a∈B,R.first t ≠ A a ∧ R.second t ≠ A a) :
    spinCurveMultipleImage (spinResolvedMap A B R.first R.second) =
    spinCurveMultipleImage (fun a : B=>A a.val) := by
  let f := fun t : Ioo (-1:ℝ) 2 => R.first t.val
  let g := fun t : Ioo (-1:ℝ) 2 => R.second t.val
  have fi : Function.Injective f := fun s t h=>Subtype.ext
    (R.first_injective (Ioo_subset_Icc_self s.property) (Ioo_subset_Icc_self t.property) h)
  have gi : Function.Injective g := fun s t h=>Subtype.ext
    (R.second_injective (Ioo_subset_Icc_self s.property) (Ioo_subset_Icc_self t.property) h)
  have fg (s t : Ioo (-1:ℝ) 2) : f s ≠ g t := by
    intro same
    exact Set.disjoint_left.mp R.disjoint ⟨s.val,Ioo_subset_Icc_self s.property,same⟩
      ⟨t.val,Ioo_subset_Icc_self t.property,rfl⟩
  change spinCurveMultipleImage (Sum.elim (fun a : B=>A a.val) (Sum.elim f g)) = _
  have extsep (a : B) (t : Ioo (-1:ℝ) 2 ⊕ Ioo (-1:ℝ) 2) : A a.val ≠ Sum.elim f g t := by
    cases t with
    | inl t => exact (avoid _ t.property _ a.property).1.symm
    | inr t => exact (avoid _ t.property _ a.property).2.symm
  rw [multipleImage_sum _ _ extsep,multipleImage_sum _ _ fg,multipleImage_of_inj f fi,
    multipleImage_of_inj g gi,Set.union_empty,Set.union_empty]

/-- Smoothing an ordinary transverse double point removes exactly that value from
the multiple-image set. The scale can be chosen arbitrarily small. -/
theorem compact_crossing_resolution_erases_multiple_point
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space Y]
    (A : C(X,Y)) (i j : ℝ → X)
    (opArcs : ∀ ε>0,IsOpen (i '' Ioo (-ε) ε ∪ j '' Ioo (-ε) ε))
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (A ∘ i)) (hv : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (A ∘ j))
    (cross : A (i 0)=A (j 0)) (diff : i 0 ≠ j 0)
    (fiber : ∀ x,A x=A (i 0) → x=i 0 ∨ x=j 0)
    (fin : (spinCurveMultipleImage A).Finite)
    (W : TopologicalSpace.Opens Y) (cw : A (i 0)∈W) (upper : ℝ) (up : 0<upper)
    (transverse : crossingDeterminant (deriv (chartAt ℂ (A (i 0)) ∘ (A ∘ i)) 0)
      (deriv (chartAt ℂ (A (i 0)) ∘ (A ∘ j)) 0) ≠ 0) :
    ∃ R : SurfaceCrossingResolution (A ∘ i) (A ∘ j) W, R.scale < upper ∧
      let F := spinResolvedMap A (spinCutExterior i j R.scale) R.first R.second
      spinCurveMultipleImage F = spinCurveMultipleImage A \ {A (i 0)} ∧
      (spinCurveMultipleImage F).ncard + 1 = (spinCurveMultipleImage A).ncard := by
  let p := A (i 0)
  let U : Set Y := (spinCurveMultipleImage A \ {p})ᶜ
  have ou : IsOpen U := (fin.sdiff (t := ({p} : Set Y))).isClosed.isOpen_compl
  have pu : p ∈ U := fun z=>z.2 rfl
  have h₁ : (A ∘ i) ⁻¹' U ∈ 𝓝 (0:ℝ) := hu.continuous.continuousAt (ou.mem_nhds pu)
  have h₂ : (A ∘ j) ⁻¹' U ∈ 𝓝 (0:ℝ) :=
    hv.continuous.continuousAt (ou.mem_nhds (show A (j 0)∈U from cross ▸ pu))
  obtain ⟨ε,ep,near⟩ := Metric.mem_nhds_iff.mp (inter_mem h₁ h₂)
  obtain ⟨R,small,avoid⟩ := CompactCrossing.compact_source_two_branch_resolution
    A i j opArcs hu hv cross fiber W cw (min upper (ε/3)) (lt_min up (by positivity)) transverse
  have se := small.trans_le (min_le_right _ _)
  have loc (s : ℝ) (h : s ∈ Ioo (-2*R.scale) (2*R.scale)) : A (i s)∈U ∧ A (j s)∈U := by
    apply near
    rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
    constructor <;> linarith [h.1,h.2]
  have z : (0:ℝ)∈Ioo (-2*R.scale) (2*R.scale) := ⟨by linarith [R.scale_pos],by linarith [R.scale_pos]⟩
  let B := spinCutExterior i j R.scale
  have exc (a : X) (ha : a∈B) (h : A a=p) : False := by
    rcases fiber a h with rfl|rfl
    · exact ha (Or.inl ⟨0,z,rfl⟩)
    · exact ha (Or.inr ⟨0,z,rfl⟩)
  have keep (a : X) (ha : A a∈spinCurveMultipleImage A) (ne : A a≠p) : a∈B := by
    rintro (⟨s,hs,rfl⟩|⟨s,hs,rfl⟩)
    · exact (loc s hs).1 ⟨ha,ne⟩
    · exact (loc s hs).2 ⟨ha,ne⟩
  have exactSet := (resolved_multiple_image A B R avoid).trans (retained_multiple_image A B p exc keep)
  refine ⟨R,small.trans_le (min_le_left _ _),exactSet,?_⟩
  change (spinCurveMultipleImage (spinResolvedMap A B R.first R.second)).ncard+1 = _
  rw [exactSet]
  have pm : p∈spinCurveMultipleImage A := ⟨i 0,j 0,diff,rfl,cross.symm⟩
  have ins : insert p (spinCurveMultipleImage A \ {p}) = spinCurveMultipleImage A := by
    ext q
    by_cases h : q=p
    · subst q
      simp [pm]
    · simp [h]
  calc
    _ = (insert p (spinCurveMultipleImage A \ {p})).ncard :=
      (Set.ncard_insert_of_notMem (by simp) (fin.sdiff (t := ({p} : Set Y)))).symm
    _ = _ := congrArg Set.ncard ins

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_crossing_resolution_erases_multiple_point
