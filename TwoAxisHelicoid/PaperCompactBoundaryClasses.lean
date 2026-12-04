import TwoAxisHelicoid.PaperGeneralSpinHomologyClauses
import TwoAxisHelicoid.PaperSpinUnparametrizedCircle
import TwoAxisHelicoid.PaperSpinHeightTransportParity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology TopologicalSpace Metric Function Bundle CategoryTheory CollarDeformation
open scoped Topology ContDiff Manifold BigOperators SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
local notation "PI" => ModelWithCorners.prod Rplane 𝓘(ℝ)
section
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] 

def h1RealizedOn (A:Set Y) (z:geometricSingularH1 Y) : Prop :=
  ∃ (J:Type) (_:Fintype J) (u:J→SpinEmbeddedCircle Y), spinEmbeddedFamilyApart u ∧
    (⋃ j,range (u j).curve.map)=A ∧ spinEmbeddedTotalH1 u=z

omit [IsManifold 𝓘(ℂ, ℂ) ω Y] in
theorem h1_realized_disjoint_union {A B:Set Y} (sep:Disjoint A B) {x y:geometricSingularH1 Y}
    (ha:h1RealizedOn A x) (hb:h1RealizedOn B y) : h1RealizedOn (A ∪ B) (x+y) := by
  obtain ⟨I,ifin,u,au,cu,su⟩ := ha
  obtain ⟨J,jfin,v,av,cv,sv⟩ := hb
  let w:I⊕J→SpinEmbeddedCircle Y := Sum.elim u v
  have sepUV (i:I) (j:J) : Disjoint (range (u i).curve.map) (range (v j).curve.map) :=
    sep.mono (fun _ hp=>cu ▸ mem_iUnion.mpr ⟨i,hp⟩) (fun _ hp=>cv ▸ mem_iUnion.mpr ⟨j,hp⟩)
  refine ⟨I⊕J,inferInstance,w,?_,?_,?_⟩
  · intro i j ne
    rcases i with i|i <;> rcases j with j|j
    · exact au (fun eq=>ne (congrArg Sum.inl eq))
    · exact sepUV i j
    · exact (sepUV j i).symm
    · exact av (fun eq=>ne (congrArg Sum.inr eq))
  · ext p
    simp only [←cu,←cv,mem_iUnion,mem_union,Sum.exists,w,Sum.elim_inl,Sum.elim_inr]
  · simp only [spinEmbeddedTotalH1,w,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] at su sv ⊢
    rw [su,sv]

omit [IsManifold 𝓘(ℂ, ℂ) ω Y] in
theorem h1_realized_single (u:SpinEmbeddedCircle Y) :
    h1RealizedOn (range u.curve.map) (u.homology) := by
  refine ⟨Unit,inferInstance,fun _=>u,fun i j ne=>False.elim (ne (Subsingleton.elim i j)),?_,?_⟩
  · ext p;exact ⟨fun h=>(mem_iUnion.mp h).choose_spec,fun h=>mem_iUnion.mpr ⟨(),h⟩⟩
  · simp [spinEmbeddedTotalH1]

omit [IsManifold 𝓘(ℂ, ℂ) ω Y] in
theorem h1_embedded_curve_in_coordinate_disk_zero
    (e:PartialDiffeomorph Rplane Rplane Y ℂ ∞) {R:ℝ} (rp:0<R) (disk:e.target=ball 0 R)
    (u : SpinEmbeddedCircle Y) (inside : ∀q,u.curve.map q∈e.source) : u.homology=0 := by
  let U : Opens Y:=⟨e.source,e.open_source⟩
  let D : Opens ℂ:=⟨e.target,e.open_target⟩
  let F := spin_chart_open_diffeomorphism e
  let : ContractibleSpace D := by change ContractibleSpace e.target;rw [disk];exact (convex_ball ..).contractibleSpace ⟨0,mem_ball_self rp⟩
  let : ContractibleSpace U := F.toHomeomorph.contractibleSpace
  let : Subsingleton (geometricSingularH1 U) := geometricSingularH1_subsingleton_of_simplyConnected
  let lifted : C(OrientationCircle,U) := ⟨fun q=>⟨u.curve.map q,inside q⟩,u.curve.map.continuous.subtype_mk _⟩
  change geometricCircleHomologyClass ((openSubsetContinuousInclusion U).comp lifted)=0
  rw [←geometricCircleHomologyClass_map,Subsingleton.elim (geometricCircleHomologyClass lifted) 0,map_zero]
theorem h1_value_invariant_under_height_translation (T : PartialDiffeomorph PI PI (Y × ℝ) (Y × ℝ) ∞)
    (fixed : ∀ p∈T.source,(T p).2=p.2) (u : SpinEmbeddedCircle Y) (s:ℝ)
    (zero : ∀q,T (u.curve.map q,0)=(u.curve.map q,0))
    (band : ∀ q t,|t|≤|s| → (u.curve.map q,t)∈T.source) :
    (spinTransportedEmbeddedCircle T fixed u s (fun q=>band q s le_rfl)).homology=u.homology := by
  let rad (r:ℝ) := s*Real.smoothTransition r
  have sr : ContDiff ℝ ∞ rad := contDiff_const.mul Real.smoothTransition.contDiff
  have small (r:ℝ) : |rad r|≤|s| := by
    change |s*Real.smoothTransition r| ≤ |s|
    rw [abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg r)]
    exact mul_le_of_le_one_right (abs_nonneg s) (Real.smoothTransition.le_one r)
  let G : C(ℝ × OrientationCircle,Y) := ⟨fun p=>(T (u.curve.map p.2,rad p.1)).1,
    continuous_fst.comp (T.toOpenPartialHomeomorph.continuousOn.comp_continuous
      ((u.curve.map.continuous.comp continuous_snd).prodMk (sr.continuous.comp continuous_fst))
      (fun p=>band _ _ (small _)))⟩
  have left : spinHomotopySlice G (0:unitInterval).1=u.curve.map := by
    ext1 q
    change (T (u.curve.map q,s*Real.smoothTransition 0)).1=_
    rw [Real.smoothTransition.zero,mul_zero,zero]
  have right : spinHomotopySlice G (1:unitInterval).1=(spinTransportedEmbeddedCircle T fixed u s (fun q=>band q s le_rfl)).curve.map := by
    ext1 q
    change (T (u.curve.map q,s*Real.smoothTransition 1)).1=(T (u.curve.map q,s)).1
    rw [Real.smoothTransition.one,mul_one]
  apply Eq.symm
  apply geometricCircleHomologyClass_of_free_homotopy
  refine ⟨{ toFun := fun p=>G (p.1.val,p.2)
            continuous_toFun := G.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
            map_zero_left := fun q=>congrArg (fun m : C(OrientationCircle,Y)=>m q) left
            map_one_left := fun q=>congrArg (fun m : C(OrientationCircle,Y)=>m q) right }⟩

end
section
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [T2Space Y]

omit [IsManifold 𝓘(ℂ, ℂ) ω Y] in
theorem h1_embedded_circle_same_range (u v:SpinEmbeddedCircle Y)
    (same:range u.curve.map=range v.curve.map) : u.homology=v.homology := by
  let a:=(u.curve.map.continuous.isClosedEmbedding u.injective).isEmbedding.toHomeomorph
  let b:=(v.curve.map.continuous.isClosedEmbedding v.injective).isEmbedding.toHomeomorph
  let k:=b.trans ((Homeomorph.setCongr same.symm).trans a.symm)
  let K:C(OrientationCircle,OrientationCircle):=⟨k,k.continuous⟩
  have hyp (q:OrientationCircle):u.curve.map (k q)=v.curve.map q := by
    let y:range u.curve.map:=(Homeomorph.setCongr same.symm) (b q)
    exact congrArg Subtype.val (a.apply_symm_apply y)
  have sameMap : u.curve.map.comp K = v.curve.map := ContinuousMap.ext hyp
  change geometricCircleHomologyClass u.curve.map=geometricCircleHomologyClass v.curve.map
  rw [←sameMap,spin_circle_homology_reparam]
omit [IsManifold 𝓘(ℂ, ℂ) ω Y] in
theorem h1_realized_total_unique {A:Set Y} {x y:geometricSingularH1 Y} (hx:h1RealizedOn A x) (hy:h1RealizedOn A y) : x=y := by
  obtain ⟨I,ii,u,au,cu,su⟩:=hx
  obtain ⟨J,jj,v,av,cv,sv⟩:=hy
  obtain ⟨e,eq⟩:=spin_multicurve_component_equivalence u v au av (cu.trans cv.symm)
  rw [←su,←sv]
  exact Fintype.sum_equiv e _ _ (fun i=>h1_embedded_circle_same_range _ _ (eq i))
omit [IsManifold 𝓘(ℂ, ℂ) ω Y] [T2Space Y] in
theorem h1_realized_restrict_zero_region {K L S:Set Y} (kc:IsClosed K) (lc:IsClosed L)
    (sep:Disjoint K L) (inside:S⊆K ∪ L)
    (vanish:∀u:SpinEmbeddedCircle Y,range u.curve.map⊆L→u.homology=0)
    {z:geometricSingularH1 Y} (h:h1RealizedOn S z) : h1RealizedOn (K∩S) z := by
  classical
  obtain ⟨J,inst,u,apart,cover,sv⟩ := h
  let P (j:J):=range (u j).curve.map ⊆ K
  have inS (j:J) : range (u j).curve.map ⊆ S := fun _ m=>cover ▸ mem_iUnion.mpr ⟨j,m⟩
  have other {j:J} (n:¬P j) : range (u j).curve.map⊆L :=
    (spin_circle_connected_split (u j) kc lc sep ((inS j).trans inside)).resolve_left n
  refine ⟨{j // P j},inferInstance,fun j=>u j.val,fun i j ne=>apart (ne ∘ Subtype.ext),?_,?_⟩
  · ext y
    constructor
    · intro hy
      obtain ⟨j,m⟩ := mem_iUnion.mp hy
      exact ⟨j.property m,inS j m⟩
    · rintro ⟨yk,ys⟩
      obtain ⟨j,m⟩:=mem_iUnion.mp (cover.symm ▸ ys)
      have pj:P j := by by_contra n;exact disjoint_left.mp sep yk (other n m)
      exact mem_iUnion.mpr ⟨⟨j,pj⟩,m⟩
  · let g (j:J):=(u j).homology
    have h0:(∑ j:{j // ¬P j},g j.val)=0 := Finset.sum_eq_zero fun j _ => vanish (u j) (other j.property)
    have parts:= Fintype.sum_subtype_add_sum_subtype P g
    rw [h0,add_zero] at parts
    exact parts.trans sv


end
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.h1RealizedOn
#print axioms TwoAxisHelicoid.Paper.h1_realized_disjoint_union
#print axioms TwoAxisHelicoid.Paper.h1_realized_single
#print axioms TwoAxisHelicoid.Paper.h1_embedded_curve_in_coordinate_disk_zero
#print axioms TwoAxisHelicoid.Paper.h1_value_invariant_under_height_translation
#print axioms TwoAxisHelicoid.Paper.h1_embedded_circle_same_range
#print axioms TwoAxisHelicoid.Paper.h1_realized_total_unique
#print axioms TwoAxisHelicoid.Paper.h1_realized_restrict_zero_region
