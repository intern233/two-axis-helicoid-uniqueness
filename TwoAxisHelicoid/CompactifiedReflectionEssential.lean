import TwoAxisHelicoid.ProperLineCompactification
import TwoAxisHelicoid.OnePointRealCircle
import TwoAxisHelicoid.ReflectionSidesTransport
import TwoAxisHelicoid.TorusReflectionEssential

/-! A proper fixed line with actual local exchanged sides is essential in
the topological torus compactification. No complex structure at the added
point is used. -/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Topology Function Filter
open scoped Topology

theorem compactified_reflection_axis_not_planar
    {M : Type*} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
    (L : PeriodPair) (T : OnePoint M ≃ₜ PeriodTorus L)
    (f : M ≃ₜ M) (involutive : Involutive f)
    (γ : ℝ → M) (closed : IsClosedEmbedding γ)
    (fixed : ∀ p, f p=p ↔ p∈range γ)
    {p : M} (onAxis : p∈range γ)
    (U A B : Set M) (openU : IsOpen U) (inU : p∈U)
    (connected : IsPreconnected A) (partition : U\{q | f q=q}=A∪B)
    (swap : f '' A=B) :
    ∀ j : ℂ → PeriodTorus L, IsOpenEmbedding j →
      ¬range (T ∘ OnePoint.map γ)⊆range j := by
  have compactFixed (q : OnePoint M) :
      f.onePointCongr q=q ↔ q∈range (OnePoint.map γ) := by
    induction q using OnePoint.rec with
    | infty => exact ⟨fun _ => ⟨OnePoint.infty,rfl⟩,fun _ => rfl⟩
    | coe q =>
      constructor
      · intro h
        obtain ⟨r,hr⟩ := (fixed q).mp (OnePoint.coe_eq_coe.mp h)
        exact ⟨(r : OnePoint ℝ),congrArg (OnePoint.some : M → OnePoint M) hr⟩
      · rintro ⟨r,hr⟩
        induction r using OnePoint.rec with
        | infty => simp at hr
        | coe r =>
          have point := OnePoint.coe_eq_coe.mp hr
          exact congrArg (OnePoint.some : M → OnePoint M) ((fixed q).mpr ⟨r,point⟩)
  let F := T.symm.trans (f.onePointCongr.trans T)
  let J := T ∘ OnePoint.map γ
  have embeddedJ : IsEmbedding J := T.isEmbedding.comp (closed_embedding_onePoint_map closed)
  have extendedInv (q : OnePoint M) : f.onePointCongr (f.onePointCongr q)=q := by
    induction q using OnePoint.rec with
    | infty => rfl
    | coe q => exact congrArg (OnePoint.some : M → OnePoint M) (involutive q)
  have invF : Involutive F := by
    intro q
    change T (f.onePointCongr (T.symm (T (f.onePointCongr (T.symm q)))))=q
    rw [T.symm_apply_apply,extendedInv,T.apply_symm_apply]
  have fixF (q : PeriodTorus L) : F q=q ↔ q∈range J := by
    constructor
    · intro h
      have h' : f.onePointCongr (T.symm q)=T.symm q :=
        T.injective (h.trans (T.apply_symm_apply q).symm)
      obtain ⟨r,hr⟩ := (compactFixed (T.symm q)).mp h'
      exact ⟨r,(congrArg T hr).trans (T.apply_symm_apply q)⟩
    · rintro ⟨r,rfl⟩
      change T (f.onePointCongr (T.symm (T (OnePoint.map γ r))))=T (OnePoint.map γ r)
      rw [T.symm_apply_apply,(compactFixed _).mpr (mem_range_self r)]
  let k : M → PeriodTorus L := T ∘ OnePoint.some
  have openK : IsOpenEmbedding k := T.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  have commute (q : M) : F (k q)=k (f q) := by
    change T (f.onePointCongr (T.symm (T (q : OnePoint M))))=T ((f q : M) : OnePoint M)
    rw [T.symm_apply_apply]
    rfl
  obtain ⟨neighborhood,connA,part,exchange⟩ :=
    reflection_sides_open_embedding k openK f F commute U A B openU inU connected partition swap
  have point : k p∈range J := by
    obtain ⟨r,hr⟩ := onAxis
    exact ⟨(r : OnePoint ℝ),congrArg k hr⟩
  intro j chart contained
  let H := onePointRealComplexCircle
  let G := J ∘ H.symm
  have embeddedG : IsEmbedding G := embeddedJ.comp H.symm.isEmbedding
  have rangeG : range G=range J := H.symm.surjective.range_comp J
  let a : sphere (0 : ℂ) 1 → range j := fun z =>
    ⟨G z,contained (rangeG ▸ mem_range_self z)⟩
  have embeddedA : IsEmbedding a :=
    (Topology.IsEmbedding.of_comp_iff (f := a) Topology.IsEmbedding.subtypeVal).mp embeddedG
  let e := chart.isEmbedding.toHomeomorph
  let g := e.symm ∘ a
  have embeddedg : IsEmbedding g := e.symm.isEmbedding.comp embeddedA
  have jg (z : sphere (0 : ℂ) 1) : j (g z)=G z :=
    congrArg Subtype.val (e.apply_symm_apply (a z))
  have equal : j '' range g=range J := by
    rw [← range_comp,show j ∘ g=G from funext jg,rangeG]
  apply torus_reflection_circle_not_in_plane_chart L F invF j chart g embeddedg
    (fun q => by simpa only [equal] using fixF q) (equal.symm ▸ point)
    (k '' U) (k '' A) (k '' B) neighborhood connA _ exchange
  have fixedSet : {q | F q=q}=range J := by ext q; exact fixF q
  rw [fixedSet] at part
  rw [equal]
  exact part

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.compactified_reflection_axis_not_planar
