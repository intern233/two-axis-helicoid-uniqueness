import TwoAxisHelicoid.PaperHorizontalAxisPrimitive

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Function Complex
open scoped ComplexConjugate

theorem paper_two_axis_torus_reflection_data (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t,0,0] : Fin 3 → ℝ)∈range s.position)
    (γX γZ : ℝ → s.carrier)
    (lineX : ∀ t, s.position (γX t)=![t,0,0])
    (lineZ : ∀ t, s.position (γZ t)=![0,0,t]) :
    let T := s.topologicalCompactification
    let H := onePointRealOrientationCircle
    let u := T ∘ OnePoint.map γX ∘ H.symm
    let v := T ∘ OnePoint.map γZ ∘ H.symm
    let k := H.symm.trans ((Homeomorph.neg ℝ).onePointCongr.trans H)
    ∃ f : PeriodTorus s.modelTorus ≃ₜ PeriodTorus s.modelTorus,
      Involutive f ∧ (∀ q, f q=q ↔ q∈range u) ∧ (∀ c, f (v c)=v (k c)) ∧
      ∃ e : OpenPartialHomeomorph (PeriodTorus s.modelTorus) ℂ,
        T (γX 0 : OnePoint s.carrier)∈e.source ∧ e (T (γX 0 : OnePoint s.carrier))=0 ∧
        ∀ q∈e.source, f q∈e.source → e (f q)=conj (e q) := by
  intro T H u v k
  obtain ⟨f,square,move,fixed,_⟩ := paper_axis_has_swapped_local_sides s horizontal
  have fixedLine (p : s.carrier) : f p=p ↔ p∈range γX := by
    constructor
    · intro hp
      obtain ⟨one,two⟩ := (fixed p).mp hp
      refine ⟨s.position p 0,s.closedEmbedding.injective ?_⟩
      rw [lineX]
      ext j
      fin_cases j <;> simp [one,two]
    · rintro ⟨t,rfl⟩
      apply (fixed _).mpr
      rw [lineX]
      exact ⟨rfl,rfl⟩
  have reversed (t : ℝ) : f (γZ t)=γZ (-t) := by
    apply s.closedEmbedding.injective
    rw [move,lineZ,lineZ]
    ext j
    fin_cases j <;> simp [halfTurnX]
  have reversedBar (p : OnePoint ℝ) : f.onePointCongr (OnePoint.map γZ p)=
      OnePoint.map γZ ((Homeomorph.neg ℝ).onePointCongr p) := by
    induction p using OnePoint.rec with
    | infty => rfl
    | coe p => exact congrArg (OnePoint.some : s.carrier → OnePoint s.carrier) (reversed p)
  let F := T.symm.trans (f.onePointCongr.trans T)
  obtain ⟨involutive,fixedCircle⟩ := onePoint_conjugated_axis_reflection T f square γX fixedLine
  refine ⟨F,involutive,fixedCircle,?_,?_⟩
  · intro c
    change T (f.onePointCongr (T.symm (T (OnePoint.map γZ (H.symm c)))))=
      T (OnePoint.map γZ (H.symm (H ((Homeomorph.neg ℝ).onePointCongr (H.symm c)))))
    rw [T.symm_apply_apply,H.symm_apply_apply,reversedBar]
  · exact paper_axis_torus_reflection_chart s horizontal f move (γX 0) 0 (lineX 0)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_two_axis_torus_reflection_data
