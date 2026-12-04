import TwoAxisHelicoid.PaperGeneralPositionPlaneCurves

/-! A one-dimensional Sard argument supplies a common regular level for any
finite list of real projections, with the functions required to be
differentiable only at the parameter points being tested. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter MeasureTheory
open scoped Topology

theorem finite_curves_have_arbitrarily_small_regular_level {I : Type} [Finite I] (f : I→ℝ→ℝ) (ε : ℝ) (ep : 0<ε) :
    ∃ s∈Ioo (0:ℝ) ε,∀ i t,DifferentiableAt ℝ (f i) t → f i t=s → deriv (f i) t≠0 := by
  classical
  let B := fun i=>{t | DifferentiableAt ℝ (f i) t ∧ deriv (f i) t=0}
  have null (i : I) : volume (f i '' B i)=0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f':=fun _=>(0:ℝ→L[ℝ]ℝ))
    · intro t ht
      have hd : HasDerivAt (f i) 0 t := ht.2 ▸ ht.1.hasDerivAt
      simpa using hd.hasFDerivAt.hasFDerivWithinAt (s:=B i)
    · intro t _
      simp
  have all : volume (⋃ i,f i '' B i)=0 := measure_iUnion_null null
  have non : ¬Ioo (0:ℝ) ε⊆⋃ i,f i '' B i := by
    intro sub
    have h := measure_mono (μ:=(volume : Measure ℝ)) sub
    rw [all,Real.volume_Ioo,sub_zero] at h
    exact (not_le_of_gt (ENNReal.ofReal_pos.mpr ep)) h
  obtain ⟨s,inside,good⟩ := not_subset.mp non
  refine ⟨s,inside,fun i t hd eq z=>good ?_⟩
  exact mem_iUnion.mpr ⟨i,t,⟨hd,z⟩,eq⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_curves_have_arbitrarily_small_regular_level
