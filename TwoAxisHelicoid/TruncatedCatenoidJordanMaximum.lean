import TwoAxisHelicoid.ContinuousSlabCatenoidLevel
import TwoAxisHelicoid.JordanMinimalPatchMaximum

namespace TwoAxisHelicoid
open Complex Set Topology

/-- The continuous, centrally truncated catenoid scalar obeys the
Jordan boundary maximum condition on a plane-parametrized minimal
patch in an actual thin slab. This condition is derived from the
minimal surface equation and the constructed compact Jordan filling. -/
theorem truncated_catenoid_jordan_boundary_maximum {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {χ : Schoenflies.Plane → M} (parameter : IsOpenEmbedding χ)
    {c : Fin 3 → ℝ} {r B : ℝ} (positive : 0<r) (radiusBound : r≤B)
    (thin : ∀ z, |(Y (χ z)-c) 2|≤r/100) :
    ∀ C : Set Schoenflies.Plane, Schoenflies.IsJordanCurve C →
      (∀ q∈C, truncatedCatenoidLevel r (Y (χ q)-c)-B≤0) →
      ∀ q∈Schoenflies.inside C,
        truncatedCatenoidLevel r (Y (χ q)-c)-B≤0 := by
  intro C curve boundary
  have edge : ∀ q∈C, catenoidLeafScale (Y (χ q)-c)≤B := by
    intro q hq
    exact (le_max_right _ _).trans (sub_nonpos.mp (boundary q hq))
  have bound := minimal_slab_jordan_filling_bound continuousY regular minimal
    parameter curve positive radiusBound (fun q _ => thin q) edge
  intro q hq
  exact sub_nonpos.mpr (max_le radiusBound (bound q (subset_closure hq)))

/-- Both the global continuity needed for connected components and
the Jordan maximum principle follow from the actual minimal patch. -/
theorem minimal_slab_truncated_scalar_data {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {χ : Schoenflies.Plane → M} (parameter : IsOpenEmbedding χ)
    {c : Fin 3 → ℝ} {r B : ℝ} (positive : 0<r) (radiusBound : r≤B)
    (thin : ∀ z, |(Y (χ z)-c) 2|≤r/100) :
    Continuous (fun q => truncatedCatenoidLevel r (Y (χ q)-c)-B) ∧
      (∀ C : Set Schoenflies.Plane, Schoenflies.IsJordanCurve C →
        (∀ q∈C, truncatedCatenoidLevel r (Y (χ q)-c)-B≤0) →
        ∀ q∈Schoenflies.inside C,
          truncatedCatenoidLevel r (Y (χ q)-c)-B≤0) := by
  refine ⟨?_,truncated_catenoid_jordan_boundary_maximum continuousY regular minimal
    parameter positive radiusBound thin⟩
  exact (continuous_truncated_catenoid_on_slab
    ((continuousY.comp parameter.continuous).sub continuous_const) positive thin).sub continuous_const

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.minimal_slab_truncated_scalar_data
