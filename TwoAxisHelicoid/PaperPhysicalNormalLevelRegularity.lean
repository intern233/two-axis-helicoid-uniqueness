import TwoAxisHelicoid.PaperFluxHeightLinearAlgebra
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Matrix Complex
open scoped Topology ContDiff
theorem true_spatial_nontangent_level_is_regular {X : ℂ → RawSpatialCoordinates} {c : ℂ}
    (an : AnalyticAt ℝ X c) (conf : ConformalCoordinateDerivatives X c)
    (imm : Injective (fderiv ℝ X c)) {N : E3} (unit : ‖N‖=1)
    (orth : ∀ v : ℂ, inner ℝ (coordinateToEuclidean (fderiv ℝ X c v)) N = 0)
    (m : RawSpatialCoordinates) (trans : surfaceCartesianEquiv N ⨯₃ m ≠ 0) :
    ∃ v : ℂ, fderiv ℝ ((physicalHeightCovector m) ∘ X) c v ≠ 0 := by
  by_contra! zero
  let D := fderiv ℝ X c
  have hd := (physicalHeightCovector m).hasFDerivAt.comp c an.differentiableAt.hasFDerivAt
  have perp (w : ℂ) : D w ⬝ᵥ m = 0 := by
    have h := zero w
    rw [hd.fderiv,ContinuousLinearMap.comp_apply,physicalHeightCovector_apply,dotProduct_comm] at h
    exact h
  have equal : harmonicChartNormal X c ⨯₃ m = 0 := by
    change (_ • (D 1 ⨯₃ D I)) ⨯₃ m = 0
    rw [map_smul,LinearMap.smul_apply,cross_cross_eq_smul_sub_smul,perp,perp,zero_smul,zero_smul,sub_self,smul_zero]
  obtain h | h := harmonic_chart_physical_normal_choices an conf imm N unit orth
  · exact trans (h ▸ equal)
  · apply trans
    rw [h,map_neg]
    change (-(harmonicChartNormal X c)) ⨯₃ m = 0
    rw [map_neg,LinearMap.neg_apply,equal,neg_zero]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.true_spatial_nontangent_level_is_regular
