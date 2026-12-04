import TwoAxisHelicoid.PaperPhysicalChartFullNormalSign
import TwoAxisHelicoid.PaperRealConjugateCauchyRiemann
import TwoAxisHelicoid.PaperFluxHeightLinearAlgebra
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Matrix Complex InnerProductSpace
open scoped Topology ContDiff

/-- The true global spatial position and its actual primitive give the
real and imaginary parts of every holomorphic affine height on this disk,
up to the sign determined by this chart's orientation. -/
theorem actual_physical_height_pair_is_analytic_on_ball (X : ℂ → RawSpatialCoordinates) {c : ℂ} {r : ℝ}
    (geo : ∀ z ∈ ball c r, (∀ i, HarmonicAt (fun w => X w i) z) ∧
      ConformalCoordinateDerivatives X z ∧ Injective (fderiv ℝ X z))
    (V : ℂ → E3) (F : ℂ → RawSpatialCoordinates) (vc : ContinuousOn V (ball c r))
    (unit : ∀ z∈ball c r, ‖V z‖=1)
    (orth : ∀ z∈ball c r, ∀ w : ℂ, inner ℝ (coordinateToEuclidean (fderiv ℝ X z w)) (V z) = 0)
    (law : ∀ z∈ball c r, HasFDerivAt F ((-(rawCrossContinuous (surfaceCartesianEquiv (V z)))).comp (fderiv ℝ X z)) z)
    (m : RawSpatialCoordinates) :
    ∃ σ : ℝ, (σ=1 ∨ σ = -1) ∧ AnalyticOnNhd ℂ
      (fun z => ((m ⬝ᵥ X z : ℝ) : ℂ) + I * ((σ * (m ⬝ᵥ F z) : ℝ) : ℂ)) (ball c r) := by
  obtain ⟨σ,sign,normal⟩ := genuine_physical_normal_sign_on_disk X geo V vc unit orth
  refine ⟨σ,sign,DifferentiableOn.analyticOnNhd ?_ isOpen_ball⟩
  intro z hz
  let D := fderiv ℝ X z
  let H := physicalHeightCovector m
  have an : AnalyticAt ℝ X z := analyticAt_pi_iff.mpr fun i => _root_.HarmonicAt.analyticAt ((geo z hz).1 i)
  have A := H.hasFDerivAt.comp z an.differentiableAt.hasFDerivAt
  have B := (H.hasFDerivAt.comp z (law z hz)).const_smul σ
  have cr (w : ℂ) : (σ • (H.comp ((-(rawCrossContinuous (surfaceCartesianEquiv (V z)))).comp D))) w =
      -(H.comp D (I*w)) := by
    simp only [ContinuousLinearMap.comp_apply,_root_.smul_apply,_root_.neg_apply,map_neg,rawCrossContinuous_apply, normal z hz]
    rw [map_smul,LinearMap.smul_apply,harmonic_chart_cross_normal_action an (geo z hz).2.1 (geo z hz).2.2]
    rcases sign with h|h <;> simp [h,D]
  have analytic := physical_conjugate_pair_differentiableAt A B cr
  simpa only [Function.comp_def,H,physicalHeightCovector_apply,Pi.smul_apply,smul_eq_mul] using analytic.differentiableWithinAt
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_physical_height_pair_is_analytic_on_ball
