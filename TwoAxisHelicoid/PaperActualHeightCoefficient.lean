import TwoAxisHelicoid.PaperMarkedWeierstrassForm

/-! Identify the coefficients extracted from the actual coordinate
derivatives with the actual ambient coordinate-plus-Hodge covectors. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex
set_option maxHeartbeats 1200000

theorem actual_coordinate_hodge_coefficient {X : ℂ → Fin 3 → ℝ} {z : ℂ}
    (hd : DifferentiableAt ℝ X z) (n : E3)
    (complex : ∀ v : ℂ,cross3 n (fderiv ℝ (coordinateToEuclidean ∘ X) z v)=
      fderiv ℝ (coordinateToEuclidean ∘ X) z (I*v)) (v : ℂ) (j : Fin 3) :
    paperCoordinateHodgeForm n (fderiv ℝ (coordinateToEuclidean ∘ X) z v) j=
      immersionComplexCoefficient X z j*v := by
  unfold paperCoordinateHodgeForm
  rw [complex]
  have D := (coordinateToEuclidean.hasFDerivAt.comp z (immersionComplexCoefficient_hasFDerivAt hd)).fderiv
  rw [D]
  change (((v*immersionComplexCoefficient X z j).re:ℝ):ℂ)-
    I*((((I*v)*immersionComplexCoefficient X z j).re:ℝ):ℂ)=_
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

theorem actual_height_hodge_coefficient {X : ℂ → Fin 3 → ℝ} {z : ℂ}
    (hd : DifferentiableAt ℝ X z) (n : E3)
    (complex : ∀ v : ℂ,cross3 n (fderiv ℝ (coordinateToEuclidean ∘ X) z v)=
      fderiv ℝ (coordinateToEuclidean ∘ X) z (I*v)) (v : ℂ) :
    paperHeightDifferentialAmbient n (fderiv ℝ (coordinateToEuclidean ∘ X) z v)=
      immersionComplexCoefficient X z 2*v := by
  rw [paperHeightDifferentialAmbient_apply]
  exact actual_coordinate_hodge_coefficient hd n complex v 2

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_coordinate_hodge_coefficient
#print axioms TwoAxisHelicoid.Paper.actual_height_hodge_coefficient
