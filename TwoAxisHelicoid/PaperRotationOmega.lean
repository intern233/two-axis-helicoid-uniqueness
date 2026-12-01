import TwoAxisHelicoid.PaperAlignedRotation
import TwoAxisHelicoid.PaperFiniteGaussRotations
import TwoAxisHelicoid.PaperActualWeierstrassCoefficients

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter
open scoped Topology

/-- Actual Gauss map of the rotated surface, pulled back by the given
rotation and the original chart. -/
def paperChartRotatedGauss {M:Set E3} (N:E3 → E3) (R:E3 ≃ₗᵢ[ℝ] E3)
    (c:OpenPartialHomeomorph M ℂ) (z:ℂ) : ℂ :=
  stereoGauss (R (N (c.symm z)))

def paperChartRotatedOmega {M:Set E3} (N:E3 → E3) (R:E3 ≃ₗᵢ[ℝ] E3)
    (c:OpenPartialHomeomorph M ℂ) : ℂ → ℂ := logDeriv (paperChartRotatedGauss N R c)

/-- Actual logarithmic Gauss-form pullback under every proper rotation
preserving the vertical axis. Equality is of meromorphic germs, so
includes zeros and poles without an artificial finite-value premise. -/
theorem paper_aligned_rotation_omega {M:Set E3} {N:E3 → E3}
    (unit:∀ x∈M,‖N x‖=1) (R:E3 ≃ₗᵢ[ℝ] E3)
    (proper:paperRotationDeterminant R=1) {ε:ℝ} (sign:ε=1 ∨ ε= -1)
    (axis:R e3=ε • e3) (c:OpenPartialHomeomorph M ℂ) {z:ℂ}
    (mer:MeromorphicAt (paperChartGauss N c) z) :
    paperChartRotatedOmega N R c =ᶠ[𝓝[≠] z] fun w=>(ε:ℂ)*paperChartOmega N c w := by
  obtain ⟨q,hq,cases⟩:=paper_proper_axis_rotation_split R proper sign axis
  have qne:q≠0:=norm_ne_zero_iff.mp (by rw [hq];norm_num)
  rcases cases with ⟨rfl,rotation⟩|⟨rfl,rotation⟩
  · have eq:paperChartRotatedGauss N R c=fun w=>q*paperChartGauss N c w := by
      funext w
      exact (congrArg stereoGauss (rotation (N (c.symm w)))).trans
        (stereoGauss_verticalRotation q (N (c.symm w)))
    unfold paperChartRotatedOmega
    rw [eq]
    filter_upwards [] with w
    simpa only [Complex.ofReal_one,one_mul,paperChartOmega] using logDeriv_const_mul w q qne
  · have eq:paperChartRotatedGauss N R c=fun w=>q*(paperChartGauss N c w)⁻¹ := by
      funext w
      rw [paperChartRotatedGauss,rotation,stereoGauss_verticalRotation,
        stereoGauss_horizontalRotation (unit _ (c.symm w).property)]
      rfl
    unfold paperChartRotatedOmega
    rw [eq]
    filter_upwards [meromorphic_logDeriv_reciprocal mer] with w hw
    rw [logDeriv_const_mul w q qne,hw]
    simp only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,paperChartOmega]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_aligned_rotation_omega
