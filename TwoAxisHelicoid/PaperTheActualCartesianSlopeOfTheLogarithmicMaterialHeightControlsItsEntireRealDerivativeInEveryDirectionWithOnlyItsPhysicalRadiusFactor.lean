import TwoAxisHelicoid.PaperPurelyPhysicalLocalHeightAndHorizontalErrorEstimatesForceStrictOrderOfTheActualHolomorphicallyAlignedHeightOnEveryReturnOfTheWholeSignedTarget
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- The true material slope is the Riesz vector of the real height differential in the horizontal Cartesian coordinate, not just a bound on two separate partials. -/
theorem the_actual_real_log_height_differential_is_the_inner_product_of_its_true_cartesian_slope_with_the_actual_projected_velocity
    (h:ℂ→ℝ){R:ℝ}(rp:0<R)(z:ℂ)(dh:DifferentiableAt ℝ h z)(v:ℂ):
    fderiv ℝ h z v=inner ℝ (materialCartesianSlopeOfLogHeight h R z) (v*materialHorizontalLogProjection R z):=by
  let q:=materialHorizontalLogProjection R z
  let Q:=materialHorizontalLogInverse R z
  let L:=fderiv ℝ (h∘Q) q
  obtain ⟨qn,atZ,_,inv,_,_⟩:=the_true_logarithmic_horizontal_projection_has_a_canonical_two_sided_inverse_germ_and_cartesian_derivative rp z
  have dh':HasFDerivAt h (fderiv ℝ h z) (Q q):=by rw [show Q q=z from atZ];exact dh.hasFDerivAt
  have app(t:ℂ):L t=fderiv ℝ h z (t*q⁻¹):=by dsimp only [L];rw [(dh'.comp q (inv.hasFDerivAt.restrictScalars ℝ)).fderiv];rfl
  have co(t:ℂ):L t=t.re*(L 1)+t.im*(L I):=by
    have eq:t=t.re • (1:ℂ)+t.im • I:=by apply Complex.ext <;>simp
    conv_lhs=>rw [eq,map_add,map_smul,map_smul]
    rfl
  have inn(a b:ℂ):inner ℝ a b=a.re*b.re+a.im*b.im:=by rw [Complex.inner,Complex.mul_re,Complex.conj_re,Complex.conj_im];ring
  calc
    fderiv ℝ h z v=L (v*q):=by rw [app,mul_assoc,mul_inv_cancel₀ qn,mul_one]
    _=inner ℝ (materialCartesianSlopeOfLogHeight h R z) (v*q):=by
      rw [co,inn]
      change (v*q).re*(L 1)+(v*q).im*(L I)=(L 1)*(v*q).re+(L I)*(v*q).im
      ring
theorem the_operator_norm_of_the_actual_log_height_differential_is_bounded_by_its_genuine_cartesian_slope_times_its_true_radius
    (h:ℂ→ℝ){R:ℝ}(rp:0<R)(z:ℂ)(dh:DifferentiableAt ℝ h z):
    ‖fderiv ℝ h z‖≤‖materialCartesianSlopeOfLogHeight h R z‖*‖materialHorizontalLogProjection R z‖:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro v
  rw [Real.norm_eq_abs,the_actual_real_log_height_differential_is_the_inner_product_of_its_true_cartesian_slope_with_the_actual_projected_velocity h rp z dh]
  calc _≤‖materialCartesianSlopeOfLogHeight h R z‖*‖v*materialHorizontalLogProjection R z‖:=abs_real_inner_le_norm _ _
       _=_:=by rw [norm_mul];ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_operator_norm_of_the_actual_log_height_differential_is_bounded_by_its_genuine_cartesian_slope_times_its_true_radius
