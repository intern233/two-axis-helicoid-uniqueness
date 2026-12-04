import TwoAxisHelicoid.PaperExhaustingDisksUniformCurvature
import TwoAxisHelicoid.PaperHeightBallPhysicalTrapping
import TwoAxisHelicoid.MinimalNonpositiveCurvature

noncomputable section
set_option maxHeartbeats 600000
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Manifold Topology Bundle
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
private local instance : PreconnectedSpace (cm1OpenDisk 1):=
  isPreconnected_iff_preconnectedSpace.mp (convex_ball (0:ℂ) 1).isPreconnected

private theorem height_density_lower_bound {k h e J b c A:ℝ} (hp:0<h) (ep:0<e)
    (form:k*(e/h)^2= -J/2-(b^2+c^2)/h^2) (jac:J=2*A^2*e^2)
    (bnd:|b|≤e) (cnd:|c|≤e) : -(h*A)^2-2≤k := by
  rw [jac] at form
  field_simp [hp.ne'] at form
  apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos ep)).mp
  have b2:b^2≤e^2:=by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg b) ep.le).mpr bnd
  have c2:c^2≤e^2:=by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg c) ep.le).mpr cnd
  nlinarith only [form,b2,c2]

/-- The Gaussian curvature of the actual height metric has a pointwise
lower bound in physical curvature scale and positive height. -/
theorem PhysicalStableHeightDisk.height_gaussian_lower_bound {T:E3→L[ℝ]ℝ}
    (Y:PhysicalStableHeightDisk T) (unit:‖T‖≤1) (q:cm1OpenDisk 1) :
    -(T (Y.X q)*surfaceCurvatureScale Y.cartesian q)^2-2≤ surfaceGaussianCurvature Y.heightMetric q := by
  have pos:=Y.positive (q:ℂ) q.2
  have ep:0<‖fderiv ℝ Y.X q 1‖:=norm_pos_iff.mpr fun h=>one_ne_zero (Y.regular (q:ℂ) q.2 (h.trans (map_zero _).symm))
  have eqK:=(harmonic_disk_height_rescaled_gaussian Y.smooth Y.harmonic Y.conformal Y.regular T Y.positive Y.heightMetric Y.coefficient q).1
  have density:=(conformal_chart_gaussian_density (cm1OpenDisk 1) Y.smooth Y.harmonic Y.conformal Y.regular q).2
  have sqA:=minimal_nonpos_curv_scale_sq Y.ordinaryMetric Y.cartesian_smooth Y.cartesian_isometric Y.cartesian_regular Y.cartesian_minimal q
  change (surfaceCurvatureScale Y.cartesian q)^2= -surfaceGaussianCurvature Y.ordinaryMetric q at sqA
  have jac:jacobiPotentialDensity (surfaceCartesianEquiv ∘ Y.X) q=2*(surfaceCurvatureScale Y.cartesian q)^2*‖fderiv ℝ Y.X q 1‖^2:=by
    rw [sqA]
    change -2*surfaceGaussianCurvature Y.ordinaryMetric q*‖fderiv ℝ Y.X q 1‖^2=jacobiPotentialDensity (surfaceCartesianEquiv ∘ Y.X) q at density
    linarith only [density]
  have dX:HasFDerivAt Y.X (fderiv ℝ Y.X q) q:=((Y.smooth.contDiffAt ((cm1OpenDisk 1).isOpen.mem_nhds q.2)).differentiableAt (by simp)).hasFDerivAt
  have tb(v:ℂ):|fderiv ℝ (T ∘ Y.X) q v|≤‖fderiv ℝ Y.X q v‖:=by
    rw [(T.hasFDerivAt.comp q.val dX).fderiv]
    change ‖T (fderiv ℝ Y.X (q:ℂ) v)‖≤‖fderiv ℝ Y.X (q:ℂ) v‖
    exact (T.le_opNorm (fderiv ℝ Y.X (q:ℂ) v)).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right unit (norm_nonneg (fderiv ℝ Y.X q v)))
  exact height_density_lower_bound pos ep eqK jac (tb 1) ((tb I).trans_eq (Y.conformal _ q.2).2.symm)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PhysicalStableHeightDisk.height_gaussian_lower_bound
