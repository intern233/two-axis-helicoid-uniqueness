import TwoAxisHelicoid.PaperPhysicalSquaredRadiusHessian
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology ContDiff RealInnerProductSpace

theorem physical_curve_squared_radius_second_derivative {Z:ℝ→SurfaceEuclideanSpace}
    {t:ℝ} (smooth:ContDiffAt ℝ 2 Z t) (b:SurfaceEuclideanSpace) :
    deriv (deriv (fun s=>‖Z s-b‖^2)) t=
      2*(‖deriv Z t‖^2+inner ℝ (Z t-b) (deriv (deriv Z) t)) := by
  have dv:HasDerivAt (deriv Z) (deriv (deriv Z) t) t:=
    ((smooth.derivWithin (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have dx:=((smooth.differentiableAt (by norm_num)).hasDerivAt.sub_const b)
  have g:(deriv (fun s=>‖Z s-b‖^2))=ᶠ[𝓝 t](fun s=>2*inner ℝ (Z s-b) (deriv Z s)):=by
    filter_upwards [smooth.eventually (by norm_num)] with s h
    exact ((h.differentiableAt (by norm_num)).hasDerivAt.sub_const b).norm_sq.deriv
  have h:=g.deriv_eq.trans (((dx.inner ℝ dv).const_mul 2).deriv)
  simp only [real_inner_self_eq_norm_sq] at h
  exact h.trans (by ring)

/-- Sharp radial acceleration error in terms of physical acceleration and speed. -/
theorem physical_curve_squared_radius_acceleration_error {Z:ℝ→SurfaceEuclideanSpace}
    {t k:ℝ} (smooth:ContDiffAt ℝ 2 Z t) (b:SurfaceEuclideanSpace)
    (bound:‖deriv (deriv Z) t‖≤k*‖deriv Z t‖^2) :
    |deriv (deriv (fun s=>‖Z s-b‖^2)) t-2*‖deriv Z t‖^2|≤
      2*(‖Z t-b‖*k)*‖deriv Z t‖^2 := by
  rw [physical_curve_squared_radius_second_derivative smooth b]
  have ab:=abs_real_inner_le_norm (Z t-b) (deriv (deriv Z) t)
  have h:=ab.trans (mul_le_mul_of_nonneg_left bound (norm_nonneg _))
  rw [show 2*(‖deriv Z t‖^2+inner ℝ (Z t-b) (deriv (deriv Z) t))-2*‖deriv Z t‖^2=
    2*inner ℝ (Z t-b) (deriv (deriv Z) t) by ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  linarith only [mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_curve_squared_radius_second_derivative
#print axioms TwoAxisHelicoid.Paper.physical_curve_squared_radius_acceleration_error
