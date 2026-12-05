import TwoAxisHelicoid.PaperConvexSmoothAngularBarrierProfile
import TwoAxisHelicoid.PaperPhysicalQuadraticSupportHessian
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped ContDiff
/-- The scalar profile preserves two-plane subharmonicity and adds a
nonnegative rank-one Hessian in the gradient direction. -/
theorem smooth_scalar_profile_hessian_on_vector
    (F:E3→ℝ) (sf:ContDiff ℝ ∞ F) (θ:ℝ→ℝ) (st:ContDiff ℝ ∞ θ) (x v:E3):
    fderiv ℝ (fderiv ℝ (θ ∘ F)) x v v =
      deriv θ (F x)*(fderiv ℝ (fderiv ℝ F) x v v)+deriv (deriv θ) (F x)*(fderiv ℝ F x v)^2:=by
  have diff:=sf.differentiable (by simp)
  have dθ:=st.differentiable (by simp)
  have e:fderiv ℝ (θ ∘ F)=fun y=>deriv θ (F y) • fderiv ℝ F y:=by
    funext y
    exact ((dθ _).hasDerivAt.comp_hasFDerivAt y (diff y).hasFDerivAt).fderiv
  have smooth:ContDiff ℝ ∞ (deriv θ):=(contDiff_infty_iff_deriv.mp st).2
  have da:=((smooth.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x (diff x).hasFDerivAt)
  have db:=((sf.fderiv_right (m:=∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  rw [e]
  change ((fderiv ℝ ((deriv θ ∘ F) • fderiv ℝ F) x) v) v=_
  rw [(da.smul db).fderiv]
  simp [ContinuousLinearMap.smulRight_apply,pow_two]
  ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.smooth_scalar_profile_hessian_on_vector
