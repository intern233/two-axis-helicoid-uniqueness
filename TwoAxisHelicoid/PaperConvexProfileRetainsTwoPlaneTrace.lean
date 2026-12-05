import TwoAxisHelicoid.PaperConvexBarrierHessian
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology
open scoped ContDiff
/-- On a two-plane of positive second trace, activating the scalar function
at a threshold multiplies that lower bound by the profile derivative. -/
theorem convex_activated_test_has_tangent_trace
    (F:E3→ℝ) (sm:ContDiff ℝ ∞ F) (m:ℝ) (y v w:E3)
    (trace:‖v‖^2≤fderiv ℝ (fderiv ℝ F) y v v+fderiv ℝ (fderiv ℝ F) y w w):
    let P:=fun x:E3=>angularBarrierProfile (F x-m)
    deriv angularBarrierProfile (F y-m)*‖v‖^2≤
      fderiv ℝ (fderiv ℝ P) y v v+fderiv ℝ (fderiv ℝ P) y w w:=by
  intro P
  let G:=fun x:E3=>F x-m
  have sg:ContDiff ℝ ∞ G:=sm.sub contDiff_const
  have dg:fderiv ℝ G=fderiv ℝ F:=funext fun x=>((sm.differentiable (by simp) x).hasFDerivAt.sub_const m).fderiv
  have hv:=smooth_scalar_profile_hessian_on_vector G sg _ angularBarrierProfile_smooth y v
  have hw:=smooth_scalar_profile_hessian_on_vector G sg _ angularBarrierProfile_smooth y w
  change _≤fderiv ℝ (fderiv ℝ (angularBarrierProfile ∘ G)) y v v+fderiv ℝ (fderiv ℝ (angularBarrierProfile ∘ G)) y w w
  rw [hv,hw,dg]
  obtain ⟨first,sec,_⟩:=angularBarrierProfile_differential_sign (G y)
  have l:=mul_le_mul_of_nonneg_left trace first
  have plusv:=mul_nonneg sec (sq_nonneg (fderiv ℝ F y v))
  have plusw:=mul_nonneg sec (sq_nonneg (fderiv ℝ F y w))
  change deriv angularBarrierProfile (G y)*‖v‖^2≤_
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.convex_activated_test_has_tangent_trace
