import TwoAxisHelicoid.PaperUniformBoundedDiskDistortion
import TwoAxisHelicoid.PaperLogProjectionDiskDistortion
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff
/-- The central small-diameter estimate for distorted disks works with the
radius bound of the given physical round collar. The domain disk size is
uniform over all material sheets in that collar. -/
theorem bounded_distortion_disks_in_any_fixed_bounded_collar_have_small_central_image
    {C K ε:ℝ}(cp:0<C)(kp:0<K)(ep:0<ε):
    ∃R:ℝ,1<R ∧ ∀e:OpenPartialHomeomorph ℂ ℂ,closedBall (0:ℂ) R⊆e.source →
      (∀z∈ball (0:ℂ) R,‖e z‖≤C) →
      (∀z:ℂ,0<‖z‖→‖z‖≤R→ ContDiffAt ℝ 1 e z) →
      (∀z:ℂ,0<‖z‖→‖z‖≤R→∀v:ℂ,‖fderiv ℝ e z v‖^2≤K*|(fderiv ℝ e z).det| *‖v‖^2) →
      ∀z∈closedBall (0:ℂ) 1,∀w∈closedBall (0:ℂ) 1,dist (e z) (e w)<ε:=by
  let c:=C⁻¹
  have cc:0<c:=inv_pos.mpr cp
  obtain ⟨R,rp,center⟩:=bounded_distortion_large_disk_small_center kp (mul_pos cc ep)
  refine ⟨R,rp,?_⟩
  intro e dom bound smooth distor z hz w hw
  let L:ℂ≃L[ℝ]ℂ:=(LinearEquiv.smulOfNeZero ℝ ℂ c cc.ne').toContinuousLinearEquiv
  let E:=e.transHomeomorph L.toHomeomorph
  have val(u:ℂ):E u=c • e u:=rfl
  have small(u:ℂ)(hu:u∈ball (0:ℂ) R):‖E u‖≤1:=by
    rw [val,norm_smul,Real.norm_of_nonneg cc.le]
    calc c*‖e u‖≤c*C:=mul_le_mul_of_nonneg_left (bound u hu) cc.le
         _ = 1:=inv_mul_cancel₀ cp.ne'
  have sm(u:ℂ)(up:0<‖u‖)(ur:‖u‖≤R):ContDiffAt ℝ 1 E u:=(smooth u up ur).const_smul c
  have ds(u:ℂ)(up:0<‖u‖)(ur:‖u‖≤R)(v:ℂ):‖fderiv ℝ E u v‖^2≤K*|(fderiv ℝ E u).det| *‖v‖^2:=by
    let A:=fderiv ℝ e u
    have eq:fderiv ℝ E u=c • A:=(((smooth u up ur).differentiableAt one_ne_zero).hasFDerivAt.const_smul c).fderiv
    have det:(c • A).det=c^2*A.det:=by
      change LinearMap.det (c • A.toLinearMap)=_
      rw [LinearMap.det_smul,Complex.finrank_real_complex]
    rw [eq,smul_apply,norm_smul,Real.norm_of_nonneg cc.le,mul_pow,det,abs_mul,abs_of_nonneg (sq_nonneg c)]
    have b:=mul_le_mul_of_nonneg_left (distor u up ur v) (sq_nonneg c)
    change c^2*‖A v‖^2≤K*(c^2*|A.det|)*‖v‖^2
    calc _ ≤ c^2*(K*|A.det| *‖v‖^2):=b
         _ = _:=by ring
  have short:=center E dom small sm ds z hz w hw
  rw [val,val,dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg cc.le,←dist_eq_norm] at short
  exact (mul_lt_mul_iff_right₀ cc).mp short
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.bounded_distortion_disks_in_any_fixed_bounded_collar_have_small_central_image
