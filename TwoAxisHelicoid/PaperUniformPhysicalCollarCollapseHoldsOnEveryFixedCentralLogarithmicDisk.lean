import TwoAxisHelicoid.PaperChartsInAnyFixedBoundedPhysicalCollarHaveSmallCentralLogarithmicOscillation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff
/-- A fixed finite angular displacement can be prescribed before choosing
the larger disk. Uniformity includes all points of that central log disk. -/
theorem bounded_distortion_disks_in_a_fixed_collar_collapse_every_fixed_central_disk
    {a C K ε:ℝ}(ap:0<a)(cp:0<C)(kp:0<K)(ep:0<ε):
    ∃T:ℝ,a<T ∧ ∀e:OpenPartialHomeomorph ℂ ℂ,closedBall (0:ℂ) T⊆e.source →
      (∀z∈ball (0:ℂ) T,‖e z‖≤C) →
      (∀z:ℂ,0<‖z‖→‖z‖≤T→ ContDiffAt ℝ 1 e z) →
      (∀z:ℂ,0<‖z‖→‖z‖≤T→∀v:ℂ,‖fderiv ℝ e z v‖^2≤K*|(fderiv ℝ e z).det| *‖v‖^2) →
      ∀z∈closedBall (0:ℂ) a,∀w∈closedBall (0:ℂ) a,dist (e z) (e w)<ε:=by
  obtain ⟨R,rp,center⟩:=bounded_distortion_disks_in_any_fixed_bounded_collar_have_small_central_image cp kp ep
  refine ⟨a*R,by simpa only [mul_one] using mul_lt_mul_of_pos_left rp ap,?_⟩
  intro e dom bound smooth distortion z hz w hw
  let L:ℂ≃L[ℝ]ℂ:=(LinearEquiv.smulOfNeZero ℝ ℂ a ap.ne').toContinuousLinearEquiv
  let E:=L.toHomeomorph.transOpenPartialHomeomorph e
  have app(v:ℂ):L v=a • v:=rfl
  have size(v:ℂ):‖L v‖=a*‖v‖:=by rw [app,norm_smul,Real.norm_of_nonneg ap.le]
  have inside:closedBall (0:ℂ) R⊆E.source:=by
    intro u hu
    change L u∈e.source
    exact dom (mem_closedBall_zero_iff.mpr ((size u).trans_le (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hu) ap.le)))
  have small(u:ℂ)(hu:u∈ball (0:ℂ) R):‖E u‖≤C:=bound (L u) (mem_ball_zero_iff.mpr ((size u).trans_lt (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hu) ap)))
  have sx(u:ℂ)(up:0<‖u‖)(ur:‖u‖≤R):ContDiffAt ℝ 1 e (L u):=
    smooth _ (by rw [size];exact mul_pos ap up) ((size u).trans_le (mul_le_mul_of_nonneg_left ur ap.le))
  have sm(u:ℂ)(up:0<‖u‖)(ur:‖u‖≤R):ContDiffAt ℝ 1 E u:=(sx u up ur).comp u L.contDiff.contDiffAt
  have ds(u:ℂ)(up:0<‖u‖)(ur:‖u‖≤R)(v:ℂ):‖fderiv ℝ E u v‖^2≤K*|(fderiv ℝ E u).det| *‖v‖^2:=by
    let A:=fderiv ℝ e (L u)
    have eq:fderiv ℝ E u=a • A:=by
      have der:=((sx u up ur).differentiableAt one_ne_zero).hasFDerivAt.comp u L.hasFDerivAt
      change fderiv ℝ (e ∘ L) u=_
      rw [der.fderiv]
      ext v : 1
      change A (a • v)=a • A v
      exact map_smul A a v
    have det:(a • A).det=a^2*A.det:=by
      change LinearMap.det (a • A.toLinearMap)=_
      rw [LinearMap.det_smul,Complex.finrank_real_complex]
    rw [eq,smul_apply,norm_smul,Real.norm_of_nonneg ap.le,mul_pow,det,abs_mul,abs_of_nonneg (sq_nonneg a)]
    have b:=distortion (L u) (by rw [size];exact mul_pos ap up) ((size u).trans_le (mul_le_mul_of_nonneg_left ur ap.le)) v
    calc _ ≤ a^2*(K*|A.det| *‖v‖^2):=mul_le_mul_of_nonneg_left b (sq_nonneg a)
         _ = _:=by ring
  have back(q:ℂ)(hq:q∈closedBall (0:ℂ) a):L.symm q∈closedBall (0:ℂ) 1:=by
    apply mem_closedBall_zero_iff.mpr
    have b:=size (L.symm q)
    rw [L.apply_symm_apply] at b
    have c: a*‖L.symm q‖≤a*1:=by rw [←b,mul_one];exact mem_closedBall_zero_iff.mp hq
    exact (mul_le_mul_iff_right₀ ap).mp c
  have near:=center E inside small sm ds _ (back z hz) _ (back w hw)
  change dist (e (L (L.symm z))) (e (L (L.symm w)))<ε at near
  simpa only [L.apply_symm_apply] using near
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.bounded_distortion_disks_in_a_fixed_collar_collapse_every_fixed_central_disk
