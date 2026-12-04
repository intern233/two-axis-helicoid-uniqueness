import TwoAxisHelicoid.UnivalentDiskGrowth
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology Function
open scoped Topology NNReal

/-- A fixed inner subdisk of a univalent chart contains a centered physical disk
at the scale of its first derivative. The derivative has a uniform upper
distortion bound on the same parameter subdisk. -/
theorem univalent_inner_disk_at_derivative_scale {r:ℝ} (rp:0<r):
    ∃ s C:ℝ,0<s ∧ s<r ∧ 0<C ∧ ∀ f:ℂ→ℂ,AnalyticOnNhd ℂ f (ball 0 r)→
    InjOn f (ball 0 r)→f 0=0→
    closedBall 0 ((s/2)*‖deriv f 0‖)⊆f '' closedBall 0 s ∧
    ∀ z∈closedBall (0:ℂ) s,‖deriv f z‖≤C*‖deriv f 0‖ := by
  obtain ⟨L,lp,uni⟩:=univalent_unit_disk_jet_bound
  let K:=L/(r/2)
  have kp:0<K:=div_pos lp (half_pos rp)
  let C:=Real.exp (K*(r/2))
  have cp:0<C:=Real.exp_pos _
  let M:=K*C
  have mp:0<M:=mul_pos kp cp
  let s:=min (r/4) (1/(2*M))
  have sp:0<s:=lt_min (by positivity) (by positivity)
  have sr:s<r/2:=lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have sM:M*s≤1/2:=by
    have H:=(le_div_iff₀ (mul_pos zero_lt_two mp)).mp (min_le_right (r/4) (1/(2*M)))
    dsimp only [s];nlinarith
  refine ⟨s,C,sp,sr.trans (half_lt_self rp),cp,?_⟩
  intro f hol inj zero
  let a:=deriv f 0
  have an:a≠0:=univalent_analytic_deriv_ne_zero isOpen_ball hol inj (mem_ball_self rp)
  have ap:0<‖a‖:=norm_pos_iff.mpr an
  have sub:ball (0:ℂ) (r/2)⊆ball 0 r:=ball_subset_ball (by linarith)
  have near(z:ℂ)(hz:z∈ball (0:ℂ) (r/2)):ball z (r/2)⊆ball 0 r:=by
    intro w hw
    exact mem_ball.mpr (by linarith [dist_triangle w z 0,mem_ball.mp hz,mem_ball.mp hw])
  have logBound(z:ℂ)(hz:z∈ball (0:ℂ) (r/2)):‖deriv (deriv f) z‖≤K*‖deriv f z‖:=
    univalent_center_jet_on_ball uni (half_pos rp) (hol.mono (near z hz)) (inj.mono (near z hz))
  have first(z:ℂ)(hz:z∈ball (0:ℂ) (r/2)):‖deriv f z‖≤C*‖a‖:=by
    have H:=holomorphic_derivative_growth (hol.mono sub) logBound hz
    simp only [sub_zero] at H
    rw [mul_comm C]
    exact H.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le kp.le)) ap.le)
  have small:closedBall (0:ℂ) s⊆ball 0 (r/2):=closedBall_subset_ball sr
  refine ⟨?_,fun z hz=>first z (small hz)⟩
  have derivNear(z:ℂ)(hz:z∈closedBall (0:ℂ) s):‖deriv f z-a‖≤‖a‖/2:=by
    have H:=(convex_ball (0:ℂ) (r/2)).norm_image_sub_le_of_norm_deriv_le (𝕜:=ℂ)
      (fun w hw=>(hol w (sub hw)).deriv.differentiableAt)
      (fun w hw=> (logBound w hw).trans (show K*‖deriv f w‖≤(M*‖a‖) by
        dsimp only [M];rw [mul_assoc];exact mul_le_mul_of_nonneg_left (first w hw) kp.le))
      (mem_ball_self (half_pos rp)) (small hz)
    rw [sub_zero] at H
    have bound:=mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) (mul_nonneg mp.le ap.le)
    calc
      _ ≤ (M*‖a‖)*s := H.trans bound
      _ = ‖a‖*(M*s) := by ring
      _ ≤ ‖a‖*(1/2) := mul_le_mul_of_nonneg_left sM ap.le
      _ = _ := by ring
  let g:=fun z=>f z/a
  let v:=fun z=>g z-z
  have dv(z:ℂ)(hz:z∈closedBall (0:ℂ) s):HasDerivAt v ((deriv f z-a)/a) z:=by
    rw [show (deriv f z-a)/a=deriv f z/a-1 by field_simp]
    exact (((hol z (sub (small hz))).differentiableAt.hasDerivAt.div_const a).sub (hasDerivAt_id z))
  let idL:=ContinuousLinearEquiv.refl ℂ ℂ
  have approx:ApproximatesLinearOn g (idL:ℂ→L[ℂ]ℂ) (closedBall 0 s) (1/2:ℝ≥0):=by
    intro x hx y hy
    have H:=(convex_closedBall (0:ℂ) s).norm_image_sub_le_of_norm_deriv_le (𝕜:=ℂ)
      (fun z hz=>(dv z hz).differentiableAt)
      (fun z hz=>show ‖deriv v z‖≤1/2 by rw [(dv z hz).deriv,norm_div,div_le_iff₀ ap];nlinarith [derivNear z hz])
      hy hx
    change ‖g x-g y-(x-y)‖≤_ 
    simpa only [v,show g x-x-(g y-y)=g x-g y-(x-y) by abel,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using H
  have onto:=approx.surjOn_closedBall_of_nonlinearRightInverse idL.toNonlinearRightInverse sp.le Subset.rfl
  have op:((idL.toNonlinearRightInverse.nnnorm):ℝ)=1:=by
    change ‖ContinuousLinearMap.id ℂ ℂ‖=1
    exact ContinuousLinearMap.norm_id
  intro w hw
  have inside:w/a∈closedBall (g 0) (((idL.toNonlinearRightInverse.nnnorm:ℝ)⁻¹-(↑(1/2:ℝ≥0):ℝ))*s):=by
    rw [op,show g 0=0 by simp [g,zero],mem_closedBall_zero_iff,norm_div,div_le_iff₀ ap]
    push_cast
    nlinarith [mem_closedBall_zero_iff.mp hw]
  obtain ⟨z,hz,eq⟩:=onto inside
  exact ⟨z,hz,(div_left_inj' an).mp eq⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.univalent_inner_disk_at_derivative_scale
