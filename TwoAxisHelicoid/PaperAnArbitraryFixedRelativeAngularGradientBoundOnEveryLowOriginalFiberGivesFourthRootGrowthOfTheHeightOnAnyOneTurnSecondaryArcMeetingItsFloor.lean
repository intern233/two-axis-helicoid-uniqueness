import TwoAxisHelicoid.PaperASecondaryHeightWhoseActualLowAngularVelocityIsSmallRelativeToItsHeightHasAUniformFourthRootAmplitudeAndSquaredCutoffEnergyOnEveryOneTurnArcMeetingItsFloor
import Mathlib.Analysis.ODE.Gronwall
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter
open scoped Topology

theorem actual_height_amplitude_on_a_one_turn_arc_meeting_a_fixed_height_for_arbitrary_relative_angular_velocity_constant
    (h d:ℝ→ℝ){s t c A K:ℝ}(width:t-s≤2*Real.pi)(ap:0≤A)(kp:0≤K)
    (dh:∀v∈Icc s t,HasDerivAt h (d v) v)(speed:∀v∈Icc s t,|d v|≤A+K*|h v|)
    (touch:∃z∈Icc s t,h z=c):
    ∀y∈Icc s t,|h y-c|≤(2*|c|+8*A)*Real.exp (1+8*K):=by
  obtain ⟨z,hz,eq⟩:=touch
  intro y hy
  let path:=fun u:ℝ=>z+u*(y-z)
  let f:=h ∘ path
  let v:=fun u=>d (path u)*(y-z)
  let B:=1+8*K
  have B1:1≤B:=by dsimp [B];linarith only [kp]
  have Bp:0<B:=zero_lt_one.trans_le B1
  have len:|y-z|≤8:=by rw [abs_le];constructor <;> linarith only [hz.1,hz.2,hy.1,hy.2,width,Real.pi_lt_four]
  have inside(u:ℝ)(hu:u∈Icc (0:ℝ) 1):path u∈Icc s t:=by
    dsimp [path]
    constructor
    · nlinarith only [mul_nonneg hu.1 (sub_nonneg.mpr hy.1),mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hz.1)]
    · nlinarith only [mul_nonneg hu.1 (sub_nonneg.mpr hy.2),mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hz.2)]
  have pathDer(u:ℝ):HasDerivAt path (y-z) u:=by
    simpa only [one_mul] using ((hasDerivAt_id' u).mul_const (y-z)).const_add z
  have df(u:ℝ)(hu:u∈Icc (0:ℝ) 1):HasDerivAt f (v u) u:=(dh _ (inside u hu)).comp u (pathDer u)
  have one:∀u∈Ico (0:ℝ) 1,‖v u‖≤B*‖f u‖+8*A:=by
    intro u hu
    have b:=speed _ (inside u ⟨hu.1,hu.2.le⟩)
    have m:=mul_le_mul b len (abs_nonneg _) (by positivity : 0≤A+K*|h (path u)|)
    change |d (path u)*(y-z)|≤B*|h (path u)|+8*A
    rw [abs_mul]
    dsimp [B]
    nlinarith only [m,abs_nonneg (h (path u))]
  have f0:f 0=c:=by simpa [f,path] using eq
  have f1:f 1=h y:=by simp [f,path]
  have bound:=norm_le_gronwallBound_of_norm_deriv_right_le (fun u hu=>(df u hu).continuousAt.continuousWithinAt)
    (fun u hu=>(df u ⟨hu.1,hu.2.le⟩).hasDerivWithinAt) (show ‖f 0‖≤|c| from by rw [f0,Real.norm_eq_abs]) one 1 (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  rw [f1,Real.norm_eq_abs,gronwallBound_of_K_ne_0 Bp.ne',sub_zero] at bound
  change |h y| ≤ |c| * Real.exp (B*1)+8*A/B*(Real.exp (B*1)-1) at bound
  rw [mul_one] at bound
  have ex:1≤Real.exp B:=Real.one_le_exp_iff.mpr Bp.le
  have div:8*A/B≤8*A:=div_le_self (by positivity) B1
  have pay:=mul_le_mul div (show Real.exp B-1≤Real.exp B by linarith) (by linarith only [ex]) (by positivity)
  nlinarith only [bound,pay,abs_sub (h y) c,mul_le_mul_of_nonneg_left ex (abs_nonneg c)]

theorem quarter_power_amplitude_on_all_actual_secondary_arcs_of_one_turn_from_a_common_real_height_velocity_estimate
    (C K c:ℝ)(cp:0≤C)(kp:0≤K):
    ∃L>0,∀x≥(0:ℝ),∀(h d:ℝ→ℝ){s t:ℝ},t-s≤2*Real.pi →
      (∀v∈Icc s t,HasDerivAt h (d v) v) →
      (∀v∈Icc s t,|d v|≤C*Real.exp (x/4)+K*|h v|) →
      (∃z∈Icc s t,h z=c) → ∀y∈Icc s t,|h y-c|≤L*Real.exp (x/4):=by
  let e:=Real.exp (1+8*K)
  have ep:0<e:=Real.exp_pos _
  refine ⟨(1+2*|c|+8*C)*e,by positivity,?_⟩
  intro x xp h d s t len der sp touch y hy
  have b:=actual_height_amplitude_on_a_one_turn_arc_meeting_a_fixed_height_for_arbitrary_relative_angular_velocity_constant h d len (mul_nonneg cp (Real.exp_pos _).le) kp der sp touch y hy
  apply b.trans
  have exp1:1≤Real.exp (x/4):=Real.one_le_exp_iff.mpr (by linarith)
  have p:=mul_le_mul_of_nonneg_left exp1 (abs_nonneg c)
  change (2*|c|+8*(C*Real.exp (x/4)))*e≤(1+2*|c|+8*C)*e*Real.exp (x/4)
  rw [mul_right_comm _ e]
  apply mul_le_mul_of_nonneg_right _ ep.le
  nlinarith only [p,exp1]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quarter_power_amplitude_on_all_actual_secondary_arcs_of_one_turn_from_a_common_real_height_velocity_estimate
