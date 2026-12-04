import TwoAxisHelicoid.PaperUniformBoundedDiskDistortion

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Metric Set Filter MeasureTheory Topology
open scoped ContDiff

/-- The squared diameter from the center on a fixed unit disk decays
geometrically in the number of doublings of the available source
radius, uniformly over all bounded planar charts of distortion K. -/
theorem dyadic_bounded_distortion_center {K:ℝ}(kp:0 < K):
    ∃q D:ℝ,0 < q ∧ q < 1 ∧ 0 < D ∧ ∀(j:ℕ)(e:OpenPartialHomeomorph ℂ ℂ),
      let R:ℝ:=2^(j+1)
      closedBall (0:ℂ) R⊆e.source →
      (∀z∈ball (0:ℂ) R,‖e z‖≤1) →
      (∀z:ℂ,0 < ‖z‖ → ‖z‖≤R → ContDiffAt ℝ 1 e z) →
      (∀z:ℂ,0 < ‖z‖ → ‖z‖≤R → ∀v:ℂ,‖fderiv ℝ e z v‖^2≤K*|(fderiv ℝ e z).det| *‖v‖^2) →
      ∀z∈closedBall (0:ℂ) 1,dist (e z) (e 0)^2≤D*q^j:=by
  let B:=16*Real.pi*K
  let L:=Real.pi*B
  let q:=L/(1+L)
  have bp:0 < B:=by dsimp [B];positivity
  have lp:0 < L:=by dsimp [L];positivity
  have pp:0 < 1+L:=by positivity
  have qp:0 < q:=div_pos lp pp
  have qs:q < 1:=(div_lt_one pp).mpr (by linarith)
  refine ⟨q,B*(4*Real.pi),qp,qs,by positivity,?_⟩
  intro j e R dom bound diff distort z hz
  let A:=planeDiskImageArea e
  have rp:0 < R:=by dsimp [R];positivity
  have aq(r:ℝ):0≤A r:=ENNReal.toReal_nonneg
  have distb(r:ℝ)(hr:0 < r)(small:r≤R)(v:ℂ)(hv:‖v‖≤r/2):dist (e v) (e 0)^2≤B*(A r-A (r/2)):=by
    exact distorted_half_disk_distance e hr kp.le ((closedBall_subset_closedBall small).trans dom)
      (fun w hw h=>diff w hw (h.trans small)) (fun w hw h=>distort w hw (h.trans small))
      (by simpa only [mem_closedBall,dist_zero_right] using hv) (mem_closedBall_self (half_pos hr).le)
  have area(r:ℝ)(hr:0 < r)(small:r≤R):A (r/2)≤q*A r:=by
    have ar:=plane_disk_area_le_dist_bound e (half_pos hr) (fun v hv=>distb r hr small v
      (by have hn:‖v‖ < r/2:=by simpa only [mem_ball,dist_zero_right] using hv
          exact hn.le))
    change A (r/2)≤Real.pi*(B*(A r-A (r/2))) at ar
    change A (r/2)≤(L/(1+L))*A r
    rw [div_mul_eq_mul_div,le_div_iff₀ pp]
    dsimp [L];nlinarith
  have all(i:ℕ):∀h:(2:ℝ)^(i+1)≤R,A 2≤q^i*A (2^(i+1)):=by
    induction i with
    | zero=>intro _;simp
    | succ i ih=>
      intro hi
      let r:ℝ:=2^(i+1+1)
      have big:2^(i+1)≤r:=pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
      have cut:r/2=2^(i+1):=by dsimp [r];rw [pow_succ];ring
      have ar:=area r (by dsimp [r];positivity) hi
      rw [cut] at ar
      have est:= (ih (big.trans hi)).trans (mul_le_mul_of_nonneg_left ar (pow_nonneg qp.le i))
      simpa only [pow_succ q,mul_assoc] using est
  have last:A R≤4*Real.pi:=by
    have v:=plane_disk_area_le_dist_bound e rp (B:=4) (fun v hv=>by
      have tr:=dist_triangle (e v) 0 (e 0)
      rw [dist_zero_right,dist_zero_left] at tr
      have d:dist (e v) (e 0)≤2:=by linarith [bound v hv,bound 0 (mem_ball_self rp)]
      nlinarith [sq_nonneg (2-dist (e v) (e 0)),mul_nonneg (sub_nonneg.mpr d) (by linarith [dist_nonneg (x:=e v) (y:=e 0)] : 0≤2+dist (e v) (e 0))])
    simpa only [mul_comm Real.pi 4] using v
  have two:2≤R:=by simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : 1≤(2:ℝ)) (show 1≤j+1 by omega))
  have dz:=distb 2 (by norm_num) two z (by norm_num;exact mem_closedBall_zero_iff.mp hz)
  have ar: A 2≤q^j*(4*Real.pi):=(all j le_rfl).trans (mul_le_mul_of_nonneg_left last (pow_nonneg qp.le _))
  calc
    _ ≤ B*(A 2-A (2/2)):=dz
    _ ≤ B*A 2:=mul_le_mul_of_nonneg_left (sub_le_self _ (aq _)) bp.le
    _ ≤ B*(q^j*(4*Real.pi)):=mul_le_mul_of_nonneg_left ar bp.le
    _ = _:=by ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.dyadic_bounded_distortion_center
