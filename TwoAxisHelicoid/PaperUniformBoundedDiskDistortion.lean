import TwoAxisHelicoid.PlaneDistortionPowerModulus

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Metric Set Filter MeasureTheory Topology

/-- The image of the central unit disk under a bounded planar chart
of prescribed distortion has uniformly small diameter when its source
disk is sufficiently large. The radius depends only on the distortion
and requested diameter, never on the chart. -/
theorem bounded_distortion_large_disk_small_center {K ε:ℝ} (kp:0<K) (ep:0<ε):
    ∃R:ℝ,1<R ∧ ∀e:OpenPartialHomeomorph ℂ ℂ,closedBall (0:ℂ) R⊆e.source →
      (∀z∈ball (0:ℂ) R,‖e z‖≤1) →
      (∀z:ℂ,0<‖z‖→‖z‖≤R→ContDiffAt ℝ 1 e z) →
      (∀z:ℂ,0<‖z‖→‖z‖≤R→∀v:ℂ,‖fderiv ℝ e z v‖^2≤K*|(fderiv ℝ e z).det| *‖v‖^2) →
      ∀z∈closedBall (0:ℂ) 1,∀w∈closedBall (0:ℂ) 1,dist (e z) (e w)<ε:=by
  let B:=16*Real.pi*K
  have bp:0<B:=by dsimp [B];positivity
  obtain ⟨N,hn⟩:=exists_nat_gt (B*(4*Real.pi)/(ε^2))
  have cost:B*(4*Real.pi)<(N:ℝ)*ε^2:=(div_lt_iff₀ (sq_pos_of_pos ep)).mp hn
  let r(j:ℕ):ℝ:=2^j
  have rp(j:ℕ):0<r j:=by dsimp [r];positivity
  have grow:Monotone r:=by intro i j hh;exact pow_le_pow_right₀ (by norm_num) hh
  let R:=r (N+1)
  have large:1<R:= lt_of_lt_of_le (by change (1:ℝ)<2^1;norm_num : 1 < r 1) (grow (by omega))
  refine ⟨R,large,?_⟩
  intro e dom bound diff distort z hz w hw
  let A:=planeDiskImageArea e
  have area:A R≤4*Real.pi:=by
    have near:=plane_disk_area_le_dist_bound e (zero_lt_one.trans large) (B:=4) (fun q hq=>by
      have tr:=dist_triangle (e q) 0 (e 0)
      rw [dist_zero_right,dist_zero_left] at tr
      have d:dist (e q) (e 0)≤2:=by linarith [bound q hq,bound 0 (mem_ball_self (zero_lt_one.trans large))]
      nlinarith [dist_nonneg (x:=e q) (y:=e 0),mul_nonneg (sub_nonneg.mpr d) (by linarith [dist_nonneg (x:=e q) (y:=e 0)] : 0≤2+dist (e q) (e 0))])
    simpa only [mul_comm (Real.pi) 4] using near
  let D:=dist (e z) (e w)^2
  have step(j:ℕ)(jl:j<N):D≤B*(A (r (j+1))-A (r j)):=by
    have fit:r (j+1)≤R:=grow (by omega)
    have half:r (j+1)/2=r j:=by dsimp [r];rw [pow_succ];ring
    have zr:z∈closedBall (0:ℂ) (r (j+1)/2):=by rw [half];exact closedBall_subset_closedBall (grow (Nat.zero_le j)) hz
    have wr:w∈closedBall (0:ℂ) (r (j+1)/2):=by rw [half];exact closedBall_subset_closedBall (grow (Nat.zero_le j)) hw
    have d:=distorted_half_disk_distance e (rp (j+1)) kp.le ((closedBall_subset_closedBall fit).trans dom)
      (fun q qp ql=>diff q qp (ql.trans fit)) (fun q qp ql=>distort q qp (ql.trans fit)) zr wr
    rwa [half] at d
  have total(j:ℕ)(jl:j≤N):(j:ℝ)*D≤B*A (r j):=by
    induction j with
    | zero => rw [Nat.cast_zero,zero_mul];exact mul_nonneg bp.le ENNReal.toReal_nonneg
    | succ j ih =>
      have p:=ih (Nat.le_trans (Nat.le_succ j) jl)
      have d:=step j (by omega)
      rw [Nat.cast_succ]
      nlinarith
  have mono:A (r N)≤A R:=measureReal_mono (μ:=volume)
    (image_mono (ball_subset_ball (grow (Nat.le_succ N)))) (plane_disk_image_measure_finite e dom)
  have bd: (N:ℝ)*D≤B*(4*Real.pi):=(total N le_rfl).trans (mul_le_mul_of_nonneg_left (mono.trans area) bp.le)
  by_contra! bad
  have sq:ε^2≤D:=by dsimp [D];exact pow_le_pow_left₀ ep.le bad 2
  linarith only [bd,cost,mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg N)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.bounded_distortion_large_disk_small_center
