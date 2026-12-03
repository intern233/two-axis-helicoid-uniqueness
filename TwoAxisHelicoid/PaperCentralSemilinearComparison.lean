import TwoAxisHelicoid.PaperCentralDiskBarrier

namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology InnerProductSpace Laplacian
open scoped Topology InnerProductSpace
noncomputable section

/-- Local comparison on an arbitrary open portion of a Euclidean disk. The finite
domain boundary has nonpositive data; the circular boundary is free. -/
theorem central_semilinear_disk_comparison {U : Set ℂ} {a : ℂ} {L c : ℝ} {S : ℂ→ℝ}
    (op : IsOpen U) (ha : a∈U) (Lp : 0<L) (cp : 0<c) (large : 4<c*L^2)
    (cont : ContinuousOn S (closure U∩closedBall a L))
    (regular : ∀ z∈U∩ball a L, AnalyticAt ℝ S z)
    (source : ∀ z∈U∩ball a L, c*Real.exp (2*S z) ≤ (Δ S) z)
    (edge : ∀ z∈frontier U∩closedBall a L, S z≤0) : S a≤0 := by
  by_contra! bad
  let K:=closure U∩closedBall a L
  let T:=fun z=>Real.exp (S z)*centralDiskWeight a L z
  have ac : a∈K := ⟨subset_closure ha,mem_closedBall_self Lp.le⟩
  have compact : IsCompact K := (isCompact_closedBall a L).of_isClosed_subset
    (isClosed_closure.inter isClosed_closedBall) inter_subset_right
  have wc : Continuous (centralDiskWeight a L) := by unfold centralDiskWeight; fun_prop
  have tc : ContinuousOn T K := cont.rexp.mul wc.continuousOn
  obtain ⟨z,hz,mx⟩:=compact.exists_isMaxOn ⟨a,ac⟩ tc
  have LS : L^2<T z := by
    apply lt_of_lt_of_le _ (mx ac)
    simpa [T,centralDiskWeight] using mul_lt_mul_of_pos_right (Real.one_lt_exp_iff.mpr bad) (sq_pos_of_pos Lp)
  have Zp : 0<centralDiskWeight a L z :=
    pos_of_mul_pos_right (lt_trans (sq_pos_of_pos Lp) LS) (Real.exp_pos _).le
  have inside : z∈ball a L := by
    rw [centralDiskWeight_norm] at Zp
    rw [mem_ball,dist_eq_norm]
    nlinarith [norm_nonneg (z-a),sq_nonneg (‖z-a‖-L)]
  have zu : z∈U := by
    by_contra outside
    have hf : z∈frontier U := ⟨hz.1,by simpa [op.interior_eq] using outside⟩
    have h0:=edge z ⟨hf,hz.2⟩
    have eu : Real.exp (S z)≤1 := Real.exp_le_one_iff.mpr h0
    have wu : centralDiskWeight a L z≤L^2 := by rw [centralDiskWeight_norm];linarith [sq_nonneg ‖z-a‖]
    exact LS.not_ge ((mul_le_mul_of_nonneg_right eu Zp.le).trans (by simpa using wu))
  have hs:=regular z ⟨zu,inside⟩
  have hb:=centralDiskBarrier_analytic inside
  have hm : IsLocalMin (centralDiskBarrier a L-S) z := by
    filter_upwards [op.mem_nhds zu,isOpen_ball.mem_nhds inside] with w wu wi
    have hm' := mx (show w∈K from ⟨subset_closure wu,ball_subset_closedBall wi⟩)
    have wp:=centralDiskWeight_pos wi
    have ln:=Real.log_le_log (mul_pos (Real.exp_pos _) wp) hm'
    change Real.log (Real.exp (S w)*centralDiskWeight a L w) ≤
      Real.log (Real.exp (S z)*centralDiskWeight a L z) at ln
    rw [Real.log_mul (Real.exp_pos _).ne' wp.ne',Real.log_mul (Real.exp_pos _).ne' Zp.ne',
      Real.log_exp,Real.log_exp] at ln
    change Real.log (L^2)-Real.log (centralDiskWeight a L z)-S z ≤
      Real.log (L^2)-Real.log (centralDiskWeight a L w)-S w
    linarith
  have hΔ:=analytic_plane_laplacian_nonnegative_at_minimum (hb.sub hs) hm
  rw [hb.contDiffAt.laplacian_sub hs.contDiffAt,centralDiskBarrier_laplacian inside] at hΔ
  have bound := (source z ⟨zu,inside⟩).trans (sub_nonneg.mp hΔ)
  rw [le_div_iff₀ (sq_pos_of_pos Zp),two_mul (S z),Real.exp_add,←sq] at bound
  have hpower := (sq_lt_sq₀ (sq_nonneg L) (mul_pos (Real.exp_pos _) Zp).le).mpr LS
  have lower := mul_lt_mul_of_pos_left hpower cp
  have upper := mul_lt_mul_of_pos_right large (sq_pos_of_pos Lp)
  nlinarith

end
end TwoAxisHelicoid.Paper
