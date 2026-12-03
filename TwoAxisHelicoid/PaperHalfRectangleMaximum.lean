import TwoAxisHelicoid.PaperEnergyRectangleOscillation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter MeasureTheory Metric Complex Bornology
open scoped Topology Interval

/-- An open interior map cannot have a positive maximum modulus there. -/
private theorem no_positive_open_max {f : ℂ → ℂ} {z : ℂ} (nz : 0 < ‖f z‖)
    (op : 𝓝 (f z) ≤ Filter.map f (𝓝 z))
    (mx : ∀ᶠ w in 𝓝 z, ‖f w‖ ≤ ‖f z‖) : False := by
  have im : ∀ᶠ w in 𝓝 (f z), ‖w‖ ≤ ‖f z‖ := op mx
  have c : Continuous (fun t : ℝ => (1+t) • f z) := (continuous_const.add continuous_id).smul continuous_const
  have tnd : Tendsto (fun t : ℝ => (1+t) • f z) (𝓝[>] (0:ℝ)) (𝓝 (f z)) := by
    simpa only [add_zero,one_smul] using (c.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,tp,le⟩ := (pos.and (tnd im)).exists
  change ‖(1+t) • f z‖ ≤ ‖f z‖ at le
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 + t)] at le
  nlinarith [mul_pos tp nz]

/-- Maximum principle between two finite rectangular cuts and the physical seam. -/
theorem half_rectangle_shell_maximum {f : ℂ → ℂ} {a b K : ℝ} (kp : 0 ≤ K)
    (hc : ∀ z : ℂ, 0 ≤ z.re → a ≤ halfRectRadius z → halfRectRadius z ≤ b → ContinuousAt f z)
    (op : ∀ z : ℂ, 0 < z.re → a < halfRectRadius z → halfRectRadius z < b →
      𝓝 (f z) ≤ Filter.map f (𝓝 z))
    (bd : ∀ z : ℂ, 0 ≤ z.re → a ≤ halfRectRadius z → halfRectRadius z ≤ b →
      z.re = 0 ∨ halfRectRadius z = a ∨ halfRectRadius z = b → ‖f z‖ ≤ K)
    {w : ℂ} (wp : 0 ≤ w.re) (wa : a ≤ halfRectRadius w) (wb : halfRectRadius w ≤ b) : ‖f w‖ ≤ K := by
  let U := {z : ℂ | 0 ≤ z.re ∧ a ≤ halfRectRadius z ∧ halfRectRadius z ≤ b}
  have closed : IsClosed U := (isClosed_le continuous_const continuous_re).inter
    ((isClosed_le continuous_const halfRectRadius_continuous).inter
    (isClosed_le halfRectRadius_continuous continuous_const))
  have sub : U ⊆ closedBall (0 : ℂ) (2*b) := by
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    have xr : z.re ≤ b := (le_max_left _ _).trans hz.2.2
    have yi : |z.im| ≤ b := (le_max_right _ _).trans hz.2.2
    have bound := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg hz.1] at bound
    linarith
  have compact := (isCompact_closedBall (0 : ℂ) (2*b)).of_isClosed_subset closed sub
  have wu : w ∈ U := ⟨wp,wa,wb⟩
  obtain ⟨z,hz,mx⟩ := compact.exists_isMaxOn ⟨w,wu⟩ (show ContinuousOn (fun z => ‖f z‖) U by
    intro v hv
    exact (hc v hv.1 hv.2.1 hv.2.2).norm.continuousWithinAt)
  apply (mx wu).trans
  by_contra! bad
  by_cases edge : z.re = 0 ∨ halfRectRadius z = a ∨ halfRectRadius z = b
  · exact bad.not_ge (bd z hz.1 hz.2.1 hz.2.2 edge)
  push Not at edge
  have x := lt_of_le_of_ne hz.1 (Ne.symm edge.1)
  have y := lt_of_le_of_ne hz.2.1 (Ne.symm edge.2.1)
  have t := lt_of_le_of_ne hz.2.2 edge.2.2
  apply no_positive_open_max (kp.trans_lt bad) (op z x y t)
  filter_upwards [(continuous_re.continuousAt (x:=z)).tendsto.eventually (Ioi_mem_nhds x),
    (halfRectRadius_continuous.continuousAt (x:=z)).tendsto.eventually (Ioi_mem_nhds y),
    (halfRectRadius_continuous.continuousAt (x:=z)).tendsto.eventually (Iio_mem_nhds t)] with v vx vy vt
  exact mx ⟨vx.le,vy.le,vt.le⟩

end TwoAxisHelicoid.Paper
