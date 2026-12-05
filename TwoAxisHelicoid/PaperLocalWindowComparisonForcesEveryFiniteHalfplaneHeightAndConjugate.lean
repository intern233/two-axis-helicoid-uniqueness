import TwoAxisHelicoid.PaperEverySuperlevelOfAnOmittedHalfPlaneGreenPoleHasFiniteHeight
import TwoAxisHelicoid.PaperTheCKMRComparisonIsLocalToEachPhysicalHeightWindow
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ComplexConjugate

/-- A holomorphic upper-half-plane height satisfying the physical weak
maximum principle on each interior height window has dense image up to
every finite boundary value. The height need not be bounded above. -/
theorem local_height_window_comparison_forces_the_entire_closed_halfplane
    {W:ℂ→ℂ}(an:AnalyticOnNhd ℂ W complexUnitDisk)(above:∀z∈complexUnitDisk,0<(W z).im)
    (compare:∀b>0,∀c>b,∀u:ℂ→ℝ,HarmonicOnNhd u complexUnitDisk→
      ∀B δ:ℝ,(∀z∈complexUnitDisk,u z≤B)→(∀z∈complexUnitDisk,(W z).im∉Ioo b c→u z≤δ)→
      ∀z∈complexUnitDisk,u z≤δ):
    ∀c:ℂ,0≤c.im→c∈closure (W '' complexUnitDisk):=by
  have inside(c:ℂ)(hc:0<c.im):c∈closure (W '' complexUnitDisk):=by
    rw [Metric.mem_closure_iff]
    intro δ dp
    by_contra! missed
    have omitted(z:ℂ)(hz:z∈complexUnitDisk):δ≤‖W z-c‖:=by
      simpa only [dist_eq_norm,norm_sub_rev c] using missed (W z) ⟨z,hz,rfl⟩
    let P:=fun z=>Real.log ‖W z-conj c‖-Real.log ‖W z-c‖
    have ph:HarmonicOnNhd P complexUnitDisk:=by
      intro z hz
      have nza:W z-conj c≠0:=by
        intro eq
        have ci:=congrArg Complex.im (sub_eq_zero.mp eq)
        rw [conj_im] at ci
        linarith [above z hz]
      have nzb:W z-c≠0:=norm_pos_iff.mp (dp.trans_le (omitted z hz))
      exact (((an z hz).sub analyticAt_const).harmonicAt_log_norm nza).sub (((an z hz).sub analyticAt_const).harmonicAt_log_norm nzb)
    have zero:(0:ℂ)∈complexUnitDisk:=by simp
    obtain ⟨⟨B,bound⟩,trap⟩:=omitted_pole_green_superlevels_are_trapped_in_finite_positive_height_windows c hc dp
    have pp:0<P 0:=(bound _ (above _ zero) (omitted _ zero)).1
    obtain ⟨b,bp,e,be,window⟩:=trap (P 0/2) (half_pos pp)
    have small:=compare b bp e be P ph B (P 0/2) (fun z hz=>(bound _ (above _ hz) (omitted _ hz)).2)
      (fun z hz out=>le_of_not_gt (fun big=>out (window _ (above _ hz) (omitted _ hz) big))) 0 zero
    exact (not_le_of_gt (half_lt_self pp)) small
  intro c hc
  let q:=fun r:ℝ=>c+(r:ℂ)*I
  have cont:Continuous q:=continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have f:Tendsto q (𝓝[>] (0:ℝ)) (𝓝 c):=by simpa [q] using (cont.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  apply isClosed_closure.mem_of_tendsto f
  filter_upwards [self_mem_nhdsWithin] with r hr
  apply inside
  change 0<(c+(r:ℂ)*I).im
  simp only [add_im,mul_im,ofReal_re,I_im,mul_one,ofReal_im,zero_mul,add_zero]
  linarith [show 0<r from hr]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.local_height_window_comparison_forces_the_entire_closed_halfplane
