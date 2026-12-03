import TwoAxisHelicoid.TwoAxisLeafDoubleSheet
import Mathlib.Analysis.Normed.Module.FiniteDimension
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section

/-- The original approximating charts in any actual regular limit patch
are eventually immersed on one fixed closed parameter disk at its center. -/
theorem actual_regular_patch_eventually_uniform_immersions
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {L:Set E3} {x:E3} (Q:ActualRegularLimitPatch s a l L x):
    ∃ d:ℝ,0<d ∧ d<1/4096 ∧ ∀ᶠ j in (l:Filter ℕ),∀ z∈closedBall (0:ℂ) d,
      Injective (fderiv ℝ (fun z=>a j • s.position (Q.parameter j z)) z) := by
  let U:=ball (0:ℂ) (1/4096)
  have z0:(0:ℂ)∈U:=mem_ball_self (by norm_num)
  let D:=fderiv ℝ Q.position
  have nearRank:{T:ℂ→L[ℝ](Fin 3→ℝ)|Injective T}∈𝓝 (D 0):=
    (ContinuousLinearMap.isOpen_injective (𝕜:=ℝ) (E:=ℂ) (F:=Fin 3→ℝ)).mem_nhds (Q.regular 0 z0)
  obtain ⟨ε,ep,stable⟩:=Metric.mem_nhds_iff.mp nearRank
  have dcont:ContinuousAt D 0:=((Q.analytic 0 z0).contDiffAt (n:=2)).continuousAt_fderiv (by norm_num)
  obtain ⟨t,tn,tail⟩:=Metric.tendstoLocallyUniformlyOn_iff.mp Q.derivatives (ε/2) (half_pos ep) 0 z0
  rw [nhdsWithin_eq_nhds.mpr (isOpen_ball.mem_nhds z0)] at tn
  have dv:∀ᶠ z in 𝓝 (0:ℂ),dist (D z) (D 0)<ε/2:=Metric.tendsto_nhds.mp dcont _ (half_pos ep)
  obtain ⟨r,rp,rr⟩:=Metric.mem_nhds_iff.mp (inter_mem tn dv)
  let d:=min (r/2) ((1/4096)/2)
  have dp:0<d:=lt_min (half_pos rp) (by norm_num)
  have dr:d<r:=by linarith only [show d≤r/2 from min_le_left _ _,rp]
  have domain:d<1/4096:=by linarith only [show d≤(1/4096)/2 from min_le_right _ _]
  refine ⟨d,dp,domain,tail.mono ?_⟩
  intro j good z hz
  have pair:=rr (closedBall_subset_ball dr hz)
  apply stable
  apply mem_ball.mpr
  rw [dist_comm]
  have first:dist (D z) (D 0)<ε/2:=pair.2
  rw [dist_comm] at first
  exact (dist_triangle _ (D z) _).trans_lt (by linarith only [first,good z pair.1])
end
end TwoAxisHelicoid.Paper
