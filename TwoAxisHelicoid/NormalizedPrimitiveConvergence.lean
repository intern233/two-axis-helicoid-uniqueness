import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Analysis.Complex.Basic

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology

/-- Uniform convergence of actual differentials on interior compact
sets implies local uniform convergence of their equally normalized
primitives. The estimate follows along actual straight line segments. -/
theorem normalized_primitive_locally_uniform_limit {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι}
    {F : ι → ℂ → E} {f : ℂ → E}
    {D : ι → ℂ → ℂ →L[ℝ] E} {d : ℂ → ℂ →L[ℝ] E} {r : ℝ} (rp : 0<r)
    (center : ∀ i, F i 0 = f 0)
    (derivative : ∀ i z, z∈ball 0 r → HasFDerivAt (F i) (D i z) z)
    (limitDerivative : ∀ z∈ball 0 r, HasFDerivAt f (d z) z)
    (convergence : TendstoLocallyUniformlyOn D d l (ball 0 r)) :
    TendstoLocallyUniformlyOn F f l (ball 0 r) := by
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε ep x hx
  let ρ := (‖x‖+r)/2
  have xp : ‖x‖<r := mem_ball_zero_iff.mp hx
  have positive : 0<ρ := by dsimp [ρ]; positivity
  have inside : ρ<r := by dsimp [ρ]; linarith
  have room : ‖x‖<ρ := by dsimp [ρ]; linarith
  have sub : closedBall (0 : ℂ) ρ ⊆ ball 0 r := by
    intro z hz
    exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt inside)
  have uniform := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall (0 : ℂ) ρ)).mp (convergence.mono sub)
  let δ := ε/(ρ+1)
  have dp : 0<δ := div_pos ep (by linarith)
  refine ⟨ball (0 : ℂ) ρ, mem_nhdsWithin_of_mem_nhds
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr room)), ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp uniform δ dp] with i hi
  intro y hy
  have bounds (z : ℂ) (hz : z∈closedBall 0 ρ) : ‖d z-D i z‖≤δ := by
    simpa only [dist_eq_norm] using (hi z hz).le
  have estimate := (convex_closedBall (0 : ℂ) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => ((limitDerivative z (sub hz)).sub (derivative i z (sub hz))).hasFDerivWithinAt)
    bounds (mem_closedBall_self positive.le) (ball_subset_closedBall hy)
  simp only [Pi.sub_apply, center, sub_self, sub_zero] at estimate
  have ym : ‖y‖≤ρ := (mem_ball_zero_iff.mp hy).le
  rw [dist_eq_norm]
  apply estimate.trans_lt
  calc
    δ*‖y‖ ≤ δ*ρ := mul_le_mul_of_nonneg_left ym dp.le
    _ < δ*(ρ+1) := mul_lt_mul_of_pos_left (by linarith) dp
    _ = ε := div_mul_cancel₀ ε (by linarith : ρ+1≠0)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.normalized_primitive_locally_uniform_limit
