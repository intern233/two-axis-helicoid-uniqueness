import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Tactic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Filter Set Metric Topology
open scoped Topology

/-- Common-filter compactness on an exhaustion by Euclidean balls. Bounds and
regularity on each ball are needed only eventually along the given ultrafilter. -/
theorem locally_uniform_limit_of_eventual_C1_bounds
    {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    (l : Ultrafilter ι) (F : ι → ℂ → V)
    (bound : ∀ R : ℝ, 0 < R → ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ j in (l : Filter ι),
      ∀ z ∈ ball (0 : ℂ) R, ‖F j z‖ ≤ B ∧ DifferentiableAt ℝ (F j) z ∧
        ‖fderiv ℝ (F j) z‖ ≤ B) :
    ∃ g : ℂ → V, TendstoLocallyUniformly F g (l : Filter ι) := by
  have cluster (z : ℂ) : ∃ v : V, Tendsto (fun j => F j z) l (𝓝 v) := by
    obtain ⟨B, _, hb⟩ := bound (‖z‖+1) (by positivity)
    have hz : z ∈ ball (0 : ℂ) (‖z‖ + 1) := by simp
    have hmem : closedBall (0 : V) B ∈ l.map (fun j => F j z) := by
      change ∀ᶠ j in (l : Filter ι), F j z ∈ closedBall 0 B
      filter_upwards [hb] with j hj
      simpa using (hj z hz).1
    obtain ⟨v, _, hv⟩ := (isCompact_closedBall (0 : V) B).ultrafilter_le_nhds' _ hmem
    exact ⟨v, hv⟩
  choose g hg using cluster
  refine ⟨g, Metric.tendstoLocallyUniformly_iff.mpr ?_⟩
  intro ε hε a
  let R := ‖a‖+2
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨B, hB, hb⟩ := bound R hR
  have ha : a ∈ ball (0 : ℂ) R := by simp [R]
  have lips : ∀ᶠ j in (l : Filter ι), ∀ x ∈ ball (0 : ℂ) R, ∀ y ∈ ball 0 R,
      dist (F j x) (F j y) ≤ B * dist x y := by
    filter_upwards [hb] with j hj x hx y hy
    simpa only [dist_eq_norm] using (convex_ball (0 : ℂ) R).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hj z hz).2.1) (fun z hz => (hj z hz).2.2) hy hx
  let r := min 1 (ε / (4*(B+1)))
  have den : 0 < 4*(B+1) := by positivity
  have hr : 0 < r := lt_min (by norm_num) (div_pos hε den)
  refine ⟨ball a r, ball_mem_nhds a hr, ?_⟩
  have haε := (Metric.tendsto_nhds.mp (hg a)) (ε/2) (by positivity)
  filter_upwards [lips, haε] with j hj hja y hy
  have hyd : dist y a < r := hy
  have hyR : y ∈ ball (0 : ℂ) R := by
    have h := dist_triangle y a 0
    change dist y 0 < ‖a‖+2
    have h1 : dist y a < 1 := hyd.trans_le (min_le_left _ _)
    rw [dist_zero_right a] at h
    linarith only [h, h1]
  have hsmall : B * dist y a < ε / 4 := by
    have h := (lt_div_iff₀ den).mp (hyd.trans_le (min_le_right _ _))
    nlinarith only [h, dist_nonneg (x := y) (y := a)]
  have hlim : dist (g y) (g a) ≤ B * dist y a :=
    le_of_tendsto ((hg y).dist (hg a)) (lips.mono fun _ h => h y hyR a ha)
  calc
    dist (g y) (F j y) ≤ dist (g y) (g a) + dist (g a) (F j a) + dist (F j a) (F j y) :=
      by linarith only [dist_triangle (g y) (F j a) (F j y), dist_triangle (g y) (g a) (F j a)]
    _ < ε := by
      rw [dist_comm (g a) (F j a), dist_comm (F j a) (F j y)]
      linarith only [hlim,hsmall,hja,hj y hyR a ha]

#print axioms locally_uniform_limit_of_eventual_C1_bounds
end TwoAxisHelicoid.Paper
