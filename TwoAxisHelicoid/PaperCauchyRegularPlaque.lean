import TwoAxisHelicoid.PaperCompactPlaquePathTrap
import Mathlib.Topology.Path
import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.Cauchy

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
open scoped Topology

/-- A Cauchy sequence whose entire sufficiently small intrinsic
neighborhood approaches a regular ambient point is captured by a single
compact chart when the chart boundaries have a common spatial barrier. -/
theorem cauchy_converges_in_regular_plaque {M V:Type*} [MetricSpace M] [MetricSpace V]
    (X:M→V) {u:ℕ→M} (cauchy:CauchySeq u) {z:V}
    (near:∀ e:ℝ,0<e → ∃ d:ℝ,0<d ∧ ∃ N:ℕ,∀ n≥N,∀ q:M,
      dist q (u n)<d → dist (X q) z<e)
    (paths:∀ p q:M,∀ d:ℝ,dist q p<d → ∃ γ:Path p q,∀ t,dist (γ t) p<d)
    (charts:∃ η b:ℝ,0<η ∧ 0<b ∧ ∀ p:M,dist (X p) z<η →
      ∃ (r:ℝ) (f:ℂ→M),ContinuousOn f (closedBall 0 r) ∧ IsOpen (f '' ball 0 r) ∧
      p∈f '' ball 0 r ∧ ∀ w:ℂ,dist w 0=r → b≤dist (X (f w)) (X p)) :
    ∃ p:M,Tendsto u atTop (𝓝 p) := by
  obtain ⟨η,b,ηp,bp,charts⟩ := charts
  let e:=min η (b/3)
  have ep : 0<e := lt_min ηp (by linarith)
  obtain ⟨d,dp,N,prox⟩ := near e ep
  obtain ⟨K,pair⟩ := Metric.cauchySeq_iff.mp cauchy d dp
  let k:=max K N
  have kp : dist (X (u k)) z<e := prox k (le_max_right _ _) _ (by simpa using dp)
  obtain ⟨r,f,cf,ofp,pin,fence⟩ := charts (u k) (kp.trans_le (min_le_left _ _))
  have trapped : ∀ᶠ n in atTop,u n∈f '' closedBall 0 r := by
    filter_upwards [eventually_ge_atTop k] with n hn
    obtain ⟨γ,tube⟩ := paths (u k) (u n) d (pair n ((le_max_left _ _).trans hn) k (le_max_left _ _))
    have small (t:unitInterval) : dist (X (γ t)) (X (u k))<b := by
      have close := prox k (le_max_right _ _) (γ t) (tube t)
      have triangle:=dist_triangle_right (X (γ t)) (X (u k)) z
      have eb : e≤b/3 := min_le_right _ _
      linarith
    have hit : γ 0∈f '' ball 0 r := by rw [γ.source]; exact pin
    have endpt := disk_plaque_traps_connected_family cf ofp X fence γ.continuous hit small 1
    rw [γ.target] at endpt
    exact image_mono ball_subset_closedBall endpt
  have compact := (isCompact_closedBall (0:ℂ) r).image_of_continuousOn cf
  obtain ⟨p,_,hp⟩ := compact.isSeqCompact.exists_tendsto_of_frequently_mem trapped.frequently cauchy
  exact ⟨p,hp⟩

end TwoAxisHelicoid.Paper
