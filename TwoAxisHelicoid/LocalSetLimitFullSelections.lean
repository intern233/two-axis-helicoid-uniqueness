import TwoAxisHelicoid.LocalSetLimitPointSequences
import Mathlib.Topology.MetricSpace.HausdorffDistance

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Metric

/-- Eventual hits of every neighborhood select convergent actual points
at every original sequence index. No separate subsequence is taken;
this permits simultaneous limits along one common ultrafilter. -/
theorem local_set_hits_have_full_converging_selection {E M : Type*} [PseudoMetricSpace E]
    (X : ℕ → M → E) {x : E}
    (hits : ∀ V∈𝓝 x, ∀ᶠ n in atTop,∃ p:M,X n p∈V) :
    ∃ p:ℕ → M,Tendsto (fun n => X n (p n)) atTop (𝓝 x) := by
  classical
  obtain ⟨_,p,_⟩ := (hits univ (Filter.univ_mem)).exists
  let _ : Nonempty M := ⟨p⟩
  have choice (n:ℕ) : ∃ p:M,
      dist x (X n p)< infDist x (range (X n))+1/((n:ℝ)+1) := by
    obtain ⟨y,⟨p,rfl⟩,near⟩ := (infDist_lt_iff (range_nonempty (X n))).mp
      (show infDist x (range (X n))< infDist x (range (X n))+1/((n:ℝ)+1) by
        have hp : (0:ℝ)<1/((n:ℝ)+1) := by positivity
        linarith)
    exact ⟨p,near⟩
  choose p bound using choice
  refine ⟨p,Metric.tendsto_nhds.mpr ?_⟩
  intro ε εp
  have near := hits (ball x (ε/2)) (ball_mem_nhds x (half_pos εp))
  have small : ∀ᶠ n:ℕ in atTop,1/((n:ℝ)+1)<ε/2 :=
    (tendsto_order.mp tendsto_one_div_add_atTop_nhds_zero_nat).2 _ (half_pos εp)
  filter_upwards [near,small] with n hn hs
  obtain ⟨q,hq⟩ := hn
  have upper : infDist x (range (X n))≤dist x (X n q) := infDist_le_dist_of_mem ⟨q,rfl⟩
  have distance : dist x (X n q)<ε/2 := by simpa [dist_comm] using hq
  have approximation := bound n
  rw [dist_comm]
  linarith

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.local_set_hits_have_full_converging_selection
