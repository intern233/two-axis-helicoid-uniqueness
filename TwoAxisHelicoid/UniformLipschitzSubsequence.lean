import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences
import Mathlib.Tactic

namespace TwoAxisHelicoid
open Set Metric Filter Topology
open scoped Topology NNReal BoundedContinuousFunction

/-- A uniformly bounded Lipschitz family on a compact parameter space
has an actual uniformly convergent subsequence. -/
theorem bounded_lipschitz_uniform_subsequence {K E : Type*} [MetricSpace K]
    [CompactSpace K] [NormedAddCommGroup E] [ProperSpace E]
    (F : ℕ → K → E) {L : ℝ≥0} (lipschitz : ∀ n, LipschitzWith L (F n))
    {B : ℝ} (bounded : ∀ n x, ‖F n x‖ ≤ B) :
    ∃ (σ : ℕ → ℕ) (f : K → E), StrictMono σ ∧ Continuous f ∧
      TendstoUniformly (fun n => F (σ n)) f atTop := by
  let G : ℕ → K →ᵇ E := fun n => BoundedContinuousFunction.mkOfCompact
    ⟨F n, (lipschitz n).continuous⟩
  have equicontinuous : Equicontinuous ((↑) : range G → K → E) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun t : ℝ => (L : ℝ)*t)
      (by simpa only [mul_zero, id_eq] using
        ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (L : ℝ)) (𝓝 (0 : ℝ)) (𝓝 (L : ℝ))).mul
          (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)))))
    intro x y i
    obtain ⟨n, hn⟩ := i.property
    rw [← hn]
    exact (lipschitz n).dist_le_mul x y
  have compact := BoundedContinuousFunction.arzela_ascoli (closedBall (0 : E) B)
    (isCompact_closedBall _ _) (range G) (by
      intro f x hf
      obtain ⟨n, rfl⟩ := hf
      exact mem_closedBall_zero_iff.mpr (bounded n x)) equicontinuous
  obtain ⟨g, _, σ, increasing, convergence⟩ := compact.tendsto_subseq
    (fun n => subset_closure (mem_range_self n))
  exact ⟨σ, g, increasing, g.continuous,
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp convergence⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.bounded_lipschitz_uniform_subsequence
