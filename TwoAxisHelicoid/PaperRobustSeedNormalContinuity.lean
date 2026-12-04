import TwoAxisHelicoid.PaperJointSpatialSeedConvergence
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology

theorem continuousOn_chosen_physical_limit {ι P M E : Type*} [PseudoMetricSpace P] [PseudoMetricSpace E]
    {l : Filter ι} [NeBot l] (X : ι → M → P) (R : M → E) (U : Set P) (V : P → E)
    (seeds : ∀ y ∈ U, ∃ γ : ι → M, Tendsto (fun j => X j (γ j)) l (𝓝 y))
    (law : ∀ y ∈ U, ∀ ε > 0, ∃ r > 0, ∀ᶠ j in l, ∀ q, dist (X j q) y < r → dist (R q) (V y) < ε) :
    ContinuousOn V U := by
  have limit (y : P) (yu : y ∈ U) (γ : ι → M) (cv : Tendsto (fun j => X j (γ j)) l (𝓝 y)) :
      Tendsto (fun j => R (γ j)) l (𝓝 (V y)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    obtain ⟨r,rp,ctrl⟩ := law y yu ε ep
    filter_upwards [ctrl,cv (ball_mem_nhds y rp)] with j h near using h _ near
  apply Metric.continuousOn_iff.mpr
  intro y yu ε ep
  obtain ⟨r,rp,ctrl⟩ := law y yu (ε/2) (half_pos ep)
  refine ⟨r,rp,?_⟩
  intro z zu zr
  obtain ⟨γ,cv⟩ := seeds z zu
  have weak : dist (V z) (V y) ≤ ε/2 := by
    apply le_of_tendsto ((limit z zu γ cv).dist tendsto_const_nhds)
    filter_upwards [ctrl,cv (isOpen_ball.mem_nhds zr)] with j h near using (h _ near).le
  exact weak.trans_lt (half_lt_self ep)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.continuousOn_chosen_physical_limit

