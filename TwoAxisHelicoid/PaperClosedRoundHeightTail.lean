import TwoAxisHelicoid.PaperHeightLevelExterior
import Mathlib.Analysis.Complex.OpenMapping

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology

/-- The round physical subend includes its one finite boundary circle. -/
abbrev BBClosedRoundTail (r ρ : ℝ) := {z : ℂ // r<‖z‖ ∧ ‖z‖≤ρ}

/-- Height is an open coordinate on a closed round tail away from the
finite boundary, whose height image is bounded by compactness. -/
theorem closed_round_tail_height_open_at_large_values {r ρ R : ℝ} (lt : r<ρ) (small : ρ<R)
    {W : ℂ→ℂ} (an : AnalyticOnNhd ℂ W {z : ℂ | r<‖z‖ ∧ ‖z‖<R})
    (inj : InjOn W {z : ℂ | r<‖z‖ ∧ ‖z‖<R}) :
    ∃ B : ℝ, ∀ p : BBClosedRoundTail r ρ, B<‖W p.val‖ →
      Set.range (fun z : BBClosedRoundTail r ρ => W z.val)∈𝓝 (W p.val) := by
  have ca : ContinuousOn W (sphere (0:ℂ) ρ) := by
    apply an.continuousOn.mono
    intro z hz
    rw [mem_sphere,dist_zero_right] at hz
    exact ⟨hz ▸ lt,hz ▸ small⟩
  obtain ⟨B,bound⟩ := (isCompact_sphere (0:ℂ) ρ).exists_bound_of_continuousOn ca
  refine ⟨B,?_⟩
  intro p big
  have s : ‖p.val‖<ρ := lt_of_le_of_ne p.property.2 (fun e=>
    (not_le_of_gt big) (bound p.val (by simpa [mem_sphere,dist_zero_right] using e)))
  let S := {z : ℂ | r<‖z‖ ∧ ‖z‖<ρ}
  have op : IsOpen S := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have ps : p.val∈S := ⟨p.property.1,s⟩
  have ori {z : ℂ} (h : z∈S) : z∈{u : ℂ | r<‖u‖ ∧ ‖u‖<R} := ⟨h.1,h.2.trans small⟩
  have nc : ¬∀ᶠ z in 𝓝 p.val, W z=W p.val := by
    intro same
    have ev : ∀ᶠ z in 𝓝[≠] p.val, z≠p.val ∧ z∈S ∧ W z=W p.val := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (op.mem_nhds ps),
        same.filter_mono nhdsWithin_le_nhds] with z hn hz he using ⟨hn,hz,he⟩
    obtain ⟨z,hn,hz,eq⟩ := ev.exists
    exact hn (inj (ori hz) (ori ps) eq)
  have n : W '' S∈𝓝 (W p.val) := ((an p.val (ori ps)).eventually_constant_or_nhds_le_map_nhds.resolve_left nc)
    (image_mem_map (op.mem_nhds ps))
  exact Filter.mem_of_superset n (by rintro _ ⟨z,hz,rfl⟩; exact ⟨⟨z,hz.1,hz.2.le⟩,rfl⟩)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.closed_round_tail_height_open_at_large_values
