import TwoAxisHelicoid.ProperPlaneLineSides
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function Metric

theorem proper_plane_line_unbounded (ξ : ℝ → ℂ) (closed : IsClosedEmbedding ξ) (B : ℝ) :
    ∃ t, B<‖ξ t‖ := by
  by_contra bounded
  push Not at bounded
  have all : ξ ⁻¹' closedBall (0 : ℂ) B=univ := by
    ext t
    simp only [mem_preimage,mem_closedBall,dist_zero_right,mem_univ,iff_true]
    exact bounded t
  have compact := closed.isCompact_preimage (isCompact_closedBall (0 : ℂ) B)
  rw [all] at compact
  exact noncompact_univ ℝ compact

/-- A proper line missing the unit circle misses its entire closed disk.
The essential point is properness; no assertion about an arbitrary
bounded or nonproper curve is used. -/
theorem proper_plane_line_avoiding_circle_misses_disk
    (ξ : ℝ → ℂ) (closed : IsClosedEmbedding ξ)
    (boundary : ∀ t, ξ t∉sphere (0 : ℂ) 1) :
    ∀ t, ξ t∉closedBall (0 : ℂ) 1 := by
  obtain ⟨r,large⟩ := proper_plane_line_unbounded ξ closed 1
  intro t small
  have inside : ‖ξ t‖≤1 := by simpa only [mem_closedBall,dist_zero_right] using small
  obtain ⟨s,equal⟩ := intermediate_value_univ t r closed.continuous.norm ⟨inside,large.le⟩
  apply boundary s
  simpa only [mem_sphere,dist_zero_right] using equal

theorem proper_plane_line_avoiding_jordan_boundary_misses_filling
    (ξ : ℝ → ℂ) (closed : IsClosedEmbedding ξ) (H : ℂ ≃ₜ ℂ)
    (boundary : ∀ t, H (ξ t)∉sphere (0 : ℂ) 1) :
    ∀ t, ξ t∉H.symm '' closedBall (0 : ℂ) 1 := by
  have outside := proper_plane_line_avoiding_circle_misses_disk
    (H ∘ ξ) (H.isClosedEmbedding.comp closed) boundary
  intro t inside
  obtain ⟨z,hz,equal⟩ := inside
  have image : z=H (ξ t) := by simpa using congrArg H equal
  apply outside t
  change H (ξ t)∈closedBall (0 : ℂ) 1
  rw [← image]
  exact hz

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.proper_plane_line_avoiding_jordan_boundary_misses_filling
