import TwoAxisHelicoid.PaperTwoAxesNormalization
import TwoAxisHelicoid.HeightStraightLineRegular

/-!
Two actual orthogonal lines yield an actual regular height chart at
every point of a normalized axis. This does not assert that the whole
end is regular for this choice of height, or select an asymptotic axis.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set
open scoped Topology ContDiff Manifold

/-- After normalizing two actual orthogonal lines, every height is met
at exactly one point of the chosen vertical axis, and that actual point
has a genuine height coordinate on the surface. All line parameters and
the induced harmonic atlas are constructed. -/
theorem PaperSurface.two_axes_regular_height_points (s : PaperSurface)
    (P Q V W : Fin 3 → ℝ) (vne : V ≠ 0) (wne : W ≠ 0)
    (orth : V ⬝ᵥ W = 0)
    (lv : ∀ r : ℝ, P + r • V ∈ range s.position)
    (lw : ∀ r : ℝ, Q + r • W ∈ range s.position) :
    ∃ F : HelicoidSpatialFrame, ∃ S : ChartedSpace ℂ s.carrier, let _ := S
      IsManifold 𝓘(ℂ,ℂ) ω s.carrier ∧
      (∀ e ∈ atlas ℂ s.carrier, HarmonicImmersionChart (F.homeo ∘ s.position) e) ∧
      ∀ t : ℝ, ∃ p : s.carrier, F.homeo (s.position p) = ![0, 0, t] ∧
        (∀ q : s.carrier, F.homeo (s.position q) = ![0, 0, t] → q = p) ∧
        ∃ e : OpenPartialHomeomorph s.carrier (ℝ × ℝ), p ∈ e.source ∧
          ∀ w ∈ e.target, F.homeo (s.position (e.symm w)) 2 = w.2 := by
  obtain ⟨F, allAxes⟩ := s.orthogonal_lines_axes_frame P Q V W vne wne orth lv lw
  obtain ⟨axes, _, _⟩ := allAxes 1 one_ne_zero
  let t := s.transport F
  obtain ⟨S, manifold, charts⟩ := punctured_torus_minimal_induced_harmonic_atlas
    t.topologicalType t.smooth t.immersion t.minimal
  let : ChartedSpace ℂ s.carrier := S
  let : IsManifold 𝓘(ℂ,ℂ) ω s.carrier := manifold
  refine ⟨F, S, manifold, charts, ?_⟩
  intro h
  exact @physical_vertical_axis_height_charts s.carrier s.topology S manifold
    (F.homeo ∘ s.position) t.closedEmbedding.isEmbedding charts axes.vertical h

end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.PaperSurface.two_axes_regular_height_points
