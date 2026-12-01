import TwoAxisHelicoid.PuncturedTorusRealOrientation
import TwoAxisHelicoid.ChartedSurfaceReflectionImage
import TwoAxisHelicoid.HorizontalLineSchwarz
import TwoAxisHelicoid.OriginalSurfaceNonperiodicity
import TwoAxisHelicoid.OpenPuncturedCoreConnectivity

namespace TwoAxisHelicoid
open Complex Set Topology Matrix
open scoped Topology ContDiff Manifold

/-- Schwarz reflection about any actual horizontal line on the original
real minimal surface. The harmonic atlas is constructed from that immersion;
there is no conformal compactification or end-curvature input. -/
theorem original_horizontal_line_reflection (s : OriginalSmoothHelicoid)
    (c : ℂ) (unit : ‖c‖ = 1) (A : Fin 3 → ℝ)
    (line : ∀ r : ℝ, A + r • ![c.re, c.im, 0] ∈ range s.position) :
    ∃ f : s.carrier ≃ₜ s.carrier,
      (∀ q, s.position (f q) = horizontalLineHalfTurn A ![c.re, c.im, 0] (s.position q)) ∧
      Function.Involutive f := by
  obtain ⟨S, complexStructure, charts⟩ :=
    punctured_torus_minimal_induced_harmonic_atlas s.topologicalType s.smooth s.immersion s.minimal
  let _ := S
  let _ := complexStructure
  let _ := punctured_torus_is_path_connected s.modelTorus
  let _ : ConnectedSpace s.carrier :=
    s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  let R := lineAxisCoordinates c unit A
  have harmonic (e : OpenPartialHomeomorph s.carrier ℂ) (he : e ∈ atlas ℂ s.carrier) :
      HarmonicImmersionChart (R ∘ s.position) e := by
    intro z hz
    obtain ⟨h, conf, inj⟩ := charts e he z hz
    exact lineAxisCoordinates_harmonic_chart c unit A h conf inj
  have axis (r : ℝ) : (![r, 0, 0] : Fin 3 → ℝ) ∈ range (R ∘ s.position) := by
    obtain ⟨q, hq⟩ := line r
    exact ⟨q, (congrArg R hq).trans (lineAxisCoordinates_line c unit A r)⟩
  obtain ⟨f, equation, involutive⟩ := charted_closed_surface_horizontal_half_turn
    (R.isClosedEmbedding.comp s.closedEmbedding) harmonic axis
  refine ⟨f, ?_, involutive⟩
  intro q
  exact R.injective ((equation q).trans (lineAxisCoordinates_half_turn c unit A (s.position q)).symm)

theorem horizontalLineHalfTurn_height (A P : Fin 3 → ℝ) (c : ℂ) :
    horizontalLineHalfTurn A ![c.re, c.im, 0] P 2 = 2 * A 2 - P 2 := by
  change A 2 + (2 * ((P-A) ⬝ᵥ ![c.re,c.im,0])) * 0 - (P 2-A 2) = _
  ring

/-- Any two horizontal lines on the original embedded punctured torus
have the same height. Otherwise the product of their half turns would
translate height by a nonzero amount, forbidden by the handle topology. -/
theorem original_horizontal_lines_same_height (s : OriginalSmoothHelicoid)
    (c d : ℂ) (unitC : ‖c‖ = 1) (unitD : ‖d‖ = 1) (A B : Fin 3 → ℝ)
    (lineA : ∀ r : ℝ, A + r • ![c.re,c.im,0] ∈ range s.position)
    (lineB : ∀ r : ℝ, B + r • ![d.re,d.im,0] ∈ range s.position) : A 2 = B 2 := by
  obtain ⟨f, hf, _⟩ := original_horizontal_line_reflection s c unitC A lineA
  obtain ⟨g, hg, _⟩ := original_horizontal_line_reflection s d unitD B lineB
  by_contra different
  let E := s.topologicalType.symm.trans ((g.trans f).trans s.topologicalType)
  let h := fun q : PuncturedPeriodTorus s.modelTorus => s.position (s.topologicalType.symm q) 2
  have continuous : Continuous h :=
    (continuous_apply 2).comp (s.closedEmbedding.continuous.comp s.topologicalType.symm.continuous)
  have step : 2 * (A 2 - B 2) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr different)
  apply punctured_torus_no_height_translating_homeomorphism s.modelTorus E h continuous step
  intro q
  change s.position (s.topologicalType.symm (s.topologicalType (f (g (s.topologicalType.symm q))))) 2 = _
  rw [s.topologicalType.symm_apply_apply, hf, horizontalLineHalfTurn_height,
    hg, horizontalLineHalfTurn_height]
  dsimp only [h]
  ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.original_horizontal_line_reflection
#print axioms TwoAxisHelicoid.original_horizontal_lines_same_height
