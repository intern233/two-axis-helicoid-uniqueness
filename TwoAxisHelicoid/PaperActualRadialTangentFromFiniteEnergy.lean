import TwoAxisHelicoid.PaperRegularBallPositiveArea
import TwoAxisHelicoid.PaperEscapingRescaledBallMass

set_option maxHeartbeats 900000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Filter Set Function Metric MeasureTheory Topology
open scoped ENNReal Manifold Topology

theorem regular_limit_tangent_contains_radius_of_finite_energy
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (shrinks:Tendsto a atTop (𝓝 0))
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) {x:E3} (hx:x∈L \ S) (nz:x≠0)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (finite:(s.physicalRiemannianArea.withDensity (fun p=>ENNReal.ofReal
      (regularizedPhysicalRadialTilt (coordinateToEuclidean (s.position p)) (N p)))) univ < ⊤) :
    inner ℝ x (euclideanUnitChartNormal (A.patches x hx).position 0) = 0 := by
  by_contra tilt
  obtain ⟨r,b,rp,bp,density⟩:=raw_nonzero_limit_tilt_gives_positive_original_radial_density finer shrinks A hx nz regular hits outside N unit orth tilt
  let _ : MeasurableSpace s.carrier := borel s.carrier
  let _ : BorelSpace s.carrier := ⟨rfl⟩
  let X := coordinateToEuclidean ∘ s.position
  have cx:Continuous X := coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
  exact no_finite_energy_on_rescaled_positive_ball s.physicalRiemannianArea X cx.measurable
    (fun p=>regularizedPhysicalRadialTilt (X p) (N p)) A.positive (shrinks.mono_left finer) nz rp bp density
    (fun _ ep=>regular_original_rescalings_have_positive_ball_area finer A (x:=x)
      (regular x hx.2) (hits x hx.1) N nc unit orth ep) finite

end TwoAxisHelicoid.Paper
