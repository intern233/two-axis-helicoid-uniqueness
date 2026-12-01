import TwoAxisHelicoid.PaperBlowdownSingularSet
import TwoAxisHelicoid.SingularCurvaturePointPairs

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology
open scoped Topology

/-- Controlled CM curvature pairs at every singular point of actual
raw paper blowdowns. The construction applies even when the original
surface has globally bounded curvature. -/
theorem paper_singular_blowdown_curvature_pairs (s : PaperSurface)
    (a : ℕ → ℝ) (positive : ∀ n, 0<a n) {x : E3}
    (singular : ∀ V∈𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p)∈V ∧
        K<surfaceCurvatureScale (fun q => a n • s.position q) p)
    {C ρ : ℝ} (Cp : 0<C) (ρp : 0<ρ) :
    ∀ᶠ n in atTop, ∃ (p : s.carrier) (r : ℝ),
      0<r ∧ r≤ρ/4 ∧ dist (a n • coordinateToEuclidean (s.position p)) x<ρ ∧
      2*surfaceCurvatureScale (fun q => a n • s.position q) p^2=C^2/r^2 ∧
      ∀ q : s.carrier,
        dist (a n • coordinateToEuclidean (s.position q))
          (a n • coordinateToEuclidean (s.position p))≤r →
        surfaceCurvatureScale (fun w => a n • s.position w) q≤
          2*surfaceCurvatureScale (fun w => a n • s.position w) p := by
  have regular (n : ℕ) (q : s.carrier) :
      RegularImmersionChart (fun p => a n • s.position p) (chartAt ℂ q) := by
    simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts q) (positive n) 0
  have minimal (n : ℕ) (q : s.carrier) :
      coordinateMeanCurvature ((fun p => a n • s.position p) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0 := by
    simpa only [sub_zero,Function.comp_def] using coordinate_minimal_dilation_translation (positive n).ne' 0 (s.minimal q)
  exact singular_eventually_controlled_curvature_pairs
    (fun n p => a n • coordinateToEuclidean (s.position p))
    (fun n p => surfaceCurvatureScale (fun q => a n • s.position q) p)
    (fun n => (Homeomorph.smulOfNeZero (a n) (positive n).ne').isClosedEmbedding.comp
      (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding))
    (fun n => surfaceCurvatureScale_continuous (regular n) (minimal n)) singular Cp ρp

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_singular_blowdown_curvature_pairs
