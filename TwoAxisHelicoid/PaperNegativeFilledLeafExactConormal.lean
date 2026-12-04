import TwoAxisHelicoid.PaperOriginalSingleLeafFilledExactFlux
import TwoAxisHelicoid.PaperFilledSingleLeafCompactPlanarity
import TwoAxisHelicoid.PaperRawNormalWithHarmonicAreaCharts
import TwoAxisHelicoid.PaperPhysicalFilledLeafStability

noncomputable section
namespace TwoAxisHelicoid.Paper
open MeasureTheory Metric Set Filter Function Topology Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

variable {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ y ∉ S, ∃ V ∈ 𝓝 y, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ y ∈ L, ∀ V ∈ 𝓝 y, ∀ᶠ j in atTop, ∃ p : s.carrier, a j • coordinateToEuclidean (s.position p) ∈ V)
    (outside : ∀ y ∉ L, ∃ V ∈ 𝓝 y, ∀ᶠ j in atTop, ∀ p : s.carrier, a j • coordinateToEuclidean (s.position p) ∉ V)
    {x : E3} (xr : x ∈ L \ S)

include hits outside in
/-- A compactly supported negative Jacobi test on a disk of the actual filled leaf implies a globally exact conormal and planarity of every intrinsic compact subset of that leaf. -/
theorem BlowdownRegularAtlas.negative_filled_test_implies_compact_planarity_and_exact_conormal
    (small : Tendsto a atTop (𝓝 0))
    {c:ℂ} {R:ℝ} (rp:0<R) :
    letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
    ∀ F:ℂ→RemovableLeafPoint (A.leaf x) S,ContinuousOn F (ball c R) →
      let Y:=RemovableLeafPoint.cartesian ∘ F
      (∀ z∈ball c R,(∀ k,HarmonicAt (fun w=>Y w k) z) ∧
         ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z)) →
      ∀ φ:ℂ→ℝ,ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆ball c R →
        (∫ z,planeGradientSq φ z-jacobiPotentialDensity Y z*(φ z)^2)<0 →
        Nonempty (FilledLeafExactConormal (A.leaf x) S) ∧
          ∀ K : Set (RemovableLeafPoint (A.leaf x) S), IsCompact K →
          ∃ f : K → ℝ × ℝ, IsEmbedding f := by
  let _ := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
  intro F cF Y geom φ sf cf supp neg
  obtain ⟨N,nc,unit,orth,_⟩ := s.raw_normal_with_physical_harmonic_parameters
  have single := A.negative_filled_parameter_forces_single_sheet nc unit orth finer regular hits outside xr
    rp F cF geom φ sf cf supp neg
  refine ⟨A.single_leaf_filled_exact_conormal finer regular hits outside xr N nc unit orth single small, ?_⟩
  exact A.filled_single_leaf_compact_planar finer regular hits outside N nc unit orth xr single small
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.negative_filled_test_implies_compact_planarity_and_exact_conormal
