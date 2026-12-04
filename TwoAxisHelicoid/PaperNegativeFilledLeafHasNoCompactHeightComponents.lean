import TwoAxisHelicoid.PaperFilledLeafActualAnalyticHeightPairs
import TwoAxisHelicoid.PaperNoCompactCriticalHeightComponent
import TwoAxisHelicoid.PaperOriginalSingleLeafFilledExactFlux
import TwoAxisHelicoid.PaperFilledSingleLeafCompactPlanarity
import TwoAxisHelicoid.PaperRawNormalWithHarmonicAreaCharts
import TwoAxisHelicoid.PaperPhysicalFilledLeafStability

noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix MeasureTheory Metric Set Filter Function Topology Manifold InnerProductSpace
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
/-- A compactly supported negative Jacobi test on a disk of the actual filled leaf excludes every compact component of every physical affine plane section of the filled leaf, including critical levels. -/
theorem BlowdownRegularAtlas.negative_filled_test_excludes_all_compact_height_components
    (small : Tendsto a atTop (𝓝 0))
    {c:ℂ} {R:ℝ} (rp:0<R) :
    letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
    ∀ F:ℂ→RemovableLeafPoint (A.leaf x) S,ContinuousOn F (ball c R) →
      let Y:=RemovableLeafPoint.cartesian ∘ F
      (∀ z∈ball c R,(∀ k,HarmonicAt (fun w=>Y w k) z) ∧
         ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z)) →
      ∀ φ:ℂ→ℝ,ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆ball c R →
        (∫ z,planeGradientSq φ z-jacobiPotentialDensity Y z*(φ z)^2)<0 →
        ∀ m : RawSpatialCoordinates, ∀ p : RemovableLeafPoint (A.leaf x) S,
          ¬ IsCompact (connectedComponentIn {q | m ⬝ᵥ RemovableLeafPoint.cartesian q = m ⬝ᵥ RemovableLeafPoint.cartesian p} p) := by
  let _ := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
  intro F cF Y geom φ sf cf supp neg
  obtain ⟨N,nc,unit,orth,_⟩ := s.raw_normal_with_physical_harmonic_parameters
  have single := A.negative_filled_parameter_forces_single_sheet nc unit orth finer regular hits outside xr
    rp F cF geom φ sf cf supp neg
  obtain ⟨h⟩ := A.single_leaf_filled_exact_conormal finer regular hits outside xr N nc unit orth single small
  let _ := (A.removableLeaf_connected_countable finer regular xr).1
  intro m p
  exact (A.filled_leaf_actual_signed_height_pairs finer regular xr h m).no_compact_component
    (by simpa only [Function.comp_def,physicalHeightCovector_apply] using (physicalHeightCovector m).continuous.comp h.continuous_primitive)
    (A.removableLeaf_noncompact finer regular xr) p
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.negative_filled_test_excludes_all_compact_height_components
