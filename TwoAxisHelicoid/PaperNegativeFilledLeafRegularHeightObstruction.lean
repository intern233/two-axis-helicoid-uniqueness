import TwoAxisHelicoid.PaperFilledLeafAllParameterTangents
import TwoAxisHelicoid.PaperClosedLevelConormalCriticalPoint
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
/-- A compactly supported negative Jacobi test on a disk of the actual filled leaf excludes every closed regular level curve of any linear height on that whole leaf. -/
theorem BlowdownRegularAtlas.negative_filled_test_excludes_regular_closed_height_levels
    (small : Tendsto a atTop (𝓝 0))
    {c:ℂ} {R:ℝ} (rp:0<R) :
    letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
    ∀ F:ℂ→RemovableLeafPoint (A.leaf x) S,ContinuousOn F (ball c R) →
      let Y:=RemovableLeafPoint.cartesian ∘ F
      (∀ z∈ball c R,(∀ k,HarmonicAt (fun w=>Y w k) z) ∧
         ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z)) →
      ∀ φ:ℂ→ℝ,ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆ball c R →
        (∫ z,planeGradientSq φ z-jacobiPotentialDensity Y z*(φ z)^2)<0 →
        ∃ h : FilledLeafExactConormal (A.leaf x) S,
          ∀ (γ : ℝ → RemovableLeafPoint (A.leaf x) S) (u v : ℝ), u < v →
            ContinuousOn γ (Icc u v) →
            (∀ t∈Ioo u v, DifferentiableAt ℝ (RemovableLeafPoint.cartesian ∘ γ) t) →
            γ u = γ v → (∀ t∈Ioo u v, deriv (RemovableLeafPoint.cartesian ∘ γ) t ≠ 0) →
            ∀ m : RawSpatialCoordinates, ∀ level : ℝ,
            (∀ t∈Icc u v, m ⬝ᵥ RemovableLeafPoint.cartesian (γ t) = level) →
            ∃ t∈Ioo u v, surfaceCartesianEquiv (h.normal (γ t)) ⨯₃ m = 0 := by
  let _ := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
  intro F cF Y geom φ sf cf supp neg
  obtain ⟨N,nc,unit,orth,_⟩ := s.raw_normal_with_physical_harmonic_parameters
  have single := A.negative_filled_parameter_forces_single_sheet nc unit orth finer regular hits outside xr
    rp F cF geom φ sf cf supp neg
  obtain ⟨h⟩ := A.single_leaf_filled_exact_conormal finer regular hits outside xr N nc unit orth single small
  refine ⟨h,?_⟩
  intro γ u v uv cγ dγ eq reg m k lev
  apply exact_conormal_implies_closed_level_critical_point RemovableLeafPoint.cartesian h.normal h.primitive
    h.continuous_primitive (h.differential ℝ) γ uv cγ dγ eq reg _ m k lev
  intro t it
  have cg := (cγ t ⟨it.1.le,it.2.le⟩).continuousAt (mem_of_superset (isOpen_Ioo.mem_nhds it) Ioo_subset_Icc_self)
  have nh := A.filled_leaf_parameter_tangents_are_orthogonal finer regular xr h.normal h.orthogonal
    ℝ γ t _ cg (dγ t it).hasFDerivAt 1
  rw [dotProduct_comm,←disk_cartesian_inner]
  exact nh
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.negative_filled_test_excludes_regular_closed_height_levels
