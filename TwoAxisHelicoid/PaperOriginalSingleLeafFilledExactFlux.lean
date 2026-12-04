import TwoAxisHelicoid.PaperFilledLeafTrueSpatialNormal
import TwoAxisHelicoid.PaperGlobalClosedConormalIntegral
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric Matrix
open scoped ContDiff Topology

/-- True unit spatial normal and its globally integrated conormal on the
actual intrinsically filled leaf. -/
structure FilledLeafExactConormal (D S : Set E3) [TopologicalSpace (RemovableLeafPoint D S)] where
  normal : RemovableLeafPoint D S → E3
  primitive : RemovableLeafPoint D S → RawSpatialCoordinates
  continuous_normal : Continuous normal
  continuous_primitive : Continuous primitive
  unit : ∀ p, ‖normal p‖ = 1
  orthogonal : ∀ (P : RemovableLeafChart D S) z, z ∈ P.domain → ∀ v : ℂ,
    inner ℝ (coordinateToEuclidean (fderiv ℝ P.X z v)) (normal (P.point z)) = 0
  differential : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (γ : E → RemovableLeafPoint D S)
    t (T : E →L[ℝ] RawSpatialCoordinates), ContinuousAt γ t →
      HasFDerivAt (RemovableLeafPoint.cartesian ∘ γ) T t →
      HasFDerivAt (primitive ∘ γ) ((-(rawCrossContinuous (surfaceCartesianEquiv (normal (γ t))))).comp T) t

theorem FilledLeafExactConormal.closed_curve_flux_zero {D S : Set E3} [TopologicalSpace (RemovableLeafPoint D S)]
    (h : FilledLeafExactConormal D S) (γ : ℝ → RemovableLeafPoint D S) {u v : ℝ}
    (ord : u ≤ v) (cg : ContinuousOn γ (Icc u v)) (smooth : ContDiff ℝ 1 (RemovableLeafPoint.cartesian ∘ γ))
    (closed : γ u = γ v) :
    (∫ t in u..v, surfaceCartesianEquiv (h.normal (γ t)) ⨯₃ deriv (RemovableLeafPoint.cartesian ∘ γ) t) = 0 :=
  exact_physical_closed_conormal_integral RemovableLeafPoint.cartesian h.normal h.primitive
    h.continuous_normal h.continuous_primitive (h.differential ℝ) γ ord cg smooth closed

/-- Arbitrary actual single-sheet blowdowns inherit a globally exact physical
conormal across every removable singularity and the blowdown origin. -/
theorem BlowdownRegularAtlas.single_leaf_filled_exact_conormal
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ y ∉ S, ∃ V ∈ 𝓝 y, ∃ B : ℝ, ∀ᶠ j in atTop, ∀ q : s.carrier,
      a j • coordinateToEuclidean (s.position q) ∈ V → surfaceCurvatureScale (fun w => a j • s.position w) q ≤ B)
    (hits : ∀ y ∈ L, ∀ V ∈ 𝓝 y, ∀ᶠ j in atTop, ∃ p : s.carrier, a j • coordinateToEuclidean (s.position p) ∈ V)
    (outside : ∀ y ∉ L, ∃ V ∈ 𝓝 y, ∀ᶠ j in atTop, ∀ p : s.carrier, a j • coordinateToEuclidean (s.position p) ∉ V)
    {x : E3} (xr : x ∈ L \ S) (N : s.carrier → E3) (nc : Continuous N) (unit : ∀ p, ‖N p‖ = 1)
    (orth : ∀ q v, inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q) = 0)
    (single : ∀ y ∈ A.leaf x, ¬ HasDoubleNormalSheets s N a l S L y) (shrinks : Tendsto a atTop (𝓝 0)) :
    letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
    Nonempty (FilledLeafExactConormal (A.leaf x) S) := by
  obtain ⟨R⟩ := A.regular_single_leaf_has_exact_conormal finer regular hits outside xr N nc unit orth single shrinks
  let _ := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
  obtain ⟨G,cG,lim,un,law⟩ := A.filled_leaf_primitive_of_regular_exact_conormal finer regular xr R
  exact ⟨⟨fun q => (G q).1,fun q => (G q).2,continuous_fst.comp cG,continuous_snd.comp cG,un,
    A.filled_exact_normal_perpendicular_in_all_charts finer regular xr R G lim,
    A.filled_conormal_differentiates_on_real_parameters finer regular xr G law⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FilledLeafExactConormal.closed_curve_flux_zero
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.single_leaf_filled_exact_conormal
