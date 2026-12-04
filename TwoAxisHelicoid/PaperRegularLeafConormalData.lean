import TwoAxisHelicoid.PaperPhysicalSingleLeafAllParameterConormal
import TwoAxisHelicoid.PaperSingleLeafAllParameterNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped ContDiff Topology

/-- A jointly single-valued physical conormal and its primitive on a spatial
subset, with the derivative law for arbitrary real test parameters. -/
structure PhysicalLeafConormalData (U : Set E3) where
  normal : E3 → E3
  primitive : E3 → RawSpatialCoordinates
  continuous_normal : ContinuousOn normal U
  continuous_primitive : ContinuousOn primitive U
  unit : ∀ y ∈ U, ‖normal y‖ = 1
  orthogonal : ∀ (Z : ℂ → RawSpatialCoordinates) z (D : ℂ →L[ℝ] RawSpatialCoordinates), HasFDerivAt Z D z →
    (∀ᶠ w in 𝓝 z, coordinateToEuclidean (Z w) ∈ U) → ∀ v : ℂ,
      inner ℝ (coordinateToEuclidean (D v)) (normal (coordinateToEuclidean (Z z))) = 0
  differential : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (Z : E → RawSpatialCoordinates) z
    (D : E →L[ℝ] RawSpatialCoordinates), HasFDerivAt Z D z → (∀ᶠ w in 𝓝 z, coordinateToEuclidean (Z w) ∈ U) →
    HasFDerivAt (fun w => primitive (coordinateToEuclidean (Z w)))
      ((-(rawCrossContinuous (surfaceCartesianEquiv (normal (coordinateToEuclidean (Z z)))))).comp D) z

theorem BlowdownRegularAtlas.regular_single_leaf_has_exact_conormal
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ y ∉ S, ∃ V ∈ 𝓝 y, ∃ B : ℝ, ∀ᶠ j in atTop, ∀ q : s.carrier,
      a j • coordinateToEuclidean (s.position q) ∈ V → surfaceCurvatureScale (fun w => a j • s.position w) q ≤ B)
    (hits : ∀ y ∈ L, ∀ V ∈ 𝓝 y, ∀ᶠ j in atTop, ∃ p : s.carrier, a j • coordinateToEuclidean (s.position p) ∈ V)
    (outside : ∀ y ∉ L, ∃ V ∈ 𝓝 y, ∀ᶠ j in atTop, ∀ p : s.carrier, a j • coordinateToEuclidean (s.position p) ∉ V)
    {x : E3} (xr : x ∈ L \ S) (N : s.carrier → E3) (nc : Continuous N) (unit : ∀ p, ‖N p‖ = 1)
    (orth : ∀ q v, inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q) = 0)
    (single : ∀ y ∈ A.leaf x, ¬ HasDoubleNormalSheets s N a l S L y) (shrinks : Tendsto a atTop (𝓝 0)) :
    Nonempty (PhysicalLeafConormalData (A.leaf x \ {0})) := by
  obtain ⟨V,F,cv,cf,un,sign,law⟩ := A.single_leaf_exact_all_parameters finer regular hits outside xr N nc unit orth single shrinks
  refine ⟨⟨V,F,cv,cf,un,?_,law⟩⟩
  intro Z z D d inside
  exact A.single_leaf_all_parameter_normal_orthogonal finer regular hits xr N nc unit orth single Z z d
    (inside.mono fun _ h => h.1) _ (sign _ inside.self_of_nhds)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.regular_single_leaf_has_exact_conormal

