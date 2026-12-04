import TwoAxisHelicoid.PaperDoubleLeafWeakWordCharts
import TwoAxisHelicoid.PaperMaterialAtlasJacobiStability
noncomputable section
namespace TwoAxisHelicoid.Paper
open InnerProductSpace
open Set Function Filter Metric Topology Manifold Complex MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- A physical double sheet gives Jacobi stability on every compact
test of a path-connected conformal leaf parameter, including domains with
arbitrary holes and arbitrary original-sheet monodromy. -/
theorem BlowdownRegularAtlas.physical_double_leaf_stable_on_any_parameter_domain
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x:E3} (reg:x∈L \ S) (p:IntrinsicBlowdownLeaf A x) (double:HasDoubleNormalSheets s N a l S L p.position) :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := A.intrinsicLeaf_isManifold reg
    ∀ F:ℂ→IntrinsicBlowdownLeaf A x,∀ Ω:Set ℂ,IsOpen Ω →
      (∀ z∈Ω,ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z) →
      let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
      (∀ z∈Ω,(∀ j, HarmonicAt (fun w=>Y w j) z) ∧ ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z)) →
      IsPathConnected Ω → ∀ φ:ℂ→ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆Ω →
        0≤∫ z,planeGradientSq φ z-jacobiPotentialDensity Y z*(φ z)^2 := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  dsimp only
  intro F Ω op sf geom pc φ smooth compact sub
  obtain ⟨o,ho⟩:=pc.nonempty
  obtain ⟨J,G,χ,O,_,ko,_,weights,unity,realize⟩:=A.double_leaf_actual_weak_word_charts
    hN_cont hN_unit hN_perp hfiner regular hits outside reg p double F Ω op sf geom
    (tsupport φ) compact sub pc o ho
  classical
  apply material_atlas_jacobi_stability G ho op _ geom χ weights φ smooth compact sub
    (fun z hz=>unity z (ko hz))
  intro δ dp N
  obtain ⟨j,D,⟨C⟩⟩:=(realize δ dp N).exists
  exact ⟨D,_,⟨C⟩⟩

/-- A negative compact test on any such open parameter excludes double
sheets throughout the actual leaf. -/
theorem BlowdownRegularAtlas.negative_parameter_test_forces_single_sheet_leaf
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x:E3} (reg:x∈L \ S) :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := A.intrinsicLeaf_isManifold reg
    ∀ F:ℂ→IntrinsicBlowdownLeaf A x,∀ Ω:Set ℂ,IsOpen Ω →
      (∀ z∈Ω,ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z) →
      let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
      (∀ z∈Ω,(∀ j, HarmonicAt (fun w=>Y w j) z) ∧ ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z)) →
      IsPathConnected Ω →
      (∃ φ:ℂ→ℝ,ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ⊆Ω ∧
        (∫ z,planeGradientSq φ z-jacobiPotentialDensity Y z*(φ z)^2)<0) →
      ∀ y∈A.leaf x,¬HasDoubleNormalSheets s N a l S L y := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  dsimp only
  intro F Ω op sf geom pc negative y hy double
  obtain ⟨φ,smooth,compact,sub,neg⟩:=negative
  exact neg.not_ge (A.physical_double_leaf_stable_on_any_parameter_domain hN_cont hN_unit hN_perp
    hfiner regular hits outside reg ⟨y,hy⟩ double F Ω op sf geom pc φ smooth compact sub)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.physical_double_leaf_stable_on_any_parameter_domain
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.negative_parameter_test_forces_single_sheet_leaf
