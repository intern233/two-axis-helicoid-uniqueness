import TwoAxisHelicoid.PaperRawBlowdownSingularDimension
import TwoAxisHelicoid.PaperProjectedSetPlaneSlices
import TwoAxisHelicoid.PaperProjectedSetRegularPolygon
import TwoAxisHelicoid.PaperSinglePlanarLeafFillsPlane

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Filter Set Metric Topology MeasureTheory InnerProductSpace
open scoped ContDiff Manifold RealInnerProductSpace ENNReal

/-- For a raw blowdown in every fixed normal direction, almost every
parallel plane has at most countably many singular points. Every flat
leaf tangent to one of these planes fills its entire regular part. Also,
any two regular points in an open convex region can be joined by a
two-segment path there, avoiding all singularities. -/
theorem raw_blowdown_regular_slices (s : PaperSurface)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V) :
    (∀ (V : Set E3), IsOpen V → Convex ℝ V → ∀ x ∈ V \ S, ∀ y ∈ V \ S,
      ∃ z ∈ V \ S, segment ℝ x z ⊆ V \ S ∧ segment ℝ y z ⊆ V \ S) ∧
    ∀ n : E3, ‖n‖ = 1 → ∀ᵐ t : ℝ,
      (S ∩ {y : E3 | ⟪y,n⟫ = t}).Countable ∧
      ∀ x ∈ L \ S, ⟪x,n⟫ = t →
        (∀ y ∈ A.leaf x, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v,n⟫ = 0) →
          A.leaf x = {y : E3 | ⟪y,n⟫ = t} \ S := by
  obtain ⟨_,U,F,K,cover,anti⟩ := raw_blowdown_singular_projection_cover s a shrinks finer A
    blowup regular hits outside
  constructor
  · intro V op cv x hx y hy
    apply regular_polygon_of_projection_cover 0 U F K cover anti _ op cv hx hy
    rw [finrank_euclideanSpace_fin]
    decide
  · intro n unit
    have slice := ae_countable_slices_of_projection_cover 0 U F K cover anti (innerSL ℝ n)
    filter_upwards [slice] with t good
    have same : (innerSL ℝ n) ⁻¹' {t} = {y : E3 | ⟪y,n⟫ = t} := by
      ext y
      change ⟪n,y⟫ = t ↔ ⟪y,n⟫ = t
      rw [real_inner_comm n y]
    rw [same] at good
    refine ⟨good,?_⟩
    rintro x hx rfl orth
    exact raw_one_flat_leaf_fills_its_plane finer A regular hits outside hx unit orth good

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_blowdown_regular_slices
