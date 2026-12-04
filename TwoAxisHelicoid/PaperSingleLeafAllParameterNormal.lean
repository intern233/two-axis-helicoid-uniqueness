import TwoAxisHelicoid.PaperImmersedParameterTangentFactor
import TwoAxisHelicoid.PaperSingleSheetLeafIsOpenInSupport
import TwoAxisHelicoid.TubeGreenDisk
import TwoAxisHelicoid.RegularChartNormalStability
noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix Set Filter Function Topology Metric InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

variable {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ y ∉ S, ∃ V ∈ 𝓝 y, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ y ∈ L, ∀ V ∈ 𝓝 y, ∀ᶠ j in atTop, ∃ p : s.carrier, a j • coordinateToEuclidean (s.position p) ∈ V)
    (outside : ∀ y ∉ L, ∃ V ∈ 𝓝 y, ∀ᶠ j in atTop, ∀ p : s.carrier, a j • coordinateToEuclidean (s.position p) ∉ V)
    {x : E3} (xr : x ∈ L \ S)


variable (N : s.carrier → E3) (nc : Continuous N) (unit : ∀ p, ‖N p‖ = 1)
    (orth : ∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q) = 0)

include finer regular hits nc unit orth xr in
theorem BlowdownRegularAtlas.single_leaf_all_parameter_normal_orthogonal
    (single : ∀ y ∈ A.leaf x, ¬ HasDoubleNormalSheets s N a l S L y)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Z : E → RawSpatialCoordinates) (e : E)
    {D : E →L[ℝ] RawSpatialCoordinates} (dz : HasFDerivAt Z D e)
    (localZ : ∀ᶠ w in 𝓝 e, coordinateToEuclidean (Z w) ∈ A.leaf x)
    (n : E3) (choice : let y := coordinateToEuclidean (Z e)
      let Q := A.patches y (A.leaf_subset_regular xr localZ.self_of_nhds)
      n = euclideanUnitChartNormal Q.position 0 ∨ n = -euclideanUnitChartNormal Q.position 0) :
    ∀ v : E, inner ℝ (coordinateToEuclidean (D v)) n = 0 := by
  let y := coordinateToEuclidean (Z e)
  have ya : y ∈ A.leaf x := localZ.self_of_nhds
  have yr := A.leaf_subset_regular xr ya
  let Q := A.patches y yr
  have h0 : (0:ℂ) ∈ ball 0 (1/4096:ℝ) := mem_ball_self (by norm_num)
  have eq0 : Z e = Q.position 0 := surfaceCartesianEquiv.symm.injective Q.center.symm
  obtain ⟨B,factor⟩ := actual_immersed_parameter_tangent_factors (Z := Q.position) (p := 0)
    (Q.analytic 0 h0).contDiffAt (Q.regular 0 h0) dz eq0 (fun T tn => by
      have cov := single_sheet_actual_patch_fills_nearby_support finer A yr (regular y yr.2) hits N nc unit orth
        (single y ya) Q tn
      have pulled := (coordinateToEuclidean.continuous.continuousAt.tendsto.comp dz.continuousAt.tendsto).eventually cov
      filter_upwards [pulled,localZ] with w cover inside
      obtain ⟨k,kt,eq⟩ := cover (A.leaf_subset_regular xr inside).1
      exact ⟨k,kt,surfaceCartesianEquiv.symm.injective eq⟩)
  intro v
  rw [factor]
  have perp := tube_unit_normal_tangent (Q.regular 0 h0) (B v)
  change n = euclideanUnitChartNormal Q.position 0 ∨ n = -euclideanUnitChartNormal Q.position 0 at choice
  rcases choice with pos|neg
  · rw [pos,real_inner_comm]
    exact perp
  · rw [neg,inner_neg_right,real_inner_comm,ContinuousLinearMap.comp_apply,perp,neg_zero]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.single_leaf_all_parameter_normal_orthogonal
