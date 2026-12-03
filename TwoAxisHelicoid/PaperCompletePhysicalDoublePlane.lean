import TwoAxisHelicoid.PaperPhysicalDoubleCompactBallCurvature
import TwoAxisHelicoid.PaperLeafPlanarCurvatureGerm
import TwoAxisHelicoid.PaperSchoenFromParameterStability
import TwoAxisHelicoid.PaperIsolatedStableLeafCurvatureBound
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Matrix Filter Metric Topology InnerProductSpace MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

open DifferentialGeometry.Geometry.Operator
/-- A complete actual double leaf is contained in one affine plane. Its original ordered sheets are the geometric input in the curvature estimate, with the exact analytic comparison invoked only on disks. -/
theorem BlowdownRegularAtlas.complete_physical_double_leaf_in_affine_plane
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
    {x:E3} (reg:x∈L \ S) (p:IntrinsicBlowdownLeaf A x) (double:HasDoubleNormalSheets s N a l S L p.position)
    (comparison:ExactOrderedAreaJacobiComparison) :
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    letI:=A.intrinsicLeaf_isManifold reg
    letI:=A.intrinsicLeaf_hausdorff reg
    letI:=(A.intrinsicLeaf_countability reg).1
    let g:=A.intrinsicLeafInducedMetric reg
    DifferentialGeometry.RiemannianMetricComplete g →
      ∃ (n:Fin 3→ℝ) (d:ℝ),n ⬝ᵥ n=1 ∧ ∀ y∈A.leaf x,n ⬝ᵥ WithLp.ofLp y=d := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=(A.intrinsicLeaf_countability reg).1
  let g:=A.intrinsicLeafInducedMetric reg
  try dsimp only
  intro complete
  have flat:=A.complete_double_leaf_curvature_vanishes hN_cont hN_unit hN_perp hfiner regular hits outside
      reg p double comparison complete
  exact A.flat_curvature_germ_yields_global_affine_plane reg p (.of_forall flat)

end TwoAxisHelicoid.Paper
