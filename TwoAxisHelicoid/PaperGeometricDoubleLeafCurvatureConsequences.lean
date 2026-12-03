import TwoAxisHelicoid.PaperExactOrderedAreaComparison
import TwoAxisHelicoid.PaperDoubleLeafSingularDistanceCurvature
import TwoAxisHelicoid.PaperDoubleLeafFiniteIntrinsicEnd
import TwoAxisHelicoid.PaperCompletePhysicalDoublePlane

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Matrix Filter Metric Topology InnerProductSpace MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The curvature of a material double leaf is bounded at the scale of the distance to the whole singular set. No global completeness or stability of that intrinsic leaf is required. -/
theorem BlowdownRegularAtlas.physical_double_curvature_times_singular_distance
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
    :
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    ∀ q:IntrinsicBlowdownLeaf A x,infDist q.position S*surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian A (x:=x)) q≤
      12*universalStableCurvatureConstant := by
  exact A.double_leaf_curvature_times_distance_to_singular_set hN_cont hN_unit hN_perp hfiner regular hits outside
    reg p double exact_ordered_physical_area_jacobi_comparison

/-- If the curvature at a leaf with a genuine double sheet exceeds the Schoen scale, a singular blowdown point is reached by an intrinsic Cauchy sequence within that radius. The sequence has no intrinsic limit on the leaf. -/
theorem BlowdownRegularAtlas.physical_double_has_finite_intrinsic_singular_end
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
    :
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    letI:=A.intrinsicLeaf_isManifold reg
    letI:=A.intrinsicLeaf_hausdorff reg
    letI:=A.intrinsicLeaf_pathConnected reg
    let g:=A.intrinsicLeafInducedMetric reg
    letI:=intrinsicSurfaceMetric g
    ∀ (q:IntrinsicBlowdownLeaf A x) (R:ℝ),0<R →
      12*universalStableCurvatureConstant<R*surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian A (x:=x)) q →
      ∃ z∈S,∃ u:ℕ→IntrinsicBlowdownLeaf A x,(∀ n,dist (u n) q≤R) ∧
        CauchySeq u ∧ Tendsto (fun n=>(u n).position) atTop (𝓝 z) ∧ ¬∃ y,Tendsto u atTop (𝓝 y) := by
  exact A.double_leaf_reaches_singularity_at_finite_intrinsic_distance hN_cont hN_unit hN_perp hfiner regular hits outside
    reg p double exact_ordered_physical_area_jacobi_comparison

/-- A complete actual double leaf is contained in one affine plane. Its original ordered sheets are the geometric input in the curvature estimate,. -/
theorem BlowdownRegularAtlas.physical_double_complete_leaf_is_affine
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
    :
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    letI:=A.intrinsicLeaf_isManifold reg
    letI:=A.intrinsicLeaf_hausdorff reg
    letI:=(A.intrinsicLeaf_countability reg).1
    let g:=A.intrinsicLeafInducedMetric reg
    DifferentialGeometry.RiemannianMetricComplete g →
      ∃ (n:Fin 3→ℝ) (d:ℝ),n ⬝ᵥ n=1 ∧ ∀ y∈A.leaf x,n ⬝ᵥ WithLp.ofLp y=d := by
  exact A.complete_physical_double_leaf_in_affine_plane hN_cont hN_unit hN_perp hfiner regular hits outside
    reg p double exact_ordered_physical_area_jacobi_comparison

end TwoAxisHelicoid.Paper
