import TwoAxisHelicoid.PaperPhysicalDoubleCompactBallCurvature
import TwoAxisHelicoid.PaperIntrinsicBallAvoidingSingularSet
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- If the curvature at a genuinely double point exceeds the Schoen scale, a singular blowdown point is reached by an intrinsic Cauchy sequence within that radius. The sequence has no intrinsic limit on the leaf. -/
theorem BlowdownRegularAtlas.double_leaf_reaches_singularity_at_finite_intrinsic_distance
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
    letI:=A.intrinsicLeaf_pathConnected reg
    let g:=A.intrinsicLeafInducedMetric reg
    letI:=intrinsicSurfaceMetric g
    ∀ (q:IntrinsicBlowdownLeaf A x) (R:ℝ),0<R →
      12*universalStableCurvatureConstant<R*surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian A (x:=x)) q →
      ∃ z∈S,∃ u:ℕ→IntrinsicBlowdownLeaf A x,(∀ n,dist (u n) q≤R) ∧
        CauchySeq u ∧ Tendsto (fun n=>(u n).position) atTop (𝓝 z) ∧ ¬∃ y,Tendsto u atTop (𝓝 y) := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=(A.intrinsicLeaf_countability reg).1
  let _:=A.intrinsicLeaf_pathConnected reg
  let g:=A.intrinsicLeafInducedMetric reg
  let _:=intrinsicSurfaceMetric g
  try dsimp only
  intro q R rp large
  by_contra missing
  have comp:IsCompact (closedBall q R):=by
    let _:LocallyCompactSpace (IntrinsicBlowdownLeaf A x):=ChartedSpace.locallyCompactSpace ℂ _
    apply local_compact_length_ball_of_complete_radii q rp.le (fun _ hr _ hd=>intrinsic_closed_ball_small_thickening g q hr hd)
    intro r _hr hrR
    apply completeSpace_coe_iff_isComplete.mp
    apply Metric.complete_of_cauchySeq_tendsto
    intro v cv
    let u:=fun n:ℕ=>(v n).val
    have cu:CauchySeq u:=uniformContinuous_subtype_val.comp_cauchySeq cv
    have radius (n:ℕ):dist (u n) q≤r:=(v n).property
    obtain ⟨z,_,tz,alt⟩:=A.intrinsicLeaf_cauchy_ends_only_at_singularities reg hfiner regular hits outside u cu
    have converges:∃ y,Tendsto u atTop (𝓝 y):=by
      rcases alt with hs|hc
      · by_contra no
        exact missing ⟨z,hs,u,fun n=>(radius n).trans hrR,cu,tz,no⟩
      · exact hc
    obtain ⟨y,hy⟩:=converges
    have inside:y∈closedBall q r:=isClosed_closedBall.mem_of_tendsto hy (Eventually.of_forall fun n=>(v n).property)
    exact ⟨⟨y,inside⟩,tendsto_subtype_rng.mpr hy⟩
  rw [intrinsicSurfaceMetric_closedBall g q rp.le] at comp
  have three:3*(R/3)=R:=by ring
  have est:=A.double_leaf_curvature_on_compact_intrinsic_ball hN_cont hN_unit hN_perp hfiner regular hits outside
    reg p double comparison q (R/3) (by positivity) (by rwa [three])
  linarith

end TwoAxisHelicoid.Paper
