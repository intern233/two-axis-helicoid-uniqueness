import TwoAxisHelicoid.PaperPhysicalDoubleCompactBallCurvature
import TwoAxisHelicoid.PaperIntrinsicBallAvoidingSingularSet
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The curvature of a material double leaf is bounded at the scale of the distance to any set containing every singular accumulation point of this one leaf. No global completeness or stability of that intrinsic leaf is required. -/
theorem BlowdownRegularAtlas.double_leaf_curvature_times_distance_to_accumulation_enclosure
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
    (comparison:ExactOrderedAreaJacobiComparison) (B:Set E3) (contains:closure (A.leaf x) ∩ S⊆B) :
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    ∀ q:IntrinsicBlowdownLeaf A x,infDist q.position B*surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian A (x:=x)) q≤
      12*universalStableCurvatureConstant := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=(A.intrinsicLeaf_countability reg).1
  let _:=A.intrinsicLeaf_pathConnected reg
  intro q
  let k:=surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian A (x:=x)) q
  let C:=universalStableCurvatureConstant
  let d:=infDist q.position B
  have cn:0≤C:=le_trans zero_le_one universalStableCurvatureConstant_ge_one
  by_contra! h
  change 12*C<d*k at h
  have kn:0≤k:=surfaceCurvatureScale_nonnegative _ q
  have kp:0<k:=lt_of_le_of_ne kn (by intro eq;rw [←eq,mul_zero] at h;linarith)
  obtain ⟨r,lo,hi⟩:=exists_between ((div_lt_iff₀ kp).mpr h)
  have rp:0<r:=lt_of_le_of_lt (div_nonneg (by positivity : 0≤12*C) kn) lo
  have bad:12*C<r*k:=(div_lt_iff₀ kp).mp lo
  have away:Disjoint (closedBall q.position r) (closure (A.leaf x) ∩ S):=Set.disjoint_left.mpr fun z hz hs=>by
    have up:dist z q.position≤r:=hz
    rw [dist_comm] at up
    exact (not_lt_of_ge ((infDist_le_dist_of_mem (contains hs)).trans up)) hi
  have comp:=A.regular_leaf_compact_ball_away_from_accumulated_singularities reg hfiner regular hits outside q rp.le away
  have three:3*(r/3)=r:=by ring
  have bound:=A.double_leaf_curvature_on_compact_intrinsic_ball hN_cont hN_unit hN_perp hfiner regular hits outside reg p double comparison q (r/3) (by positivity) (by rwa [three])
  change (r/3)*k≤4*C at bound
  linarith

/-- The curvature of a material double leaf is bounded at the scale of the distance to the whole singular set. No global completeness or stability of that intrinsic leaf is required. -/
theorem BlowdownRegularAtlas.double_leaf_curvature_times_distance_to_singular_set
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
    ∀ q:IntrinsicBlowdownLeaf A x,infDist q.position S*surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian A (x:=x)) q≤
      12*universalStableCurvatureConstant := by
  exact A.double_leaf_curvature_times_distance_to_accumulation_enclosure hN_cont hN_unit hN_perp hfiner regular hits outside
    reg p double comparison S inter_subset_right

/-- The curvature of a material double leaf is bounded at the scale of the distance to the unique possible boundary point of this leaf. No global completeness or stability of that intrinsic leaf is required. -/
theorem BlowdownRegularAtlas.double_leaf_curvature_times_distance_to_isolated_accumulation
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
    (comparison:ExactOrderedAreaJacobiComparison) (o:E3) (only:closure (A.leaf x) ∩ S⊆{o}) :
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    ∀ q:IntrinsicBlowdownLeaf A x,dist q.position o*surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian A (x:=x)) q≤
      12*universalStableCurvatureConstant := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  intro q
  simpa only [Metric.infDist_singleton] using
    A.double_leaf_curvature_times_distance_to_accumulation_enclosure hN_cont hN_unit hN_perp hfiner regular hits outside
      reg p double comparison {o} only q


end TwoAxisHelicoid.Paper
