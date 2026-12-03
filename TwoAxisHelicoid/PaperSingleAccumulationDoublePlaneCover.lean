import TwoAxisHelicoid.PaperHalfspaceLocalPullback
import TwoAxisHelicoid.PaperRadialStabilityOnPlaneCover
import TwoAxisHelicoid.PaperLeafRadialCompleteAboutAnyPoint
import TwoAxisHelicoid.PaperTranslatedHarmonicJacobi
import TwoAxisHelicoid.PaperActualLeafCoverParameter
import TwoAxisHelicoid.PaperRadialCoverNegativeJacobiTest
import TwoAxisHelicoid.PaperNegativeHarmonicDiskForcesSingleSheet
import TwoAxisHelicoid.PaperCanonicalCompactTestRadii
import TwoAxisHelicoid.PaperCompleteHalfstableLeafPlanar
import TwoAxisHelicoid.PaperHalfspacePlaneCover

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Matrix Filter Metric Topology InnerProductSpace MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A physically double leaf with a single singular accumulation point is planar whenever its differentiable surface has a plane covering. Neither a spatial halfspace nor a completeness assumption for the original induced metric is required. -/
theorem BlowdownRegularAtlas.single_accumulation_double_leaf_planar_of_plane_cover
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
    (o:E3) (absent:o∉A.leaf x) (only:closure (A.leaf x) ∩ S⊆{o}) :
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    letI:=A.intrinsicLeaf_isManifold reg
    ∀ F:ℂ→IntrinsicBlowdownLeaf A x, IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F → IsCoveringMap F →
      ∃ (n:Fin 3→ℝ) (b:ℝ),n ⬝ᵥ n=1 ∧ ∀ y∈A.leaf x,n ⬝ᵥ WithLp.ofLp y=b := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=(A.intrinsicLeaf_countability reg).1
  let _:=A.intrinsicLeaf_pathConnected reg
  intro F loc cover
  obtain ⟨rad,form,comp⟩:=A.single_point_accumulation_radial_complete hfiner reg o absent only regular hits outside
  apply A.radial_complete_plane_cover_with_stable_harmonic_tests_flat reg o absent rad form comp F loc cover
  intro e _ tar real spec
  try dsimp only
  intro φ sφ cφ sub
  by_contra! neg
  let G:=F ∘ e.symm
  have sG (z:ℂ) (hz:z∈e.target):ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ G z:=
    (loc.contMDiff (e.symm z)).comp z (contMDiffAt_symm_of_mem_maximalAtlas real hz)
  obtain ⟨r,R,rp,big,inner,outer⟩:=canonical_compact_test_has_nested_radii tar cφ sub
  exact A.negative_harmonic_disk_forces_single_sheet_leaf hN_cont hN_unit hN_perp hfiner regular hits outside reg
    G e.target e.open_target sG spec r rp R big outer ⟨φ,sφ,cφ,inner,neg⟩ p.position p.mem_leaf double

/-- The auxiliary metric is used solely to construct a smooth plane covering by its geodesic exponential. All Jacobian, stability and radial completeness computations in the conclusion refer to the original immersed leaf metric. -/
theorem BlowdownRegularAtlas.single_accumulation_double_leaf_planar_of_auxiliary_metric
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
    (o:E3) (absent:o∉A.leaf x) (only:closure (A.leaf x) ∩ S⊆{o}) :
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    letI:=A.intrinsicLeaf_isManifold reg
    letI:=A.intrinsicLeaf_hausdorff reg
    letI:=(A.intrinsicLeaf_countability reg).1
    ∀ k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (IntrinsicBlowdownLeaf A x),
      DifferentialGeometry.RiemannianMetricComplete k → (∀ z,surfaceGaussianCurvature k z≤0) →
      ∃ (n:Fin 3→ℝ) (b:ℝ),n ⬝ᵥ n=1 ∧ ∀ y∈A.leaf x,n ⬝ᵥ WithLp.ofLp y=b := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=(A.intrinsicLeaf_countability reg).1
  let _:=A.intrinsicLeaf_pathConnected reg
  intro k complete curv
  obtain ⟨cover,loc⟩:=complete_nonpositive_leaf_plane_cover k complete p
    (fun z=>intrinsic_leaf_sectional_nonpos_of_gaussian k z (curv z))
  exact A.single_accumulation_double_leaf_planar_of_plane_cover hN_cont hN_unit hN_perp hfiner regular hits outside reg
    p double o absent only _ loc cover

end TwoAxisHelicoid.Paper
