import TwoAxisHelicoid.PaperEveryOriginalRawBlowdownLeafLyingInARegularOpenSlabHasItsCompleteNormalizedTwoFaceHeightMetric
import TwoAxisHelicoid.PaperTheCompleteNormalizedTwoFaceHeightMetricOfAnActualLeafOfAnArbitraryOriginalSurfaceBlowdownHasNonpositiveIntrinsicGaussianCurvature
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.NormalCoordinates DifferentialGeometry.Geometry.Riemannian.Exponential
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
/-- The complete actual two-face metric gives a global geodesic plane cover on every true regular open slab leaf. -/
theorem BlowdownRegularAtlas.every_true_leaf_in_any_regular_open_height_slab_has_a_smooth_local_diffeomorphic_geodesic_plane_cover
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop){S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L){x:E3}(reg:x∈L\S)
    (bounded:∀z∉S,∃V∈𝓝 z,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀z∈L,∀V∈𝓝 z,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀z∉L,∃V∈𝓝 z,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (n:E3)(un:‖n‖=1)(lo hi:ℝ)(inside:∀y∈A.leaf x,inner ℝ n y∈Ioo lo hi)
    (gap:∀y:E3,inner ℝ n y∈Ioo lo hi → y∉S):
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    letI:=A.intrinsicLeaf_isManifold reg
    letI:=A.intrinsicLeaf_hausdorff reg
    letI:=(A.intrinsicLeaf_countability reg).1
    ∃F:ℂ→IntrinsicBlowdownLeaf A x,Surjective F ∧ IsCoveringMap F ∧ IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F:=by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=(A.intrinsicLeaf_countability reg).1
  let _:=A.intrinsicLeaf_pathConnected reg
  obtain ⟨k,ck,form⟩:=A.every_leaf_in_a_regular_open_height_gap_has_its_own_complete_normalized_two_face_height_metric finer reg bounded hits outside n un lo hi inside gap
  have K:=A.the_intrinsic_gaussian_curvature_of_the_normalized_two_face_height_metric_on_every_actual_open_slab_leaf_is_nonpositive reg (innerSL ℝ n) lo hi (fun q=>inside _ q.mem_leaf) k form
  let p:IntrinsicBlowdownLeaf A x:=⟨x,A.mem_leaf_self x⟩
  let F:=framedExpMap k p
  obtain ⟨cover,loc⟩:=complete_nonpositive_leaf_plane_cover k ck p (fun z=>intrinsic_leaf_sectional_nonpos_of_gaussian k z (K z))
  refine ⟨F,?_,cover,loc⟩
  intro q
  obtain ⟨γ⟩:=PathConnectedSpace.joined (F 0) q
  obtain ⟨η,lifts,_⟩:=cover.exists_path_lifts γ.toContinuousMap 0 γ.source
  exact ⟨η 1,(congrFun lifts 1).trans γ.target⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.every_true_leaf_in_any_regular_open_height_slab_has_a_smooth_local_diffeomorphic_geodesic_plane_cover
