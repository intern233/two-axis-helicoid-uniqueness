import TwoAxisHelicoid.PaperHalfspaceBoundaryMetric

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Manifold Bundle Metric
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates DifferentialGeometry.Geometry.Riemannian.Exponential
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A boundary plane may hold infinitely many singular accumulation points.
The complete, nonpositively curved height metric gives a real plane cover. -/
theorem BlowdownRegularAtlas.halfspace_boundary_smooth_plane_cover
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L\S)
    (T:E3→L[ℝ]ℝ) (o:E3) (unit:‖T‖≤1)
    (positive:∀ q:IntrinsicBlowdownLeaf A x,0<T (q.position-o))
    (boundary:∀ z∈closure (A.leaf x),z∈S→T (z-o)=0)
    (bounded:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V):
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    letI:=A.intrinsicLeaf_isManifold reg
    letI:=A.intrinsicLeaf_hausdorff reg
    letI:=(A.intrinsicLeaf_countability reg).1
    ∃ F:ℂ→IntrinsicBlowdownLeaf A x,Surjective F ∧ IsCoveringMap F ∧ IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=(A.intrinsicLeaf_countability reg).1
  let _:=A.intrinsicLeaf_pathConnected reg
  obtain ⟨k,ck,coef⟩:=A.halfspace_boundary_complete_height_metric finer reg T o unit positive boundary bounded hits outside
  have K:=A.intrinsicLeaf_affine_height_gaussian reg T o positive k coef
  let p:IntrinsicBlowdownLeaf A x:=⟨x,A.mem_leaf_self x⟩
  let F:=framedExpMap k p
  obtain ⟨cover,loc⟩:=complete_nonpositive_leaf_plane_cover k ck p
    (fun z=>intrinsic_leaf_sectional_nonpos_of_gaussian k z (K z))
  refine ⟨F,?_,cover,loc⟩
  intro q
  obtain ⟨γ⟩:=PathConnectedSpace.joined (F 0) q
  obtain ⟨η,eq,_⟩:=cover.exists_path_lifts γ.toContinuousMap 0 γ.source
  exact ⟨η 1,(congrFun eq 1).trans γ.target⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.halfspace_boundary_smooth_plane_cover
