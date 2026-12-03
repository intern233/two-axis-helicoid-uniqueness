import TwoAxisHelicoid.PaperLeafAffineHeightGaussian
import TwoAxisHelicoid.PaperHalfspacePlaneCover

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates DifferentialGeometry.Geometry.Riemannian.Exponential
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A genuine blowdown leaf lying in an open halfspace through a prescribed spatial point
has a covering from the ordinary plane by a smooth local diffeomorphism.
The radial metric's completeness is the only metric input. -/
theorem BlowdownRegularAtlas.intrinsicLeaf_affine_open_halfspace_plane_cover
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L\S)
    (T:E3→L[ℝ]ℝ) (o:E3) (unit:‖T‖≤1) (positive:∀ q:IntrinsicBlowdownLeaf A x,0<T (q.position-o)) :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := A.intrinsicLeaf_isManifold reg
    letI := A.intrinsicLeaf_hausdorff reg
    letI := (A.intrinsicLeaf_countability reg).1
    ∀ g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (IntrinsicBlowdownLeaf A x), DifferentialGeometry.RiemannianMetricComplete g →
      (∀ q v w,g.inner q v w=(‖q.position-o‖^2)⁻¹*(A.intrinsicLeafInducedMetric reg).inner q v w) →
      ∃ F:ℂ→IntrinsicBlowdownLeaf A x,Function.Surjective F ∧ IsCoveringMap F ∧
        IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := A.intrinsicLeaf_isManifold reg
  let _ := A.intrinsicLeaf_hausdorff reg
  let _ := (A.intrinsicLeaf_countability reg).1
  let _ := A.intrinsicLeaf_pathConnected reg
  intro g complete form
  let X:=fun y:IntrinsicBlowdownLeaf A x=>y.position-o
  obtain ⟨sx,_⟩:=A.translated_position_induces_leaf_metric reg o
  obtain ⟨k,ck,coef⟩:=complete_height_metric_of_complete_radial_metric (A.intrinsicLeafInducedMetric reg) g complete X sx form T unit positive
  have K:=A.intrinsicLeaf_affine_height_gaussian reg T o positive k coef
  let p:IntrinsicBlowdownLeaf A x:=⟨x,A.mem_leaf_self x⟩
  let F:=framedExpMap k p
  obtain ⟨cover,loc⟩:=complete_nonpositive_leaf_plane_cover k ck p (fun z=>intrinsic_leaf_sectional_nonpos_of_gaussian k z (K z))
  refine ⟨F,?_,cover,loc⟩
  intro q
  obtain ⟨γ⟩:=PathConnectedSpace.joined (F 0) q
  obtain ⟨η,lifts,_⟩:=cover.exists_path_lifts γ.toContinuousMap 0 γ.source
  exact ⟨η 1,(congrFun lifts 1).trans γ.target⟩

end TwoAxisHelicoid.Paper
