import TwoAxisHelicoid.PaperPlaneHasPointAwayFromRawSingularities
import TwoAxisHelicoid.PaperPhysicalFullPlaneIsFlat
import TwoAxisHelicoid.PaperRawPlanarConcentrationWithoutSingularResidual
import TwoAxisHelicoid.PaperClosedPlanarPartOfMarkedSupport
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- A family of marked concentration sets, saturated on its actual double
leaves and obeying the upper two-plane maximum principle, consists of
genuine flat leaves of the raw atlas. Every member shares its central plane
with all the others, even for an arbitrary singular set. -/
theorem flat_atlas_planes_for_closed_marked_supports
    {s:PaperSurface} {N:s.carrier→E3}
    (hN_cont:Continuous N) (hN_unit:∀ p,‖N p‖=1)
    (hN_perp:∀ q v,⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v),N q⟫=0)
 (a:ℕ→ℝ) (shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V)
    {ι:Type*} (u₀:ι) (C:ι→Set E3) (cl:∀u,IsClosed (C u))
    (maximum:∀u,∀x∈C u,x≠0→¬HasStrictTwoPlaneMaximum (C u) x)
    (spheres:∀u,∀r:ℝ,0<r→∃x∈C u,‖x‖=r)
    (dbl:∀u,∀x∈C u,x∉S→HasDoubleNormalSheets s N a l S L x)
    (sat:∀u,∀x∈C u,x∉S→A.leaf x⊆C u):
    ∃n:E3,‖n‖=1 ∧ IsFlatBlowdownPlane A n 0 ∧ ∀u:ι,
      ∃J:Set ℝ,IsClosed J ∧ 0∈J ∧ C u={y:E3|inner ℝ n y∈J} ∧
        ∀t∈J,IsFlatBlowdownPlane A n t:=by
  obtain ⟨p,pc,norm⟩:=spheres u₀ 1 zero_lt_one
  have pn:p≠0:=by rintro rfl;simp at norm
  have dense:=raw_two_plane_maximum_principle_implies_regular_points_dense_off_origin
    s a shrinks finer A blowup regular hits outside (C u₀) (cl _) (maximum _) p pc pn
  obtain ⟨x,⟨cx,off⟩,_⟩:=Metric.mem_closure_iff.mp dense 1 zero_lt_one
  have dx:=dbl u₀ x cx off
  obtain ⟨n,unit,all⟩:=raw_all_double_leaves_are_parallel_planes_minus_raw_singular_set hN_cont hN_unit hN_perp
    a shrinks finer A blowup regular hits outside x dx.1 (⟨x,A.mem_leaf_self x⟩:IntrinsicBlowdownLeaf A x) dx
  have geom{u:ι}{y:E3}(cy:y∈C u)(ns:y∉S):=all y (dbl _ y cy ns).1
    (⟨y,A.mem_leaf_self y⟩:IntrinsicBlowdownLeaf A y) (dbl _ y cy ns)
  have dim:dimH S≤1:=(raw_blowdown_singular_projection_cover s a shrinks finer A blowup regular hits outside).1
  have one(u:ι):∃J:Set ℝ,IsClosed J ∧ 0∈J ∧ C u={y:E3|inner ℝ n y∈J} ∧ ∀t∈J,IsFlatBlowdownPlane A n t:=by
    have planar:∀y∈C u,y∉S→∀z:E3,inner ℝ n z=inner ℝ n y→z∈C u:=by
      intro y cy ns z hz
      apply closure_minimal (sat u y cy ns) (cl _)
      rw [(geom cy ns).2.1]
      exact hz
    obtain ⟨J,jc,_,decomp⟩:=closed_support_with_planar_regular_points (cl u) n unit planar
    obtain ⟨full,zj,_⟩:=raw_planar_concentration_has_no_singular_residual s a shrinks finer A blowup regular hits outside (cl _) jc decomp (spheres _) (maximum _)
    refine ⟨J,jc,zj,full,?_⟩
    intro t tj
    obtain ⟨y,ht,ns⟩:=physical_affine_plane_has_point_off_one_dimensional_set dim unit t
    have cy:y∈C u:=(Set.ext_iff.mp full y).mpr (show inner ℝ n y∈J from ht ▸ tj)
    have g:=geom cy ns
    rw [←ht]
    exact A.physical_full_plane_is_flat A.closedL (dbl _ y cy ns).1 unit g.1 g.2.1
  obtain ⟨J,_,j0,_,flat⟩:=one u₀
  exact ⟨n,unit,flat 0 j0,one⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.flat_atlas_planes_for_closed_marked_supports
