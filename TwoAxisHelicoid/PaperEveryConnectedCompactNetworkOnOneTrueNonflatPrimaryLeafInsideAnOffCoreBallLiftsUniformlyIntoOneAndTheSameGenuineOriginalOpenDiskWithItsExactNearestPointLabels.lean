import TwoAxisHelicoid.PaperACompactPositiveMaterialConnectorAndEveryBoundedPositiveVerticalLiftOfASmallFloorCircleAroundANonzeroContactFitWithMarginInOneOrdinaryEuclideanBallMissingTheOriginalCore
import TwoAxisHelicoid.PaperRawSingleSheetCompactContinuousLift
import TwoAxisHelicoid.PaperOffOriginBallDiskComponents
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Every fixed connected compact network in a regular true leaf can be lifted simultaneously with a single nearest-material labeling. If the network lies in a buffered spatial ball missing the collapsed core, all the labels belong to one actual original open-disk component inside that same ball. -/
theorem FirstMergerRawBlowdown.every_connected_compact_network_on_one_genuine_primary_nonflat_leaf_in_a_buffered_off_core_ball_has_simultaneous_uniform_actual_material_lifts_entirely_in_one_true_original_open_disk_component
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){n x:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0)(xr:x∈D.L\D.P)(xf:¬IsFlatBlowdownPlane D.atlas n (inner ℝ n x))
    {K:Set E3}{y c:E3}{r R:ℝ}(kc:IsCompact K)(conn:IsPreconnected K)(yk:y∈K)(own:K⊆D.atlas.leaf x)
    (inside:K⊆ball c r)(margin:r<R)(away:R<‖c‖):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    ∃(U:Set E3)(π:ℕ→E3→s.carrier),IsOpen U ∧ K⊆U ∧
      TendstoUniformlyOn (fun i t=>X i (π i t)) id (D.l:Filter ℕ) K ∧
      (∀i t p,dist t (X i (π i t))≤dist t (X i p)) ∧
      ∀ᶠ i in (D.l:Filter ℕ),ContinuousOn (π i) U ∧
        let E:=connectedComponentIn ((X i) ⁻¹' ball c R) (π i y)
        Nonempty (E ≃ₜ complexUnitDisk) ∧ (∀t∈K,π i t∈E) ∧
        ∀t∈K,∀v∈K,JoinedIn E (π i t) (π i v):=by
  classical
  intro X
  obtain ⟨N,nc,un,orth⟩:=punctured_minimal_immersion_continuous_unit_normal s.topologicalType s.smooth s.immersion s.minimal
  have ng:¬IsFlatBlowdownPlane D.atlas n (inner ℝ x n):=by rwa [real_inner_comm n x]
  obtain ⟨single,_,_⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside N nc un orth flat xr ng
  have regular:K⊆D.L\D.P:=fun v hv=>D.atlas.leaf_subset_regular xr (own hv)
  obtain ⟨U,π,op,inc,ct,near,uniform⟩:=raw_single_sheet_compact_sets_have_continuous_uniform_lifts D.finer D.atlas kc ⟨y,yk⟩ regular
    (fun z hz=>D.regular z (regular hz).2) (fun z hz=>D.hits z (regular hz).1) N nc un orth (fun z hz=>single _ (own hz))
  refine ⟨U,π,op,inc,uniform,near,?_⟩
  have disks:=actual_off_origin_ball_eventually_has_disk_components s a D.atlas.positive D.marks.shrinks c R away
  filter_upwards [ct,Metric.tendstoUniformlyOn_iff.mp uniform (R-r) (sub_pos.mpr margin),D.finer disks] with i cont clos disk
  let E:=connectedComponentIn ((X i) ⁻¹' ball c R) (π i y)
  have fits(t:E3)(tk:t∈K):X i (π i t)∈ball c R:=by
    have d:=clos t tk
    change dist t (X i (π i t))<R-r at d
    have b:=mem_ball.mp (inside tk)
    apply mem_ball.mpr
    linarith only [dist_triangle_left (X i (π i t)) c t,d,b,dist_comm t (X i (π i t)),dist_comm c t]
  have mem:∀t∈K,π i t∈E:=by
    have net:IsPreconnected (π i '' K):=conn.image _ (cont.mono inc)
    have sub:π i '' K⊆(X i) ⁻¹' ball c R:=by rintro _ ⟨t,tk,rfl⟩;exact fits _ tk
    exact fun t tk=>net.subset_connectedComponentIn (mem_image_of_mem _ yk) sub (mem_image_of_mem _ tk)
  have diskE:Nonempty (E≃ₜcomplexUnitDisk):=disk _ (fits _ yk)
  refine ⟨cont,diskE,mem,?_⟩
  intro t tk v vk
  let h:=diskE.some
  have diskPath:IsPathConnected complexUnitDisk:=(convex_ball (0:ℂ) 1).isPathConnected ⟨0,mem_ball_self (by norm_num)⟩
  let _ : PathConnectedSpace complexUnitDisk:=isPathConnected_iff_pathConnectedSpace.mp diskPath
  let _ : PathConnectedSpace E:=h.symm.pathConnectedSpace
  obtain ⟨g⟩:=PathConnectedSpace.joined (⟨π i t,mem _ tk⟩:E) ⟨π i v,mem _ vk⟩
  exact ⟨g.map continuous_subtype_val,fun j=>(g j).property⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.every_connected_compact_network_on_one_genuine_primary_nonflat_leaf_in_a_buffered_off_core_ball_has_simultaneous_uniform_actual_material_lifts_entirely_in_one_true_original_open_disk_component

