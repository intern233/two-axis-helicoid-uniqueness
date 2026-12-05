import TwoAxisHelicoid.PaperSameDetachedFirstMergerComponentInAllCentralSlices
import TwoAxisHelicoid.PaperAllOriginalMaterialPointsSufficientlyNearEveryNonzeroBlowdownSingularityAreJoinedInsideAnyPrescribedSpatialBall
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Local connectivity at a true off-origin singularity joins all nearby samples in the
original open physical ball, which forces them into the same component there. -/
theorem a_nonzero_genuine_singularity_inside_a_first_merger_ball_cannot_belong_to_both_its_core_and_its_detached_material_traces
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {b:ℝ}{x:E3}(xs:x∈D.P)(nz:x≠0)(xb:‖x‖<b)
    (first:x∈D.coreTrace b)(second:x∈D.detachedTrace b):False := by
  let Y:=fun (i:ℕ)(p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
  let C:=fun i=>connectedComponentIn ((Y i) ⁻¹' ball 0 b) core
  have dp:0<b-‖x‖:=sub_pos.mpr xb
  obtain ⟨r,rp,conn⟩:=every_pair_of_original_material_samples_sufficiently_near_a_nonzero_true_singularity_is_joined_in_any_prescribed_spatial_ball s D.marks.positive D.marks.shrinks nz (D.singular x xs) _ dp
  obtain ⟨i,join,⟨_,⟨p,hp,rfl⟩,pc⟩,⟨_,⟨q,hq,rfl⟩,qc⟩⟩:=
    ((conn.filter_mono D.finer).and ((first (ball x r) (ball_mem_nhds _ rp)).and (second (ball x r) (ball_mem_nhds _ rp)))).exists
  obtain ⟨γ,stay⟩:=join p q pc qc
  have sub:range γ⊆(Y i) ⁻¹' ball 0 b:=by
    rintro _ ⟨t,rfl⟩
    have h:dist (Y i (γ t)) x < b-‖x‖:=stay t
    have bd:=dist_triangle (Y i (γ t)) x 0
    rw [dist_zero_right,dist_zero_right] at bd
    exact mem_ball_zero_iff.mpr (by linarith)
  have pγ:p∈range γ:=⟨0,γ.source⟩
  have qγ:q∈range γ:=⟨1,γ.target⟩
  have orig:p∈C i:=by
    by_contra miss
    have fr:p∈frontier (C i):=⟨hp,fun h=>miss (interior_subset h)⟩
    let _ : LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
    have ct:Continuous (Y i):=(continuous_const (y:=a i)).smul (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
    have level:=component_frontier_lies_on_level (ct.dist (continuous_const (y:=(0:E3)))) fr
    have eq:‖Y i p‖=b:=by simpa only [dist_zero_right] using level
    exact (mem_ball_zero_iff.mp (sub pγ)).ne eq
  have qp:=(isPreconnected_range γ.continuous).subset_connectedComponentIn pγ sub qγ
  exact hq ((connectedComponentIn_eq orig) ▸ qp)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_nonzero_genuine_singularity_inside_a_first_merger_ball_cannot_belong_to_both_its_core_and_its_detached_material_traces
