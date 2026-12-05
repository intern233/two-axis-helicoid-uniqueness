import TwoAxisHelicoid.PaperEveryActualUnmarkedBlowdownSeesTheEntireClosedDiskOfEachCentralPlaneInTheSpatialTraceOfTheTrueComponentContainingAnyChosenFixedMaterialPoint
import TwoAxisHelicoid.PaperAllOriginalMaterialPointsSufficientlyNearEveryNonzeroBlowdownSingularityAreJoinedInsideAnyPrescribedSpatialBall
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- At a true nonzero singularity on a central plane, all sufficiently close samples
belong to the original core component inside every ball of radius strictly greater
than the distance to that singularity. -/
theorem every_nearby_material_sample_at_a_nonzero_central_singularity_is_accessible_to_the_original_core_inside_each_strictly_larger_physical_ball
    (s:PaperSurface)(core:s.carrier)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0)){S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧
      B<surfaceCurvatureScale (fun p=>a i • s.position p) q)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V→
      surfaceCurvatureScale (fun p=>a i • s.position p) q≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∉V)
    {m:E3}(flat:IsFlatBlowdownPlane A m 0){x:E3}(sing:x∈S)(nz:x≠0)
    (onPlane:inner ℝ x m=0){b:ℝ}(xb:‖x‖<b):
    let Y:=fun (i:ℕ)(q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∃δ>0,∀ᶠ i in (l:Filter ℕ),∀q:s.carrier,Y i q∈ball x δ →
      q∈connectedComponentIn ((Y i) ⁻¹' ball 0 b) core:=by
  intro Y
  let C:=fun i=>connectedComponentIn ((Y i) ⁻¹' ball 0 b) core
  have dp:0<b-‖x‖:=sub_pos.mpr xb
  have bp:0<b:=(norm_nonneg x).trans_lt xb
  have first:=in_every_genuine_raw_unmarked_blowdown_the_component_containing_each_fixed_core_point_has_the_whole_closed_central_planar_disk_in_its_spatial_trace
    s core finer sh A blow regular hits outside flat bp x xb.le onPlane
  obtain ⟨r,rp,conn⟩:=every_pair_of_original_material_samples_sufficiently_near_a_nonzero_true_singularity_is_joined_in_any_prescribed_spatial_ball s A.positive sh nz (blow x sing) _ dp
  refine ⟨r,rp,?_⟩
  filter_upwards [finer conn,first (ball x r) (ball_mem_nhds _ rp)] with i join witness
  obtain ⟨_,⟨p,hp,rfl⟩,pc⟩:=witness
  intro q qc
  obtain ⟨γ,stay⟩:=join p q pc qc
  have sub:range γ⊆(Y i) ⁻¹' ball 0 b:=by
    rintro _ ⟨t,rfl⟩
    have near:dist (Y i (γ t)) x<b-‖x‖:=stay t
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
  exact (connectedComponentIn_eq orig) ▸ ((isPreconnected_range γ.continuous).subset_connectedComponentIn pγ sub qγ)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_nearby_material_sample_at_a_nonzero_central_singularity_is_accessible_to_the_original_core_inside_each_strictly_larger_physical_ball
