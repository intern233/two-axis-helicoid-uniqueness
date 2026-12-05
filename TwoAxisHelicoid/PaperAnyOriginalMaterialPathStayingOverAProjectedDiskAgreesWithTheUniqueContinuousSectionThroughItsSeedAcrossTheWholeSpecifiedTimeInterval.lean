import TwoAxisHelicoid.PaperOnEveryCompactStarShapedPatchOfFlatMaterialSeedWindowsTheUniformlyLowOriginalProjectionGraphCanBeChosenToPassThroughTheExactPrescribedMovingMaterialMark
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology unitInterval
/-- One projected disk containing a whole portion of a material trajectory
determines that trajectory once it contains its initial mark. -/
theorem an_actual_section_on_an_open_projection_disk_determines_the_end_of_every_material_path_with_that_seed_and_projected_subinterval
    {M:Type*}[TopologicalSpace M][T2Space M][ChartedSpace ℂ M](P:M→ℂ)(f:I→M)(cf:Continuous f)
    (T:I→ℂ)(ct:Continuous T)(pr:∀u,P (f u)=T u)(U:Set ℂ)(op:IsOpen U)
    (g:ℂ→M)(cg:ContinuousOn g U)(inv:∀z∈U,P (g z)=z)
    (a b:I)(fit:∀u∈uIcc a b,T u∈U)(seed:g (T a)=f a):g (T b)=f b:=by
  let S:=uIcc a b
  let _:PreconnectedSpace S:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_uIcc
  let A:S:=⟨a,left_mem_uIcc⟩
  let B:S:=⟨b,right_mem_uIcc⟩
  let G:C(S,M):=⟨fun u=>g (T u.val),cg.comp_continuous (ct.comp continuous_subtype_val) (fun u=>fit _ u.property)⟩
  let F:C(S,M):=⟨fun u=>f u.val,cf.comp continuous_subtype_val⟩
  obtain ⟨_,loc⟩:=the_union_of_material_projection_charts_is_open_and_the_projection_is_a_local_homeomorphism_there P
  exact one_regular_lift_determines_every_other_lift_on_a_connected_parameter_space P loc G F
    (fun u=>an_exact_continuous_section_through_an_open_planar_disk_is_in_the_original_projection_chart_region P op g cg inv (fit _ u.property))
    (fun u=>(inv _ (fit _ u.property)).trans (pr _).symm) A seed B
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_actual_section_on_an_open_projection_disk_determines_the_end_of_every_material_path_with_that_seed_and_projected_subinterval
