import TwoAxisHelicoid.PaperOnAnyTwoActualLowLiftsInALocallyInjectivelyProjectedSpatialSupportTheStrictHeightOrderIsTheSameAtEveryPairOfTimes
import TwoAxisHelicoid.PaperOnEveryCompactStarShapedPatchOfFlatMaterialSeedWindowsTheUniformlyLowOriginalProjectionGraphCanBeChosenToPassThroughTheExactPrescribedMovingMaterialMark
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology unitInterval
theorem material_paths_in_the_true_projection_chart_region_with_the_same_complete_projected_trace_transfer_initial_strict_normal_height_order_to_their_endpoints
    {M:Type*}[TopologicalSpace M][T2Space M][ChartedSpace ℂ M](Z:M→E3)(ci:Continuous Z)(inj:Injective Z)
    {n:E3}(un:‖n‖=1)(f g:I→M)(cf:Continuous f)(cg:Continuous g):
    let P:=concentrationPlaneProjection un
    let U:=OriginalProjectionChartRegion (P ∘ Z)
    let H:=fun q:M=>inner ℝ n (Z q)
    (∀u,f u∈U ∧ g u∈U)→(∀u,P (Z (f u))=P (Z (g u)))→H (f 0)<H (g 0)→H (f 1)<H (g 1):=by
  intro P U H lands proj first
  have ch:Continuous H:=continuous_const.inner ci
  obtain ⟨_,loc⟩:=the_union_of_material_projection_charts_is_open_and_the_projection_is_a_local_homeomorphism_there (P ∘ Z)
  apply (on_any_two_lifts_in_a_spatial_support_with_locally_injective_projection_the_strict_height_order_at_one_time_is_equivalent_to_the_same_order_at_any_other_time (P ∘ Z) H ch U
    (⟨f,cf⟩:C(I,M)) (⟨g,cg⟩:C(I,M)) lands proj ?_ ?_ 0 1).mp first
  · intro u
    obtain ⟨e,src,same⟩:=loc _ (lands u).2
    refine ⟨e.source,e.open_source.mem_nhds src,?_⟩
    intro x hx y hy eq
    exact e.injOn hx.1 hy.1 (by rw [←same];exact eq)
  · intro x _ y _ hp hh
    exact inj (plane_projection_and_height_separate_points un hp (by rw [real_inner_comm n (Z x),real_inner_comm n (Z y)];exact hh))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.material_paths_in_the_true_projection_chart_region_with_the_same_complete_projected_trace_transfer_initial_strict_normal_height_order_to_their_endpoints
