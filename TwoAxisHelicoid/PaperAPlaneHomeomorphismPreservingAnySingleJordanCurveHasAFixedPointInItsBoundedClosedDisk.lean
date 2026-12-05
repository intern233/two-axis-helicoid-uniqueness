import TwoAxisHelicoid.PaperEveryContinuousPlanarMapPreservingAClosedJordanDiskHasAFixedPointByTheTwoDimensionalIntermediateValueTheorem
import TwoAxisHelicoid.BoundedPlaneFill
import TwoAxisHelicoid.PrescribedPlanarSchoenflies
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Topology Bornology Complex

private theorem the_bounded_fill_of_the_planar_unit_circle_is_the_closed_unit_disk:
    boundedPlaneFill (sphere (0:ℂ) 1)=closedBall 0 1:=by
  have far:(1:ℝ)<‖(2:ℂ)‖:=by norm_num
  obtain ⟨eq,sub⟩:=boundedPlaneFill_eq_exterior zero_le_one
    (U:=sphere (0:ℂ) 1) (fun _ h=>(mem_sphere_zero_iff_norm.mp h).le) far
  apply Subset.antisymm sub
  intro z hz
  rw [eq]
  change z∉connectedComponentIn (sphere (0:ℂ) 1)ᶜ (2:ℂ)
  intro same
  have root:(2:ℂ)∈connectedComponentIn (sphere (0:ℂ) 1)ᶜ (2:ℂ):=mem_connectedComponentIn (fun h=>far.ne' (mem_sphere_zero_iff_norm.mp h))
  obtain ⟨w,hw,weq⟩:=isPreconnected_connectedComponentIn.intermediate_value same root continuous_norm.continuousOn
    (show (1:ℝ)∈Icc ‖z‖ ‖(2:ℂ)‖ from ⟨mem_closedBall_zero_iff.mp hz,far.le⟩)
  exact (connectedComponentIn_subset _ _ hw) (mem_sphere_zero_iff_norm.mpr weq)

/-- A homeomorphism of the parameter plane preserving the set of one Jordan curve
also preserves its canonical bounded disk and has a fixed point there. -/
theorem a_homeomorphism_of_the_parameter_plane_preserving_one_jordan_curve_has_a_fixed_point_in_its_bounded_disk
    (e:ℂ≃ₜℂ){g:sphere (0:ℂ) 1→ℂ}(emb:Topology.IsEmbedding g)(stable:e '' range g=range g):
    ∃z∈boundedPlaneFill (range g),e z=z:=by
  obtain ⟨F,agree⟩:=planar_schoenflies_between_parametrizations Subtype.val g Topology.IsEmbedding.subtypeVal emb
  have edge:F '' sphere (0:ℂ) 1=range g:=by
    ext z;constructor
    · rintro ⟨w,hw,rfl⟩;exact ⟨⟨w,hw⟩,(agree ⟨w,hw⟩).symm⟩
    · rintro ⟨w,rfl⟩;exact ⟨w,w.property,agree w⟩
  have disk:F '' closedBall (0:ℂ) 1=boundedPlaneFill (range g):=by
    rw [←the_bounded_fill_of_the_planar_unit_circle_is_the_closed_unit_disk,boundedPlaneFill_homeomorph,edge]
  have invariant:e '' (F '' closedBall (0:ℂ) 1)=F '' closedBall (0:ℂ) 1:=by
    rw [disk,boundedPlaneFill_homeomorph,stable]
  obtain ⟨z,hz,fix⟩:=every_continuous_map_preserving_a_closed_schoenflies_disk_has_a_fixed_point F e e.continuous
    (mapsTo_iff_image_subset.mpr invariant.subset)
  exact ⟨z,disk ▸ hz,fix⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_homeomorphism_of_the_parameter_plane_preserving_one_jordan_curve_has_a_fixed_point_in_its_bounded_disk
