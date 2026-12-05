import TwoAxisHelicoid.PaperAnActualSupportingCircleOnAnOriginalPlaneSectionForcesOneGenuineOneSidedExtremumOfThePhysicalAngularHeightOnEveryContinuousPolarSheetThroughTheContact
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology Manifold ContDiff RealInnerProductSpace
theorem genuine_local_polar_sheets_with_angular_height_crossing_at_all_far_marks_in_each_of_uncountably_many_actual_planes_force_the_original_conformal_one_point_filling
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(m:E3)(unit:‖m‖=1)
    (J:Set ℝ)(many:¬J.Countable)
    (sheets:∀c∈J,∃R:ℝ,∀p∈M,R<‖p-c • m‖ → inner ℝ p m=c →
      ∃(X:ℝ×ℝ→E3)(U:Set (ℝ×ℝ)),IsOpen U ∧ (0,0)∈U ∧ X (0,0)=p ∧
        ContinuousOn X U ∧ (∀z∈U,X z∈M) ∧
        (∀z∈U,z.1<0 → ‖X z-inner ℝ (X z) m • m‖<‖p-c • m‖) ∧
        (¬IsLocalExtr (fun t:ℝ=>inner ℝ (X (0,t)) m) 0 ∨ deriv (fun t:ℝ=>inner ℝ (X (0,t)) m) 0≠0)):
    letI:=S
    ∃T:ChartedSpace ℂ (OnePoint M),letI:=T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M):=by
  let _:=S
  by_contra no
  obtain ⟨A,ac,holes⟩:=nonfillability_forces_arbitrarily_far_supporting_circles_on_every_generic_actual_height_plane_with_the_nearby_material_level_entirely_outside_the_circle raw normal hS no m unit
  obtain ⟨c,cj,ca⟩:=Set.not_subset.mp (show ¬J⊆A from fun sub=>many (ac.mono sub))
  obtain ⟨R,field⟩:=sheets c cj
  obtain ⟨p,pm,far,ph,ε,ep,lower⟩:=holes c ca R
  obtain ⟨X,U,op,base,start,cont,phys,inward,cross⟩:=field p pm far ph
  obtain ⟨_,_,_,ext,van⟩:=a_true_material_supporting_circle_forces_all_inner_points_of_each_small_polar_sheet_onto_one_height_side_and_an_actual_angular_extremum_on_its_contact_circle m c p ph ep lower X op base start cont phys inward
  exact cross.elim (fun noext=>noext ext) (fun slope=>slope van)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.genuine_local_polar_sheets_with_angular_height_crossing_at_all_far_marks_in_each_of_uncountably_many_actual_planes_force_the_original_conformal_one_point_filling
