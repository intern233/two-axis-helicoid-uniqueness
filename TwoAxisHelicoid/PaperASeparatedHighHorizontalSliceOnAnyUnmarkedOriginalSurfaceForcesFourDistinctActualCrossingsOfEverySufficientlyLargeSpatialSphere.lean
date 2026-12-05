import TwoAxisHelicoid.PaperTheHeightsWithAnySpecifiedNumberOfDistinctActualCrossingsOfACompactPhysicalObservationSetFormABorelSet
import TwoAxisHelicoid.PaperEachWholeActualGenericHighPlaneComponentIsAClosedEmbeddedProperLineInThreeSpace
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory
open scoped Topology
/-- A pair of disjoint complete physical lines has four actual, distinct crossings on every sphere beyond their two marked radii. No tangency condition is imposed on the sphere. -/
theorem two_disjoint_proper_embedded_lines_at_one_physical_height_force_four_distinct_crossings_of_every_large_sphere
    {M:Set E3}(h:E3→ℝ){c:ℝ}(γ δ:ℝ→E3)(g:Injective γ)(d:Injective δ)(pg:IsProperMap γ)(pd:IsProperMap δ)
    (apart:∀s t,γ s≠δ t)(gM:∀t,γ t∈M ∧ h (γ t)=c)(dM:∀t,δ t∈M ∧ h (δ t)=c):
    ∀ᶠ R in atTop,c∈physicalLevelsWithManyCrossings h (M∩sphere 0 R) 4:=by
  filter_upwards [eventually_gt_atTop (max ‖γ 0‖ ‖δ 0‖)] with R far
  obtain ⟨⟨a,ap,ar⟩,b,bn,br⟩:=both_tails_of_a_proper_physical_line_cross_each_strictly_larger_sphere γ pg 0 ((le_max_left _ _).trans_lt far)
  obtain ⟨⟨x,xp,xr⟩,y,yn,yr⟩:=both_tails_of_a_proper_physical_line_cross_each_strictly_larger_sphere δ pd 0 ((le_max_right _ _).trans_lt far)
  have ab:γ a≠γ b:=fun eq=>(bn.trans ap).ne' (g eq)
  have xy:δ x≠δ y:=fun eq=>(yn.trans xp).ne' (d eq)
  let f:Fin 4→E3:=![γ a,γ b,δ x,δ y]
  have inj:Injective f:=by
    intro i j eq
    fin_cases i <;>fin_cases j <;>simp_all [f,Ne.symm (apart _ _ : γ a≠δ x),Ne.symm (apart _ _ : γ a≠δ y),Ne.symm (apart _ _ : γ b≠δ x),Ne.symm (apart _ _ : γ b≠δ y),Ne.symm ab,Ne.symm xy]
  refine ⟨f,inj,?_⟩
  intro i
  fin_cases i
  · exact ⟨⟨(gM _).1,mem_sphere_zero_iff_norm.mpr ar⟩,(gM _).2⟩
  · exact ⟨⟨(gM _).1,mem_sphere_zero_iff_norm.mpr br⟩,(gM _).2⟩
  · exact ⟨⟨(dM _).1,mem_sphere_zero_iff_norm.mpr xr⟩,(dM _).2⟩
  · exact ⟨⟨(dM _).1,mem_sphere_zero_iff_norm.mpr yr⟩,(dM _).2⟩
/-- Outside countably many heights and sufficiently far from the core, failure of connectedness forces four genuine crossings, with a threshold allowed to depend on the fixed height. -/
theorem at_every_generic_high_height_of_an_unmarked_original_surface_disconnectedness_forces_four_distinct_actual_points_on_every_large_exact_spatial_sphere
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M):
    ∃B:Set ℝ,B.Countable ∧ ∃D:ℝ,∀c:ℝ,D < |c| →c∉B→
      ¬IsPreconnected {p:M|(p:E3) 2=c}→∀ᶠ R in atTop,c∈physicalLevelsWithManyCrossings (fun p:E3=>p 2) (M∩sphere 0 R) 4:=by
  obtain ⟨B,bc,D,lines⟩:=the_whole_component_of_each_actual_generic_high_horizontal_plane_section_is_a_properly_embedded_real_line raw
  refine ⟨B,bc,D,?_⟩
  intro c big reg no
  let T:={p:M|(p:E3) 2=c}
  have diff:∃p q:T,connectedComponent p≠connectedComponent q:=by
    by_contra! eq
    apply no
    apply isPreconnected_iff_preconnectedSpace.mpr
    apply preconnectedSpace_iff_connectedComponent.mpr
    intro p
    exact eq_univ_of_forall (fun q=> (eq p q).symm ▸ mem_connectedComponent)
  obtain ⟨p,q,dif⟩:=diff
  obtain ⟨e,emb,pr⟩:=lines c big reg p
  obtain ⟨f,em,pr'⟩:=lines c big reg q
  let γ(t:ℝ):E3:=(e t).val.val
  let δ(t:ℝ):E3:=(f t).val.val
  have apart(s t:ℝ):γ s≠δ t:=by
    intro eq
    have same:(e s).val=(f t).val:=Subtype.ext (Subtype.ext eq)
    have a:=connectedComponent_eq (e s).property
    have b:=connectedComponent_eq (f t).property
    rw [same] at a
    exact dif (a.trans b.symm)
  exact two_disjoint_proper_embedded_lines_at_one_physical_height_force_four_distinct_crossings_of_every_large_sphere (fun p:E3=>p 2) γ δ emb.injective em.injective pr pr' apart (fun t=>⟨(e t).val.val.property,(e t).val.property⟩) (fun t=>⟨(f t).val.val.property,(f t).val.property⟩)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_every_generic_high_height_of_an_unmarked_original_surface_disconnectedness_forces_four_distinct_actual_points_on_every_large_exact_spatial_sphere
