import TwoAxisHelicoid.PaperEveryNonfillableOriginalEndHasAWholeStrictPositiveOrNegativeHeightComponentMissingEveryPrescribedCompactMaterialCoreAtEveryGenericPhysicalLevel
import TwoAxisHelicoid.PaperAllButFinitelyManyWholePhysicalSectionComponentsAvoidEachPrescribedCompactCore
import TwoAxisHelicoid.PaperProperRotation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology RealInnerProductSpace

theorem infinitely_many_open_proper_line_components_of_an_actual_original_level_trap_a_strict_sign_component_beyond_every_compact
    (s:PaperSurface)(h:s.carrier→ℝ)(ch:Continuous h)(c:ℝ)
    (thin:¬(interior {p:s.carrier|h p=c}).Nonempty)
    (op:∀p:h ⁻¹' {c},IsOpen (connectedComponent p))
    (lines:∀p:h ⁻¹' {c},∃e:ℝ≃ₜconnectedComponent p,IsClosedEmbedding (fun t=>(e t).val.val))
    (many:(range (connectedComponent:(h ⁻¹' {c})→Set (h ⁻¹' {c}))).Infinite)
    (K:Set s.carrier)(ck:IsCompact K):
    ∃p:s.carrier,(c<h p ∧ Disjoint K (connectedComponentIn {q|c<h q} p)) ∨
      (h p<c ∧ Disjoint K (connectedComponentIn {q|h q<c} p)):=by
  apply arbitrarily_distant_whole_original_level_lines_trap_a_whole_strict_sign_component_away_from_every_compact_material_core s h c thin _ K ck
  intro B
  let X:=coordinateToEuclidean ∘ s.position
  have em:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  have lc:IsClosed (h ⁻¹' {c}):=isClosed_singleton.preimage ch
  let Q:=(X ∘ (Subtype.val:(h ⁻¹' {c})→s.carrier)) ⁻¹' closedBall 0 B
  have cq:IsCompact Q:=(em.comp lc.isClosedEmbedding_subtypeVal).isProperMap.isCompact_preimage (isCompact_closedBall 0 B)
  obtain ⟨_,⟨p,rfl⟩,dis⟩:=(infinitely_many_whole_open_components_avoid_each_prescribed_compact_set op many Q cq).nonempty
  obtain ⟨e,ce⟩:=lines p
  refine ⟨_,ce,fun t=>⟨(e t).val.property,?_⟩⟩
  exact lt_of_not_ge fun leq=>Set.disjoint_left.mp dis (e t).property (show (e t).val∈Q from mem_closedBall_zero_iff.mpr leq)

theorem in_every_unit_direction_infinitely_many_global_components_on_a_generic_high_physical_level_of_the_original_surface_force_a_whole_strict_sign_component_beyond_every_material_compact
    (s:PaperSurface)(m:E3)(unit:‖m‖=1):
    let h:=fun q:s.carrier=>inner ℝ (coordinateToEuclidean (s.position q)) m
    ∃E:Set ℝ,E.Countable ∧ ∃D:ℝ,∀c:ℝ,D < |c| →c∉E→
      (range (connectedComponent:(h ⁻¹' {c})→Set (h ⁻¹' {c}))).Infinite→
      ∀K:Set s.carrier,IsCompact K→∃p:s.carrier,(c<h p ∧ Disjoint K (connectedComponentIn {q|c<h q} p)) ∨
        (h p<c ∧ Disjoint K (connectedComponentIn {q|h q<c} p)):=by
  let _ : SecondCountableTopology s.carrier:=s.closedEmbedding.isEmbedding.secondCountableTopology
  intro h
  obtain ⟨O,slot⟩:=exists_isometry_with_prescribed_third_coordinate m unit
  let G:HelicoidSpatialFrame:=⟨paperRotationCoordinates O,paperRotationCoordinates_inner O,0⟩
  have hg:(fun q:s.carrier=>G.homeo (s.position q) 2)=h:=by
    funext q
    change (0+paperRotationCoordinates O (s.position q)) 2=_
    rw [zero_add];exact slot _
  obtain ⟨_,_,E,ec,d,all⟩:=s.generic_high_actual_levels_supply_BB_arms G
  rw [hg] at all
  let A:={c:ℝ|(interior {p:s.carrier|h p=c}).Nonempty}
  have ac:A.Countable:=only_countably_many_real_levels_of_any_function_on_a_separable_material_space_can_contain_a_nonempty_open_set h
  have ch:Continuous h:=(surfaceCartesianEquiv.symm.toHomeomorph.continuous.comp s.closedEmbedding.continuous).inner continuous_const
  refine ⟨E∪A,ec.union ac,d,?_⟩
  intro c big outside many K ck
  have op:=s.all_height_components_open G c
  rw [hg] at op
  apply infinitely_many_open_proper_line_components_of_an_actual_original_level_trap_a_strict_sign_component_beyond_every_compact s h ch c (fun yes=>outside (Or.inr yes)) op _ many K ck
  intro p
  obtain ⟨_,_,e,ce,_⟩:=(all c big (fun yes=>outside (Or.inl yes))).2 p
  exact ⟨e,ce⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.infinitely_many_open_proper_line_components_of_an_actual_original_level_trap_a_strict_sign_component_beyond_every_compact
#print axioms TwoAxisHelicoid.Paper.in_every_unit_direction_infinitely_many_global_components_on_a_generic_high_physical_level_of_the_original_surface_force_a_whole_strict_sign_component_beyond_every_material_compact
