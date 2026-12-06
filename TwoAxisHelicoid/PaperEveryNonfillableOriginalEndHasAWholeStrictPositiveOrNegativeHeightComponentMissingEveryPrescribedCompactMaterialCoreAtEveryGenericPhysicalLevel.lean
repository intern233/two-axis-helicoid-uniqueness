import TwoAxisHelicoid.PaperAWholeProperRegularHeightLineInATopologicalEndDiskBoundsATrueStrictHeightPhaseAvoidingTheEntireChosenCompactOriginalCore
import TwoAxisHelicoid.PaperEveryNonfillableOriginalSurfaceHasInfinitelyManyWholeProperPlaneSectionsAtEveryRegularHeightThroughEachIdealWindow
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology OnePoint Manifold ContDiff RealInnerProductSpace

/-- Only topology is used after the existence of complete physical level lines. -/
theorem arbitrarily_distant_whole_original_level_lines_trap_a_whole_strict_sign_component_away_from_every_compact_material_core
    (s:PaperSurface)(h:s.carrier→ℝ)(c:ℝ)(thin:¬(interior {p:s.carrier|h p=c}).Nonempty)
    (lines:∀B:ℝ,∃γ:ℝ→s.carrier,IsClosedEmbedding γ ∧ ∀t,h (γ t)=c ∧ B<‖coordinateToEuclidean (s.position (γ t))‖)
    (K:Set s.carrier)(ck:IsCompact K):
    ∃p:s.carrier,(c<h p ∧ Disjoint K (connectedComponentIn {q|c<h q} p)) ∨
      (h p<c ∧ Disjoint K (connectedComponentIn {q|h q<c} p)):=by
  let _ : LocallyCompactSpace s.carrier:=ChartedSpace.locallyCompactSpace ℂ s.carrier
  obtain ⟨V,vo,vi,off,⟨disk⟩⟩:=the_actual_topological_one_point_compactification_of_the_original_surface_has_an_open_disk_about_infinity_avoiding_any_prescribed_compact_material_core s ck
  have comp:IsCompact ((OnePoint.some:s.carrier→OnePoint s.carrier) ⁻¹' V)ᶜ:=((OnePoint.isOpen_iff_of_mem' vi).mp vo).1
  have xe:IsClosedEmbedding (coordinateToEuclidean ∘ s.position):=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  obtain ⟨B,bd⟩:=comp.exists_bound_of_continuousOn xe.continuous.continuousOn
  obtain ⟨γ,em,marks⟩:=lines B
  have room(t:ℝ):(γ t:OnePoint s.carrier)∈V:=by
    by_contra out
    exact (marks t).2.not_ge (bd (γ t) out)
  obtain ⟨p,big|small⟩:=a_true_proper_level_line_wholly_inside_a_topological_disk_at_infinity_traps_a_whole_strict_positive_or_negative_component_in_that_disk h thin vo vi disk γ em (fun t=>(marks t).1) room
  · exact ⟨p,Or.inl ⟨big.1,Set.disjoint_left.mpr fun q qk qa=>off q qk (big.2 qa)⟩⟩
  · exact ⟨p,Or.inr ⟨small.1,Set.disjoint_left.mpr fun q qk qa=>off q qk (small.2 qa)⟩⟩

theorem every_nonfillable_original_end_has_a_whole_strict_positive_or_negative_height_component_missing_every_prescribed_compact_core_at_every_generic_physical_level
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (m:E3)(unit:‖m‖=1):
    let h:=fun q:s.carrier=>inner ℝ (coordinateToEuclidean (s.position q)) m
    ∃E:Set ℝ,E.Countable ∧ ∀c∉E,∀K:Set s.carrier,IsCompact K→
      ∃p:s.carrier,(c<h p ∧ Disjoint K (connectedComponentIn {q|c<h q} p)) ∨
        (h p<c ∧ Disjoint K (connectedComponentIn {q|h q<c} p)):=by
  let _:=S
  let _ : SecondCountableTopology s.carrier:=s.closedEmbedding.isEmbedding.secondCountableTopology
  let h:=fun q:s.carrier=>inner ℝ (coordinateToEuclidean (s.position q)) m
  obtain ⟨d,r,R,t,F,rp,rt,_,_,_,_,_,_,_,all⟩:=every_nonfillable_original_surface_has_infinitely_many_whole_proper_plane_lines_through_each_ideal_window_at_each_regular_height s hs normal hS no
  obtain ⟨E,count,lines⟩:=all m unit
  let A:={c:ℝ|(interior {p:s.carrier|h p=c}).Nonempty}
  have ac:A.Countable:=only_countably_many_real_levels_of_any_function_on_a_separable_material_space_can_contain_a_nonempty_open_set h
  refine ⟨E∪A,count.union ac,?_⟩
  intro c outside K ck
  apply arbitrarily_distant_whole_original_level_lines_trap_a_whole_strict_sign_component_away_from_every_compact_material_core s h c (fun yes=>outside (Or.inr yes)) _ K ck
  intro B
  obtain ⟨G,_,dense,fib⟩:=lines c (fun yes=>outside (Or.inl yes))
  obtain ⟨y,hy⟩:=dense.nonempty
  have mag:‖(r:ℂ)‖=r:=by rw [norm_real,Real.norm_eq_abs,abs_of_pos rp]
  obtain ⟨C,q,_,_,_,_,_,_,far,k,ce,_⟩:=(fib y hy r mag univ univ_mem t rt B).nonempty
  have xe:IsClosedEmbedding (coordinateToEuclidean ∘ s.position):=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let e:s.carrier≃ₜM:=xe.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  let γ:=fun t:ℝ=>e.symm (k t).val.val
  have eq(t:ℝ):coordinateToEuclidean (s.position (γ t))=((k t).val.val:E3):=
    congrArg Subtype.val (e.apply_symm_apply _)
  have emb:IsClosedEmbedding ((coordinateToEuclidean ∘ s.position) ∘ γ):=by
    simpa only [Function.comp_def,eq] using ce
  exact ⟨γ,(xe.of_comp_iff).mp emb,fun t=>⟨by change inner ℝ (coordinateToEuclidean (s.position (γ t))) m=c;rw [eq];exact (k t).val.property,by rw [eq];exact far _ (k t).property⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.arbitrarily_distant_whole_original_level_lines_trap_a_whole_strict_sign_component_away_from_every_compact_material_core
#print axioms TwoAxisHelicoid.Paper.every_nonfillable_original_end_has_a_whole_strict_positive_or_negative_height_component_missing_every_prescribed_compact_core_at_every_generic_physical_level
