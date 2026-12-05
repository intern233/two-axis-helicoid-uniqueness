import TwoAxisHelicoid.PaperAllScalingFiltersSeeDivergingCountsOfDifferentHorizontalLinesAtOneEquatorialDirection
import TwoAxisHelicoid.PaperAnEssentialActualHeightDifferentialHasInfinitelyManyGlobalComponentsInEveryGenericHighPhysicalPlane
import TwoAxisHelicoid.PaperAllButFinitelyManyWholePhysicalSectionComponentsAvoidEachPrescribedCompactCore
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology Manifold ContDiff

/-- For any actual embedded minimal punctured torus, essentiality of
its true height coefficient on a filled end forces one equatorial
point of unbounded multiplicity of distinct physical level components
on *each* prescribed blowdown filter and each generic high plane. -/
theorem an_essential_actual_height_has_a_single_equatorial_point_of_unbounded_distinct_component_count_on_every_original_blowdown
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S):
    letI:=S
    ∀(E:PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M→
    let Y:=(fun x:M=>WithLp.ofLp (x:E3)) ∘ E.coord.symm
    (¬MeromorphicAt (fun z=>immersionComplexCoefficient Y z 2) 0)→
    ∃B:Set ℝ,B.Countable ∧ ∃D:ℝ,∀c:ℝ,D < |c|→c∉B→
    let L:={p:M|(p:E3) 2=c}
    ∀(a:ℕ→ℝ), (∀i,0<a i)→Tendsto a atTop (𝓝 0)→∀l:Ultrafilter ℕ,(l:Filter ℕ)≤atTop→
    ∃x:E3,‖x‖=1 ∧ x 2=0 ∧ ∀U∈𝓝 x,
    Tendsto (fun i=>(connectedComponent '' {p:L|‖(p.val:E3)‖=(a i)⁻¹ ∧ a i • (p.val:E3)∈U}).ncard) (l:Filter ℕ) atTop:=by
  let _:=S
  intro E he Y essential
  obtain ⟨B,bct,D,many⟩:=an_essential_actual_height_differential_forces_infinitely_many_global_components_in_every_generic_high_physical_plane raw normal hS E he essential
  obtain ⟨C,cct,F,lines⟩:=the_whole_component_of_each_actual_generic_high_horizontal_plane_section_is_a_properly_embedded_real_line raw
  have closedM:IsClosed M:=by
    obtain ⟨s,eq⟩:=raw
    exact eq ▸ (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isClosed_range
  refine ⟨B∪C,bct.union cct,max D F,?_⟩
  intro c high cb L a ap shr l finer
  let X:=fun p:L=>(p.val:E3)
  have cl:IsClosed L:=isClosed_singleton.preimage ((_root_.PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)
  have pr:IsProperMap X:=(closedM.isClosedEmbedding_subtypeVal.comp cl.isClosedEmbedding_subtypeVal).isProperMap
  have positiveLimit:Tendsto a (l:Filter ℕ) (𝓝[>] (0:ℝ)):=tendsto_nhdsWithin_iff.mpr ⟨shr.mono_left finer,.of_forall ap⟩
  have bound:=infinitely_many_proper_lines_in_one_real_horizontal_section_concentrate_at_a_single_equatorial_direction_at_every_prescribed_scale X pr
    (each_actual_horizontal_plane_of_the_original_surface_has_open_connected_components raw c)
    (many c ((le_max_left D F).trans_lt high) (fun h=>cb (Or.inl h)))
    (fun p=>by obtain ⟨e,_,proper⟩:=lines c ((le_max_right D F).trans_lt high) (fun h=>cb (Or.inr h)) p; exact ⟨e,proper⟩)
    c (fun p=>p.property) l (fun i=>(a i)⁻¹) (fun i=>inv_pos.mpr (ap i)) (tendsto_inv_nhdsGT_zero.comp positiveLimit)
  simpa only [inv_inv] using bound
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_essential_actual_height_has_a_single_equatorial_point_of_unbounded_distinct_component_count_on_every_original_blowdown
