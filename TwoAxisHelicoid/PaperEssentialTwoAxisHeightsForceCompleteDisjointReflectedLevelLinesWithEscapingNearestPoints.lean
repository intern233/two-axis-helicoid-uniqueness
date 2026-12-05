import TwoAxisHelicoid.PaperEssentialTwoAxisHeightsHaveInfinitelyManyExchangedProperPhysicalLinesInEachGenericHighPlane
import TwoAxisHelicoid.PaperAllButFinitelyManyWholePhysicalSectionComponentsAvoidEachPrescribedCompactCore
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Matrix
open scoped Topology Manifold ContDiff

/-- If the actual height coefficient were essential, every generic
high physical plane would contain entire closed embedded proper lines
arbitrarily far from the origin and disjoint from their actual vertical
half-turns. Every such line attains its minimum physical radius, which
can itself be made arbitrarily large. -/
theorem essential_two_axis_height_forces_whole_mutually_reflected_horizontal_lines_with_arbitrarily_distant_nearest_points
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(ax:x1Axis⊆M)(az:x3Axis⊆M):
    letI:=S
    ∀(E:PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M→
    let Y:=(fun x:M=>WithLp.ofLp (x:E3)) ∘ E.coord.symm
    (¬MeromorphicAt (fun z=>immersionComplexCoefficient Y z 2) 0)→
    ∃B:Set ℝ,B.Countable ∧ ∃D:ℝ,∀c:ℝ,D < |c|→c∉B→∀R:ℝ,∃(γ:ℝ→E3)(u:ℝ),
      IsClosedEmbedding γ ∧ IsProperMap γ ∧ (∀t:ℝ,γ t∈M ∧ (γ t) 2=c) ∧
      R<‖γ u‖ ∧ (∀t:ℝ,‖γ u‖≤‖γ t‖) ∧
      Disjoint (range γ) ((fun v:E3=>coordinateToEuclidean (halfTurnZ (WithLp.ofLp v))) '' range γ) ∧
      ∃q:{p:M|(p:E3) 2=c},range γ=(fun p:{x:M|(x:E3) 2=c}=>(p.val:E3)) '' connectedComponent q:=by
  let _:=S
  intro E he Y essential
  obtain ⟨B,count,D,pairs⟩:=every_generic_high_plane_of_an_essential_two_axis_height_contains_infinitely_many_exchanged_proper_lines raw normal hS ax az E he essential
  have closedM:IsClosed M:=by
    obtain ⟨s,hs⟩:=raw
    exact hs ▸ (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isClosed_range
  refine ⟨B,count,D,?_⟩
  intro c high cb R
  let L:={x:M|(x:E3) 2=c}
  obtain ⟨a,g,_,act,_,many,lines,switch⟩:=pairs c high cb
  let X:=fun x:L=>(x.val:E3)
  have cl:IsClosed L:=isClosed_singleton.preimage ((_root_.PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)
  have embed:IsClosedEmbedding X:=closedM.isClosedEmbedding_subtypeVal.comp cl.isClosedEmbedding_subtypeVal
  let A:=max R ‖X a‖
  let K:=X ⁻¹' closedBall (0:E3) A
  have compact:IsCompact K:=embed.isProperMap.isCompact_preimage (isCompact_closedBall _ _)
  have escape:=infinitely_many_whole_open_components_avoid_each_prescribed_compact_set
    (each_actual_horizontal_plane_of_the_original_surface_has_open_connected_components raw c) many K compact
  obtain ⟨C,⟨q,rfl⟩,sep⟩:=escape.nonempty
  have far(z:L)(member:z∈connectedComponent q):A<‖X z‖:=lt_of_not_ge (fun bd=>Set.disjoint_left.mp sep member (mem_closedBall_zero_iff.mpr bd))
  have different:g q∉connectedComponent q:=fun same=>(far a ((switch q).mp same)).not_ge (le_max_right _ _)
  obtain ⟨e,emb,proper⟩:=lines q
  let γ:=fun t:ℝ=>X (e t).val
  let T:=γ ⁻¹' closedBall (0:E3) ‖γ 0‖
  have ct:IsCompact T:=proper.isCompact_preimage (isCompact_closedBall _ _)
  have zT:(0:ℝ)∈T:=mem_closedBall_zero_iff.mpr le_rfl
  obtain ⟨u,ut,smallest⟩:=ct.exists_isMinOn ⟨0,zT⟩ emb.continuous.norm.continuousOn
  refine ⟨γ,u,emb,proper,fun t=>⟨(e t).val.val.property,(e t).val.property⟩,
    (le_max_left _ _).trans_lt (far _ (e u).property),?_,?_,?_⟩
  · intro t
    by_cases tt:t∈T
    · exact smallest tt
    · have outside:‖γ 0‖<‖γ t‖:=lt_of_not_ge (fun hh=>tt (mem_closedBall_zero_iff.mpr hh))
      exact (mem_closedBall_zero_iff.mp ut).trans outside.le
  · apply Set.disjoint_left.mpr
    rintro _ ⟨t,rfl⟩ ⟨_,⟨w,rfl⟩,same⟩
    have ident:g (e w).val=(e t).val:=by
      apply Subtype.ext
      apply Subtype.ext
      apply WithLp.ofLp_injective 2
      exact (act (e w).val).trans (congrArg WithLp.ofLp same)
    have other:=g.continuous.mapsTo_connectedComponent q (e w).property
    rw [ident] at other
    have eq:connectedComponent (g q)=connectedComponent q:=(connectedComponent_eq other).trans (connectedComponent_eq (e t).property).symm
    exact different (eq ▸ mem_connectedComponent)
  · refine ⟨q,?_⟩
    ext x
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨(e t).val,(e t).property,rfl⟩
    · rintro ⟨y,member,rfl⟩
      obtain ⟨t,et⟩:=e.surjective ⟨y,member⟩
      exact ⟨t,congrArg (fun p:connectedComponent q=>X p.val) et⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.essential_two_axis_height_forces_whole_mutually_reflected_horizontal_lines_with_arbitrarily_distant_nearest_points
