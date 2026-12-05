import TwoAxisHelicoid.PaperDivergingWholePlaneComponentCountsConcentrateAtOnePointOfThePrescribedEquatorOnEveryScalingFilter
import TwoAxisHelicoid.PaperAllButFinitelyManyWholePhysicalSectionComponentsAvoidEachPrescribedCompactCore
import TwoAxisHelicoid.PaperAllHighCartesianSectionsOfTheOriginalSurfaceAreProperAndHaveNoCompactComponents
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- In each prescribed direction, all physical section components are
open in their actual plane section. Above the height of a compact core,
every one is noncompact. -/
theorem the_whole_sections_in_each_physical_direction_have_open_components_and_no_high_compact_components
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(m:E3)(unit:‖m‖=1):
    ∃D:ℝ,∀c:ℝ,let L:={p:M|inner ℝ (p:E3) m=c}
      IsProperMap (fun p:L=>(p.val:E3)) ∧ (∀p:L,IsOpen (connectedComponent p)) ∧
      (D < |c| → ∀p:L,¬IsCompact (connectedComponent p)):=by
  let X:=coordinateToEuclidean ∘ s.position
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:s.carrier≃ₜM:=emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  obtain ⟨O,slot⟩:=exists_isometry_with_prescribed_third_coordinate m unit
  let F:HelicoidSpatialFrame:=⟨paperRotationCoordinates O,paperRotationCoordinates_inner O,0⟩
  let h(q:s.carrier):=F.homeo (s.position q) 2
  have same(q:s.carrier):h q=inner ℝ (j q:E3) m:=by
    change (0+paperRotationCoordinates O (s.position q)) 2=_
    rw [zero_add];exact slot (X q)
  have hc:Continuous h:=(continuous_apply 2).comp (F.homeo.continuous.comp s.closedEmbedding.continuous)
  obtain ⟨K,ck,core⟩:=s.compact_core_meets_all_compact_height_components
  obtain ⟨D,bd⟩:=ck.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨D,?_⟩
  intro c L
  let T:=h ⁻¹' {c}
  let e:T≃ₜL:=j.subtype (fun q=>by change h q=c ↔ inner ℝ (j q:E3) m=c;rw [same])
  have cm:IsClosed M:=hs ▸ emb.isClosed_range
  have cl:IsClosed L:=isClosed_singleton.preimage (continuous_subtype_val.inner continuous_const)
  have agree(p:L):e.symm '' connectedComponent p=connectedComponent (e.symm p):=by
    apply (e.symm.continuous.image_connectedComponent_subset p).antisymm
    intro q hq
    have eq:=e.continuous.mapsTo_connectedComponent (e.symm p) hq
    exact ⟨e q,by simpa only [e.apply_symm_apply] using eq,e.symm_apply_apply _⟩
  refine ⟨(cm.isClosedEmbedding_subtypeVal.comp cl.isClosedEmbedding_subtypeVal).isProperMap,?_,?_⟩
  · intro p
    have op:=s.all_height_components_open F c (e.symm p)
    rwa [←agree,e.symm.isOpen_image] at op
  · intro high p cp
    obtain ⟨q,_,qK⟩:=core F c (e.symm p) (agree p ▸ cp.image e.symm.continuous)
    have bound:=bd q.val qK
    rw [show h q.val=c from q.property,Real.norm_eq_abs] at bound
    exact high.not_ge bound

/-- Every scaling filter for a nonfillable end sees divergent whole
component counts in every neighborhood of some point of each prescribed
equator. This holds at every real height outside a countable set, also
when the plane meets the compact core of the original surface. -/
theorem each_direction_of_a_nonfillable_original_end_has_diverging_whole_plane_component_counts_on_its_own_equator_at_each_blowdown
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (m:E3)(unit:‖m‖=1):
    ∃E:Set ℝ,E.Countable ∧ ∀c∉E,let L:={p:M|inner ℝ (p:E3) m=c}
      ∀(a:ℕ→ℝ),(∀n,0<a n)→Tendsto a atTop (𝓝 0)→∀l:Ultrafilter ℕ,(l:Filter ℕ)≤atTop→
      ∃x:E3,‖x‖=1 ∧ inner ℝ x m=0 ∧ ∀U∈𝓝 x,
        Tendsto (fun i=>(connectedComponent '' {p:L|‖(p.val:E3)‖=(a i)⁻¹ ∧ a i • (p.val:E3)∈U}).ncard) (l:Filter ℕ) atTop:=by
  let _:=S
  obtain ⟨_,r,_,t,_,rp,rt,_,_,_,_,_,_,_,all⟩:=
    every_nonfillable_original_surface_has_infinitely_many_whole_proper_plane_lines_through_each_ideal_window_at_each_regular_height
      s hs normal hS no
  obtain ⟨E,count,each⟩:=all m unit
  obtain ⟨_,physical⟩:=the_whole_sections_in_each_physical_direction_have_open_components_and_no_high_compact_components s hs m unit
  refine ⟨E,count,?_⟩
  intro c ce L a positive shrink l finer
  obtain ⟨G,_,dense,marked⟩:=each c ce
  obtain ⟨y,gy⟩:=dense.nonempty
  have ru:‖(r:ℂ)‖=r:=by rw [norm_real,Real.norm_eq_abs,abs_of_pos rp]
  let X(p:L):E3:=p.val.val
  have many:{C:Set L|∃p:L,C=connectedComponent p ∧ ∃k:ℝ≃ₜC,IsProperMap (fun a=>X (k a).val)}.Infinite:=by
    apply (marked y gy (r:ℂ) ru univ univ_mem t rt 0).mono
    rintro C ⟨p,_,_,_,_,_,same,_,k,_,proper⟩
    exact ⟨p,same,k,proper⟩
  let H:=innerSL ℝ m
  have lev(p:L):H (X p)=c:= (real_inner_comm _ _).trans p.property
  have tend:Tendsto a (l:Filter ℕ) (𝓝[>] (0:ℝ)):=tendsto_nhdsWithin_iff.mpr ⟨shrink.mono_left finer,.of_forall positive⟩
  obtain ⟨x,xs,height,focus⟩:=diverging_counts_of_whole_plane_components_concentrate_on_their_equator_on_each_scaling_ultrafilter
    X (physical c).1 (physical c).2.1 (an_infinite_family_of_whole_proper_plane_lines_forces_diverging_exact_sphere_component_counts X many)
    H c lev l (fun i=>(a i)⁻¹) (fun i=>inv_pos.mpr (positive i)) (tendsto_inv_nhdsGT_zero.comp tend)
  refine ⟨x,xs,(real_inner_comm _ _).trans height,?_⟩
  simpa only [inv_inv] using focus
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_whole_sections_in_each_physical_direction_have_open_components_and_no_high_compact_components
#print axioms TwoAxisHelicoid.Paper.each_direction_of_a_nonfillable_original_end_has_diverging_whole_plane_component_counts_on_its_own_equator_at_each_blowdown

