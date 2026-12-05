import TwoAxisHelicoid.PaperTheActualAnalyticDisksOnAPointedGeodesicPlaneHaveIdenticalSpatialGermsAtEveryRepeatedValue
import TwoAxisHelicoid.ProperLocalCover
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- For a proper parametrization, equality of the physical germs at all coincident parameters
makes every chart open in the entire spatial image. -/
theorem corestriction_of_a_proper_map_with_equal_germs_at_coincident_values_is_open
    {E X:Type*}[TopologicalSpace E][TopologicalSpace X](F:E→X)(proper:IsProperMap F)
    (germs:∀u v,F u=F v→map F (𝓝 u)=map F (𝓝 v)):
    IsOpenMap (fun u=>(⟨F u,mem_range_self u⟩:range F)):=by
  let f:=fun u=>(⟨F u,mem_range_self u⟩:range F)
  intro O op
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨u,hu,rfl⟩
  let V:=F '' O
  let D:=(interior (F ⁻¹' V))ᶜ
  have closed:IsClosed (F '' D):=proper.isClosedMap _ isOpen_interior.isClosed_compl
  have outside:F u∉F '' D:=by
    rintro ⟨w,hw,eq⟩
    apply hw
    apply mem_interior_iff_mem_nhds.mpr
    have inside:V∈map F (𝓝 u):=image_mem_map (op.mem_nhds hu)
    change V∈map F (𝓝 w)
    rw [←germs u w eq.symm];exact inside
  have nbh:Subtype.val ⁻¹' (F '' D)ᶜ∈𝓝 (f u):=continuous_subtype_val.continuousAt.preimage_mem_nhds (closed.isOpen_compl.mem_nhds outside)
  apply Filter.mem_of_superset nbh
  intro y hy
  obtain ⟨w,hw⟩:=y.2
  have inn:w∈interior (F ⁻¹' V):=by
    by_contra no
    exact hy ⟨w,no,hw⟩
  obtain ⟨v,vo,eq⟩:=interior_subset inn
  exact ⟨v,vo,Subtype.ext (eq.trans hw)⟩

/-- The geodesic plane covers its entire spatial support by a proper local homeomorphism.
Every spatial fiber is finite. Actual minimal sheet germs provide both local injectivity
and compatibility wherever distinct parameters have the same spatial value. -/
theorem CenteredOriginalPlaneCharts.proper_covering_of_whole_range {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}
    {l:Ultrafilter ℕ}{F:ℂ→E3}(A:CenteredOriginalPlaneCharts s q b l F)(bp:∀i,0<b i)(proper:IsProperMap F):
    let f:=fun u=>(⟨F u,mem_range_self u⟩:range F)
    IsProperMap f ∧ IsLocalHomeomorph f ∧ IsCoveringMap f ∧ ∀y:range F,(f ⁻¹' {y}).Finite:=by
  intro f
  have fc:Continuous f:=proper.continuous.subtype_mk _
  have pr:IsProperMap f:=isProperMap_of_comp_of_t2 fc continuous_subtype_val proper
  have op:IsOpenMap f:=corestriction_of_a_proper_map_with_equal_germs_at_coincident_values_is_open F proper (fun _ _ eq=>A.equal_spatial_germs bp eq)
  have loc:IsLocalHomeomorph f:=by
    apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
    intro u
    let g:=A.parameter u
    let O:=range g
    have oo:IsOpen O:=(A.open_embedding u).isOpen_range
    have inside:u∈O:=⟨_,A.center u⟩
    have inj:InjOn f O:=by
      rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ eq
      have same:F (g x)=F (g y):=congrArg Subtype.val eq
      rw [A.factor,A.factor] at same
      have xy:x=y:=Subtype.ext (A.injective u x.2 y.2 (surfaceCartesianEquiv.symm.injective same))
      rw [xy]
    refine ⟨O,oo.mem_nhds inside,IsOpenEmbedding.of_continuous_injective_isOpenMap (fc.comp continuous_subtype_val) ?_ (op.comp oo.isOpenEmbedding_subtypeVal.isOpenMap)⟩
    exact fun x y eq=>Subtype.ext (inj x.2 y.2 eq)
  exact ⟨pr,loc,proper_local_homeomorph_isCoveringMap pr loc,proper_local_homeomorph_finite_fibers pr loc⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.corestriction_of_a_proper_map_with_equal_germs_at_coincident_values_is_open
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalPlaneCharts.proper_covering_of_whole_range
