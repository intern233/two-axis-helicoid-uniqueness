import TwoAxisHelicoid.PaperTheActualAnalyticDisksOnAPointedGeodesicPlaneHaveIdenticalSpatialGermsAtEveryRepeatedValue
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff
/-- On a single common original filter a connected piece cannot exit a true
disk without meeting its physical rim.  No global limit atlas is used. -/
theorem CenteredOriginalLimitDisk.reaches_a_whole_preconnected_piece_of_a_second_disk_if_its_compact_rim_is_disjoint
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(bp:∀i,0<b i)
    (G Q:CenteredOriginalLimitDisk s q b l){d:ℝ}(dp:0<d)(ds:d<G.radius)
    {V:Set ℂ}(conn:IsPreconnected V)(sub:V⊆ball (0:ℂ) Q.radius)
    {v₀:ℂ}(has:v₀∈V)(at0:Q.position v₀=G.position 0)
    (rim:∀z∈sphere (0:ℂ) d,∀v∈V,G.position z≠Q.position v):
    ∀v∈V,∃z∈ball (0:ℂ) d,G.position z=Q.position v := by
  let F:Set V:=(fun u:V=>Q.position u) ⁻¹' (G.position '' closedBall (0:ℂ) d)
  have cont:Continuous (fun u:V=>Q.position u):=continuousOn_iff_continuous_domRestrict.mp
    (fun u hu=>(Q.analytic u (sub hu)).continuousAt.continuousWithinAt)
  have cg:ContinuousOn G.position (closedBall (0:ℂ) d):=
    fun z hz=>(G.analytic z (closedBall_subset_ball ds hz)).continuousAt.continuousWithinAt
  have cls:IsClosed F:=((isCompact_closedBall (0:ℂ) d).image_of_continuousOn cg).isClosed.preimage cont
  have inner(u:V)(inc:u∈F):∃z∈ball (0:ℂ) d,G.position z=Q.position u:=by
    obtain ⟨z,zc,eq⟩:=inc
    by_cases zi:z∈ball (0:ℂ) d
    · exact ⟨z,zi,eq⟩
    · exact False.elim (rim z (mem_sphere.mpr (le_antisymm (mem_closedBall.mp zc) (not_lt.mp zi))) u u.property eq)
  have op:IsOpen F:=by
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    obtain ⟨z,zi,eq⟩:=inner u hu
    have shared:=G.equal_spatial_germs bp Q (ball_subset_ball ds.le zi) (sub u.property) eq
    have im:G.position '' closedBall (0:ℂ) d∈map G.position (𝓝 z):=by
      change G.position ⁻¹' (G.position '' closedBall (0:ℂ) d)∈𝓝 z
      exact Filter.mem_of_superset (isOpen_ball.mem_nhds zi) (fun w hw=>⟨w,ball_subset_closedBall hw,rfl⟩)
    rw [shared] at im
    exact continuous_subtype_val.continuousAt.tendsto im
  let _:PreconnectedSpace V:=isPreconnected_iff_preconnectedSpace.mp conn
  have inF:(⟨v₀,has⟩:V)∈F:=⟨0,mem_closedBall_self dp.le,at0.symm⟩
  have full:F=univ:=(show IsClopen F from ⟨cls,op⟩).eq_univ ⟨_,inF⟩
  intro v hv
  exact inner ⟨v,hv⟩ (full ▸ mem_univ _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalLimitDisk.reaches_a_whole_preconnected_piece_of_a_second_disk_if_its_compact_rim_is_disjoint
