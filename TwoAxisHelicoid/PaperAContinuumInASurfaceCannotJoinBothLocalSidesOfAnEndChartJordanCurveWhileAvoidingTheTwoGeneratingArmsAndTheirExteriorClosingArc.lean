import TwoAxisHelicoid.ParamDiskCrosscutCountingArcs
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology

/-- A Jordan curve constructed from two end-chart arms and a remote closing arc
separates even detours allowed to pass through the entire compact surface. -/
theorem no_preconnected_material_detour_in_the_whole_surface_can_cover_both_local_sides_of_two_transverse_end_chart_arms_closed_by_an_exterior_arc
    {M:Type*}[TopologicalSpace M][T2Space M]{k:ℂ→M}(emb:IsOpenEmbedding k)
    {A B P:Set ℂ}{o a b:ℂ}(left:param_disk_cross_arc A o a)(right:param_disk_cross_arc B o b)
    (meet:∀z∈A,z∈B→z=o)(arc:param_disk_cross_arc P a b)(away:o∉P)
    (bounded:(A∪B)∪P⊆closedBall (0:ℂ) 1)
    {T:Set M}(con:IsPreconnected T)(off:Disjoint T (k '' ((A∪B)∪P)))
    (sides:∀ᶠ z in 𝓝 o,z∉A∪B→k z∈T):False := by
  obtain ⟨C,jordan,onC,sub,W,wn,same⟩:=param_disk_cross_loop_of_arms left right meet arc away
  let I:=param_disk_minp_inside C
  let O:=param_disk_minp_outside C
  have op:IsOpen I:=param_disk_minp_inside_isOpen jordan
  have closed:IsClosed (k '' closure I):=((isCompact_closedBall (0:ℂ) 1).of_isClosed_subset isClosed_closure (param_disk_minp_closure_inside_subset (sub.trans bounded))).image emb.continuous |>.isClosed
  have parts{z:ℂ}(hz:z∈closure I):z∈C ∨ z∈I:=by
    by_cases inside:z∈I
    · exact Or.inr inside
    · left
      rw [←param_disk_minp_frontier_inside jordan]
      exact ⟨hz,fun h=>inside (interior_subset h)⟩
  have outside{z:ℂ}(zo:z∈O):k z∉k '' closure I:=by
    rintro ⟨w,hw,eq⟩
    have h: w=z:=emb.injective eq
    subst w
    rcases parts hw with ca|inside
    · exact param_disk_minp_outside_not_mem zo ca
    · exact disjoint_left.mp (param_disk_minp_disjoint_inside_outside C) inside zo
  have cov:T⊆k '' I ∪ (k '' closure I)ᶜ:=by
    intro x xt
    by_cases closedx:x∈k '' closure I
    · obtain ⟨z,zc,rfl⟩:=closedx
      rcases parts zc with edge|inside
      · exact (disjoint_left.mp off xt (mem_image_of_mem _ (sub edge))).elim
      · exact Or.inl (mem_image_of_mem _ inside)
    · exact Or.inr closedx
  have both:∀ᶠ z in 𝓝 o,z∉C→k z∈T:=by
    filter_upwards [wn,sides] with z wz e mis
    exact e (fun zb=>mis ((same z wz).mpr zb))
  obtain ⟨i,goodI,iI⟩:=mem_closure_iff_nhds.mp (frontier_subset_closure (show o∈frontier I by rw [param_disk_minp_frontier_inside jordan];exact onC)) _ both
  obtain ⟨u,goodO,uO⟩:=mem_closure_iff_nhds.mp (frontier_subset_closure (show o∈frontier O by rw [param_disk_minp_frontier_outside jordan];exact onC)) _ both
  have either:=con.subset_or_subset (emb.isOpenMap _ op) closed.isOpen_compl
    (disjoint_left.mpr fun _ inside no=>no (image_mono subset_closure inside)) cov
  rcases either with all|all
  · exact outside uO (image_mono subset_closure (all (goodO (param_disk_minp_outside_not_mem uO))))
  · exact all (goodI (param_disk_minp_inside_not_mem iI)) (mem_image_of_mem _ (subset_closure iI))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_preconnected_material_detour_in_the_whole_surface_can_cover_both_local_sides_of_two_transverse_end_chart_arms_closed_by_an_exterior_arc
