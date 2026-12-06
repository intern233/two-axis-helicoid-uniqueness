import TwoAxisHelicoid.PaperAWholeProperRegularHeightLineInATopologicalEndDiskBoundsATrueStrictHeightPhaseAvoidingTheEntireChosenCompactOriginalCore
import TwoAxisHelicoid.OnePointComplexInversion
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric TopologicalSpace
open scoped Topology OnePoint

theorem the_one_point_compactified_complex_height_plane_has_a_true_open_disk_about_infinity_avoiding_every_prescribed_closed_ball
    (B:ℝ):∃V:Set (OnePoint ℂ),IsOpen V ∧ ∞∈V ∧ (∀p:ℂ,(p:OnePoint ℂ)∈V→B<‖p‖) ∧ Nonempty (V≃ₜcomplexUnitDisk):=by
  let g:=OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph (OnePoint.some:ℂ→OnePoint ℂ)
  let e:=onePointComplexInversion.toOpenPartialHomeomorph.trans g.symm
  have vi:(∞:OnePoint ℂ)∈e.source:=by
    refine ⟨mem_univ _,?_⟩
    change onePointComplexInversion (∞:OnePoint ℂ)∈g.target
    rw [show onePointComplexInversion (∞:OnePoint ℂ)=((0:ℂ):OnePoint ℂ) from rfl]
    exact g.map_source (show (0:ℂ)∈g.source by simp [g])
  let A:=(OnePoint.some '' closedBall (0:ℂ) B)ᶜ
  have op:IsOpen A:=((isCompact_closedBall (0:ℂ) B).image OnePoint.continuous_coe).isClosed.isOpen_compl
  have ia:(∞:OnePoint ℂ)∈A:=by rintro ⟨p,_,eq⟩;exact OnePoint.coe_ne_infty p eq
  obtain ⟨V,H,vo,vin,sub,_⟩:=centered_euclidean_chart_neighborhood (e.restr A) (show (∞:OnePoint ℂ)∈(e.restr A).source by rw [e.restr_source' A op];exact ⟨vi,ia⟩)
  refine ⟨V,vo,vin,?_,⟨H.symm.trans (Homeomorph.unitBall (E:=ℂ))⟩⟩
  intro w wv
  have vw:=sub wv
  rw [e.restr_source' A op] at vw
  exact lt_of_not_ge fun low=>vw.2 ⟨w,mem_closedBall_zero_iff.mpr low,rfl⟩

theorem arbitrarily_far_whole_proper_real_level_lines_in_the_complex_height_plane_produce_entire_strict_sign_components_beyond_every_radius
    (h:ℂ→ℝ)(c:ℝ)(thin:¬(interior {w:ℂ|h w=c}).Nonempty)
    (lines:∀D:ℝ,∃γ:ℝ→ℂ,IsClosedEmbedding γ ∧ ∀t,h (γ t)=c ∧ D<‖γ t‖)
    (B:ℝ):∃p:ℂ,(c<h p ∧ ∀q∈connectedComponentIn {w|c<h w} p,B<‖q‖) ∨
      (h p<c ∧ ∀q∈connectedComponentIn {w|h w<c} p,B<‖q‖):=by
  obtain ⟨V,vo,vi,off,⟨disk⟩⟩:=the_one_point_compactified_complex_height_plane_has_a_true_open_disk_about_infinity_avoiding_every_prescribed_closed_ball B
  have core:IsCompact ((OnePoint.some:ℂ→OnePoint ℂ) ⁻¹' V)ᶜ:=((OnePoint.isOpen_iff_of_mem' vi).mp vo).1
  obtain ⟨D,bd⟩:=core.exists_bound_of_continuousOn (f:=id) continuous_id.continuousOn
  obtain ⟨γ,em,marks⟩:=lines D
  have room(t:ℝ):(γ t:OnePoint ℂ)∈V:=by
    by_contra miss
    exact (marks t).2.not_ge (bd _ miss)
  obtain ⟨p,pos|neg⟩:=a_true_proper_level_line_wholly_inside_a_topological_disk_at_infinity_traps_a_whole_strict_positive_or_negative_component_in_that_disk h thin vo vi disk γ em (fun t=>(marks t).1) room
  · exact ⟨p,Or.inl ⟨pos.1,fun q mem=>off q (pos.2 mem)⟩⟩
  · exact ⟨p,Or.inr ⟨neg.1,fun q mem=>off q (neg.2 mem)⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.arbitrarily_far_whole_proper_real_level_lines_in_the_complex_height_plane_produce_entire_strict_sign_components_beyond_every_radius
