import TwoAxisHelicoid.PaperProperLinesInAnExteriorComplexLevelYieldAWholeStrictSignComponentArbitrarilyFarOutInThePhysicalHeightPlane
import TwoAxisHelicoid.PaperAtEverySufficientlyHighGenericRealLevelOfAnEssentialIsolatedHolomorphicSingularityEntireClosedEmbeddedLevelLinesEscapeBeyondEveryInvertedRadius
import Mathlib.Topology.Algebra.Module.Cardinality
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology

theorem a_whole_strict_positive_component_far_from_the_uncontrolled_core_of_a_continuous_exterior_height_gives_a_nonempty_open_phase_with_exact_zero_boundary_gap
    (h:ℂ→ℝ)(c R T:ℝ)(ch:ContinuousOn h {w|R<‖w‖})
    (p:ℂ)(hp:c<h p)(far:∀w∈connectedComponentIn {q|c<h q} p,max R T+1<‖w‖):
    ∃U:Set ℂ,IsOpen U ∧ U.Nonempty ∧ (∀w∈closure U,T<‖w‖) ∧
      (∀w∈frontier U,h w=c) ∧ ∀w∈U,c<h w:=by
  let V:={w:ℂ|R<‖w‖}
  let A:=V∩h ⁻¹' Ioi c
  have vo:IsOpen V:=isOpen_lt continuous_const continuous_norm
  have ao:IsOpen A:=ch.isOpen_inter_preimage vo isOpen_Ioi
  have bR:R < max R T+1:=by linarith only [le_max_left R T]
  have bT:T < max R T+1:=by linarith only [le_max_right R T]
  have pa:p∈A:=⟨bR.trans (far _ (mem_connectedComponentIn hp)),hp⟩
  let U:=connectedComponentIn A p
  have uo:IsOpen U:=ao.connectedComponentIn
  have into:U⊆connectedComponentIn {q|c<h q} p:=connectedComponentIn_mono p (fun _ hq=>hq.2)
  have high:closure U⊆{w:ℂ|max R T+1≤‖w‖}:=closure_minimal (fun w hw=>(far w (into hw)).le) (isClosed_le continuous_const continuous_norm)
  refine ⟨U,uo,⟨p,mem_connectedComponentIn pa⟩,fun w near=>bT.trans_le (high near),?_,fun _ hq=>(connectedComponentIn_subset _ _ hq).2⟩
  intro w edge
  have wc:=frontier_subset_closure edge
  have wv:w∈V:=bR.trans_le (high wc)
  have wu:w∉U:=by simpa only [uo.interior_eq] using edge.2
  rcases lt_trichotomy (h w) c with lt|eq|gt
  · obtain ⟨z,lo,zu⟩:=mem_closure_iff_nhds.mp wc _ ((ch.continuousAt (vo.mem_nhds wv)).eventually_lt continuousAt_const lt)
    have rz:h z<c:=lo
    have lz:c<h z:=(connectedComponentIn_subset _ _ zu).2
    exact (lt_asymm rz lz).elim
  · exact eq
  · have wa:w∈A:=⟨wv,gt⟩
    obtain ⟨z,zw,zp⟩:=mem_closure_iff_nhds.mp wc _ (connectedComponentIn_mem_nhds (ao.mem_nhds wa))
    apply (wu ?_).elim
    change w∈connectedComponentIn A p
    rw [connectedComponentIn_eq zp,←connectedComponentIn_eq zw]
    exact mem_connectedComponentIn wa

theorem an_essential_holomorphic_singularity_at_infinity_forces_nonempty_open_strict_real_phases_wholly_outside_every_chosen_height_disk_with_one_common_high_regular_boundary_value
    (J:ℂ→ℂ){R:ℝ}(aj:AnalyticOnNhd ℂ J {w|R<‖w‖})
    (essential:¬MeromorphicAt (fun z:ℂ=>J z⁻¹) 0):
    ∃A>0,∃B:Set ℝ,B.Countable ∧ ∀c>A,c∉B→∀T:ℝ,∃U:Set ℂ,IsOpen U ∧ U.Nonempty ∧
      (∀w∈closure U,T<‖w‖) ∧ (∀w∈frontier U,(J w).re=c) ∧
      ((∀w∈U,c<(J w).re) ∨ (∀w∈U,(J w).re<c)):=by
  let b:=max R 1
  have bp:0<b:=zero_lt_one.trans_le (le_max_right ..)
  let F:=fun z:ℂ=>J z⁻¹
  have hol:AnalyticOnNhd ℂ F {z:ℂ|0<‖z‖ ∧ ‖z‖<b⁻¹}:=by
    intro z hz
    have elig:R<‖z⁻¹‖:=by rw [norm_inv];exact (le_max_left R 1).trans_lt ((lt_inv_comm₀ bp hz.1).mpr hz.2)
    exact (aj _ elig).comp (analyticAt_id.inv (norm_pos_iff.mp hz.1))
  obtain ⟨A,ap,E,ec,force⟩:=for_every_essential_holomorphic_puncture_each_generic_sufficiently_high_real_level_has_whole_proper_lines_beyond_every_prescribed_inverted_radius (inv_pos.mpr bp) F essential hol
  let h:=fun w:ℂ=>(J w).re
  let D:={c:ℝ|(interior {w:ℂ|h w=c}).Nonempty}
  have dc:D.Countable:=only_countably_many_real_levels_of_any_function_on_a_separable_material_space_can_contain_a_nonempty_open_set h
  have ch:ContinuousOn h {w:ℂ|R<‖w‖}:=continuous_re.comp_continuousOn aj.continuousOn
  refine ⟨A,ap,E∪D,ec.union dc,?_⟩
  intro c large good T
  have lines(B:ℝ):∃γ:ℝ→ℂ,IsClosedEmbedding γ ∧ ∀t,h (γ t)=c ∧ B<‖γ t‖:=by
    simpa only [F,h,inv_inv] using force c large (fun yes=>good (Or.inl yes)) B
  obtain ⟨p,pos|neg⟩:=arbitrarily_far_whole_proper_real_level_lines_in_the_complex_height_plane_produce_entire_strict_sign_components_beyond_every_radius h c (fun yes=>good (Or.inr yes)) lines (max R T+1)
  · obtain ⟨U,op,ne,far,rim,sgn⟩:=a_whole_strict_positive_component_far_from_the_uncontrolled_core_of_a_continuous_exterior_height_gives_a_nonempty_open_phase_with_exact_zero_boundary_gap h c R T ch p pos.1 pos.2
    exact ⟨U,op,ne,far,rim,Or.inl sgn⟩
  · have far:∀w∈connectedComponentIn {q:ℂ|-c < -h q} p,max R T+1<‖w‖:=by simpa only [neg_lt_neg_iff] using neg.2
    obtain ⟨U,op,ne,out,rim,sgn⟩:=a_whole_strict_positive_component_far_from_the_uncontrolled_core_of_a_continuous_exterior_height_gives_a_nonempty_open_phase_with_exact_zero_boundary_gap (fun w=>-h w) (-c) R T ch.neg p (neg_lt_neg neg.1) far
    exact ⟨U,op,ne,out,fun w hw=>neg_injective (rim w hw),Or.inr (fun w hw=>neg_lt_neg_iff.mp (sgn w hw))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_essential_holomorphic_singularity_at_infinity_forces_nonempty_open_strict_real_phases_wholly_outside_every_chosen_height_disk_with_one_common_high_regular_boundary_value
