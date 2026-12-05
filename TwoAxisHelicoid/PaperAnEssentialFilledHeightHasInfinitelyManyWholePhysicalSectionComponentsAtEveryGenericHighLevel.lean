import TwoAxisHelicoid.PaperFiniteActualComponentSetsDescendThroughAnyContinuousSurjection
import TwoAxisHelicoid.PaperSingleAffineFiberDetectsPoleDegree
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology

/-- An essential singularity of a completed *actual* height produces
infinitely many connected components on every high physical level
outside one countable exceptional set. Components are counted in the
whole original surface; they cannot merge through its compact core. -/
theorem an_essential_filled_end_height_has_infinitely_many_actual_global_components_on_every_generic_high_plane
    {M:Type*}[TopologicalSpace M][T2Space M](E:PuncturedComplexEnd M)
    (h:M→ℝ)(ch:Continuous h)(F:ℂ→ℂ){t:ℝ}(tp:0<t)(small:t≤E.radius)
    (an:AnalyticOnNhd ℂ F {z:ℂ|0<‖z‖ ∧ ‖z‖<t})
    (value:∀z:ℂ,0<‖z‖→‖z‖<t→(F z).re=h (E.coord.symm z))
    (essential:¬MeromorphicAt F 0):
    ∃B:Set ℝ,B.Countable ∧ ∃D:ℝ,∀c:ℝ,D < |c|→c∉B→
      (range (connectedComponent : (h ⁻¹' {c})→Set (h ⁻¹' {c}))).Infinite:=by
  classical
  let Ω:Set ℂ:={z|0<‖z‖ ∧ ‖z‖<t}
  have memO:Ω∈𝓝[≠] (0:ℂ):=by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) tp)] with z nz hz
    exact ⟨norm_pos_iff.mpr (show z≠0 from nz),mem_ball_zero_iff.mp hz⟩
  have target(z:ℂ)(hz:z∈Ω):z∈E.coord.target:=E.mem_target_of_ball_ne (mem_ball_zero_iff.mpr (hz.2.trans_le small)) (norm_pos_iff.mp hz.1)
  have src:E.coord.source∈cocompact M:=by simpa only [compl_compl] using E.compact_core.compl_mem_cocompact
  let good:Set M:={q|q∈E.coord.source ∧ E.coord q∈Ω}
  have cofinal:good∈cocompact M:=inter_mem src (E.to_punctured_zero.eventually memO)
  obtain ⟨K,ck,out⟩:=mem_cocompact.mp cofinal
  obtain ⟨D,bound⟩:=ck.exists_bound_of_continuousOn ch.continuousOn
  have far(q:M)(hq:D < |h q|):q∈good:=out (fun bad=>hq.not_ge (by simpa only [Real.norm_eq_abs] using bound q bad))
  have realq(q:M)(hq:q∈good):(F (E.coord q)).re=h q:=(value _ hq.2.1 hq.2.2).trans (congrArg h (E.coord.left_inv hq.1))
  have all(c:ℝ):∃z:Ω,(F z).re=c:=by
    obtain ⟨z,_,zp,zt,y,_,eq⟩:=an_isolated_nonmeromorphic_holomorphic_function_hits_every_prescribed_segment_in_every_deleted_neighborhood F tp an essential univ univ_mem (c:ℂ) I I_ne_zero
    exact ⟨⟨z,zp,zt⟩,by change (F z).re=c; rw [eq];simp⟩
  obtain ⟨a,aa⟩:=all 0
  obtain ⟨b,bb⟩:=all 1
  obtain ⟨B,count,regular⟩:=one_finitely_partitioned_regular_level_of_a_punctured_holomorphic_height_detects_its_meromorphic_extension tp F an ⟨a,b,by rw [aa,bb];norm_num⟩
  refine ⟨B,count,D,?_⟩
  intro c large cb fin
  let L:=h ⁻¹' {c}
  let T: Set Ω:=(fun z:Ω=>(F z).re) ⁻¹' {c}
  have cg(p:L):p.val∈good:=far p.val (by rw [show h p.val=c from p.property];exact large)
  let θ:L→Ω:=fun p=>⟨E.coord p.val,(cg p).2⟩
  have cont:Continuous θ:=Continuous.subtype_mk (continuous_iff_continuousAt.mpr (fun p=>(E.coord.continuousAt (cg p).1).comp continuous_subtype_val.continuousAt)) _
  let Φ:L→T:=fun p=>⟨θ p,(realq p.val (cg p)).trans p.property⟩
  have cp:Continuous Φ:=cont.subtype_mk _
  have sur:Surjective Φ:=by
    intro z
    let p:L:=⟨E.coord.symm z.val,(value _ z.val.property.1 z.val.property.2).symm.trans z.property⟩
    exact ⟨p,Subtype.ext (Subtype.ext (E.coord.right_inv (target _ z.val.property)))⟩
  exact essential ((regular c cb).1 (a_continuous_surjection_preserves_finiteness_of_the_set_of_actual_connected_components Φ cp sur fin))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_essential_filled_end_height_has_infinitely_many_actual_global_components_on_every_generic_high_plane
