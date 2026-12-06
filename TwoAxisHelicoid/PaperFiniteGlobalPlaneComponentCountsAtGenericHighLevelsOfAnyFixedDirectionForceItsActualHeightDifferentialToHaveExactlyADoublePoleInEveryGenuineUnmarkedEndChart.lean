import TwoAxisHelicoid.PaperCompactMeetingOfBothStrictHeightPhasesForcesAnActualHolomorphicFillingAndFiniteWholePhysicalPlaneComponentsAtEveryGenericHighLevel
import TwoAxisHelicoid.PaperOnEveryGenuineConformallyFilledOriginalUnmarkedEmbeddedMinimalPuncturedTorusEveryNonzeroMeromorphicPhysicalHeightDifferentialInEveryActualOrientedChartHasExactlyADoublePole
import TwoAxisHelicoid.PaperAnEssentialFilledHeightHasInfinitelyManyWholePhysicalSectionComponentsAtEveryGenericHighLevel
import Mathlib.Topology.Algebra.Module.Cardinality
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Matrix Function
open scoped Topology Matrix Manifold ContDiff RealInnerProductSpace

theorem finite_global_physical_plane_component_counts_at_every_generic_high_level_of_one_direction_force_the_actual_directional_height_differential_to_have_a_double_pole_in_every_genuine_oriented_puncture_chart
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(a:E3)(an:a≠0)
    (finite:∃B:Set ℝ,B.Countable ∧ ∃D:ℝ,∀c:ℝ,D < |c| →c∉B→
      let L:=(fun p:M=>inner ℝ (p:E3) a) ⁻¹' {c}
      (range (connectedComponent:L→Set L)).Finite):
    letI:=S
    ∀(E:PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
      MeromorphicAt (paperChartDirectionalHeight N E.coord a) 0 ∧
      meromorphicOrderAt (paperChartDirectionalHeight N E.coord a) 0=((-2:ℤ):WithTop ℤ):=by
  let _:=S
  let _:=hS.1
  intro E he
  obtain ⟨target,_,_,_,P,measure⟩:=raw_annular_horizontal_chart_data raw normal hS E he
  let h := paperChartDirectionalHeight N E.coord a
  let H := fun z => (fun j => (a j:ℂ)) ⬝ᵥ (fun j => P j z)
  let Y := (fun q:M => WithLp.ofLp (q:E3)) ∘ E.coord.symm
  have data : ∀ᶠ z in 𝓝[≠] (0:ℂ), (H z).re=WithLp.ofLp a ⬝ᵥ Y z ∧ HasDerivAt H (h z) z := by
    filter_upwards [target,measure 0,measure 1,measure 2] with z hz h0 h1 h2
    constructor
    · simp only [H,vec3_dotProduct,add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,h0.1,h1.1,h2.1]
      rfl
    · have eq := paper_chart_directional_height_actual raw hS normal.continuous normal.unit E.coord he z hz a
      rw [show h z=paperChartDirectionalHeight N E.coord a z from rfl,eq,Fin.sum_univ_three]
      simpa only [H,vec3_dotProduct] using!
        (((h0.2.const_mul (a 0:ℂ)).add (h1.2.const_mul (a 1:ℂ))).add (h2.2.const_mul (a 2:ℂ)))
  let V:=fun p:M=>inner ℝ (p:E3) a
  have cv:Continuous V:=continuous_subtype_val.inner continuous_const
  have phys:∀ᶠ z in 𝓝[≠] (0:ℂ),(H z).re=V (E.coord.symm z) ∧ HasDerivAt H (h z) z:=by
    filter_upwards [data] with z val
    refine ⟨val.1.trans ?_,val.2⟩
    dsimp only [V]
    rw [←disk_cartesian_inner,real_inner_comm];rfl
  have mer:MeromorphicAt H 0:=by
    by_contra ess
    obtain ⟨r,rp,localData⟩:=Metric.mem_nhdsWithin_iff.mp phys
    let t:=min r E.radius
    have tp:0<t:=lt_min rp E.radius_pos
    let Ω:Set ℂ:={z|0<‖z‖ ∧ ‖z‖<t}
    have code(z:ℂ)(hz:z∈Ω):(H z).re=V (E.coord.symm z) ∧ HasDerivAt H (h z) z:=
      localData (show z∈ball (0:ℂ) r ∩ {0}ᶜ from ⟨mem_ball_zero_iff.mpr (hz.2.trans_le (min_le_left _ _)),norm_pos_iff.mp hz.1⟩)
    have op:IsOpen Ω:=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hol:AnalyticOnNhd ℂ H Ω:=fun z hz=>DifferentiableOn.analyticAt (fun w hw=>(code w hw).2.differentiableAt.differentiableWithinAt) (op.mem_nhds hz)
    obtain ⟨A,ac,d,bad⟩:=an_essential_filled_end_height_has_infinitely_many_actual_global_components_on_every_generic_high_plane E V cv H tp (min_le_right _ _) hol (fun z zp zt=>(code z ⟨zp,zt⟩).1) ess
    obtain ⟨B,bc,D,good⟩:=finite
    obtain ⟨c,out,low,_⟩:=((ac.union bc).dense_compl ℝ).exists_between (show max d D < max d D + 1 by linarith)
    have big:max d D < |c|:=low.trans_le (le_abs_self c)
    exact bad c ((le_max_left _ _).trans_lt big) (fun yes=>out (Or.inl yes)) (good c ((le_max_right _ _).trans_lt big) (fun yes=>out (Or.inr yes)))
  have mh:MeromorphicAt h 0:=mer.deriv.congr (data.mono fun _ v=>v.2.deriv)
  exact ⟨mh,any_nonzero_physical_directional_height_differential_extending_meromorphically_in_any_genuine_puncture_chart_of_an_unmarked_original_surface_has_a_pole_of_order_exactly_two raw normal hS E he a an mh⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_global_physical_plane_component_counts_at_every_generic_high_level_of_one_direction_force_the_actual_directional_height_differential_to_have_a_double_pole_in_every_genuine_oriented_puncture_chart
