import TwoAxisHelicoid.PaperGeometricEndPitch
import TwoAxisHelicoid.PaperEndWeierstrassPoles

/-! Definition-Proposition 7.2(5). The coefficient defined by the
holomorphic difference Omega-i alpha dh is 1/p for the actual surface
and actual given normal, in every genuine end chart. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1800000

theorem paper_definition_proposition_7_2_part_5 {M:Set E3} {p:ℝ}
    (standard:InStandardPosition M p) {N:E3 → E3}
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (normal:ContinuousOn N M) (unit:∀ x∈M,‖N x‖=1) :
    letI:=S
    ∀ E:PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    ∀ α:ℝ,(∃ Q:ℂ → ℂ,AnalyticAt ℂ Q 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),
      paperChartOmega N E.coord z-I*(α:ℂ)*paperChartHeight N E.coord z=Q z) →
      α=1/p := by
  let _:=S
  let _:=hS.1
  intro E hol α difference
  obtain ⟨D,dp⟩:=paper_standard_exterior_has_physical_pitch standard hS normal unit
  let X:M → Fin 3 → ℝ:=fun x=>WithLp.ofLp (x:E3)
  have cx:Continuous X:=surfaceCartesianEquiv.continuous.comp continuous_subtype_val
  have charts:∀ d∈atlas ℂ M,HarmonicImmersionChart X d:=by
    intro d hd w hw
    obtain ⟨reg,harm⟩:=paper_induced_atlas_harmonic standard.1.1 hS normal unit d hd
    exact ⟨fun j=>(harm w hw).1.comp_CLM (ContinuousLinearMap.proj j),(harm w hw).2,(reg w hw).2⟩
  obtain ⟨_,_,_,_,_,_,_,unique⟩:=D.poles_in_any_end cx charts E.connected_tails E hol
  have target:E.coord.target∈𝓝[≠] (0:ℂ):=by
    rw [E.target_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  have eq:α=D.pitch:=by
    apply (unique α).mp
    obtain ⟨Q,aq,hQ⟩:=difference
    refine ⟨Q,aq,?_⟩
    filter_upwards [target,hQ] with z hz he
    obtain ⟨height,_,omega⟩:=paper_chart_coefficients_actual standard.1.1 hS normal unit E.coord hol z hz
    rw [omega,height.self_of_nhds] at he
    exact he
  simpa only [one_div] using eq.trans dp

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_definition_proposition_7_2_part_5
