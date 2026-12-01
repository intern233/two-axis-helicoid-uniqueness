import TwoAxisHelicoid.PaperInducedConformalEnd
import TwoAxisHelicoid.PaperActualWeierstrassCoefficients
import TwoAxisHelicoid.GeometricExteriorAnyEndPoles

/-! Definition-Proposition5.5, in the given original surface, given
unit normal and induced complex atlas. The only pole of dh is the
puncture, both actual differentials have order -2 there and zero
residue, and the coefficient alpha is uniquely determined and nonzero.
Every genuine holomorphic puncture chart is allowed. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology Manifold ContDiff
set_option maxHeartbeats 2000000

def PaperEndWeierstrassPoles {M : Set E3} (N : E3 → E3) (E : PuncturedComplexEnd M) : Prop :=
  let h:=paperChartHeight N E.coord
  let w:=paperChartOmega N E.coord
  MeromorphicAt h 0 ∧ meromorphicOrderAt h 0=(-2:ℤ) ∧ HasPunctureResidue h 0 ∧
    MeromorphicAt w 0 ∧ meromorphicOrderAt w 0=(-2:ℤ) ∧ HasPunctureResidue w 0 ∧
    ∃ a : ℝ,a≠0 ∧
      (∃ Q : ℂ → ℂ,AnalyticAt ℂ Q 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),w z-I*(a:ℂ)*h z=Q z) ∧
      ∀ b : ℝ,(∃ Q : ℂ → ℂ,AnalyticAt ℂ Q 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),w z-I*(b:ℂ)*h z=Q z) → b=a

theorem paper_definition_proposition_5_5 {M : Set E3} {p : ℝ}
    (standard : InStandardPosition M p) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (normal : ContinuousOn N M) (unit : ∀ x∈M,‖N x‖=1) :
    letI:=S
    (∀ c∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M,∀ z∈c.target,
      AnalyticAt ℂ (paperChartHeight N c) z ∧ MeromorphicAt (paperChartGauss N c) z ∧
        MeromorphicAt (paperChartOmega N c) z) ∧
    (∃ E : PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M) ∧
    ∀ E : PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
      PaperEndWeierstrassPoles N E := by
  let _:=S
  let _:=hS.1
  obtain ⟨E₀,hE₀,_,D,_⟩ := paper_standard_induced_conformal_end standard hS normal unit
  refine ⟨paper_chart_forms_regular standard.1.1 hS normal unit,⟨E₀,hE₀⟩,?_⟩
  intro E hE
  let X : M → Fin 3 → ℝ:=fun x=>WithLp.ofLp (x:E3)
  have cx : Continuous X:=(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3=>ℝ)).continuous.comp continuous_subtype_val
  have charts : ∀ d∈atlas ℂ M,HarmonicImmersionChart X d := by
    intro d hd w hw
    obtain ⟨reg,harm⟩ := paper_induced_atlas_harmonic standard.1.1 hS normal unit d hd
    exact ⟨fun j=>(harm w hw).1.comp_CLM (ContinuousLinearMap.proj j),(harm w hw).2,(reg w hw).2⟩
  obtain ⟨hm,ho,hr,wm,wo,wr,difference,unique⟩ := D.poles_in_any_end cx charts E₀.connected_tails E hE
  have target : E.coord.target∈𝓝[≠] (0:ℂ) := by
    rw [E.target_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  have he : paperChartHeight N E.coord =ᶠ[𝓝[≠] (0:ℂ)] fun z=>immersionComplexCoefficient (X ∘ E.coord.symm) z 2 :=
    Filter.mem_of_superset target (fun z hz=>(paper_chart_coefficients_actual standard.1.1 hS normal unit E.coord hE z hz).1.self_of_nhds)
  have we : paperChartOmega N E.coord =ᶠ[𝓝[≠] (0:ℂ)] immersionGaussLogDerivative (X ∘ E.coord.symm) :=
    Filter.mem_of_superset target (fun z hz=>(paper_chart_coefficients_actual standard.1.1 hS normal unit E.coord hE z hz).2.2)
  have res {f g : ℂ → ℂ} (hf : HasPunctureResidue f 0) (eq : g =ᶠ[𝓝[≠] (0:ℂ)] f) : HasPunctureResidue g 0 := by
    obtain ⟨F,hF⟩ := hf
    refine ⟨F,?_⟩
    filter_upwards [hF,eq] with z hz heq
    simpa only [heq] using hz
  refine ⟨hm.congr he.symm,(meromorphicOrderAt_congr he).trans ho,res hr he,
    wm.congr we.symm,(meromorphicOrderAt_congr we).trans wo,res wr we,D.pitch,D.pitch_ne,?_,?_⟩
  · obtain ⟨Q,aq,eq⟩ := difference
    refine ⟨Q,aq,?_⟩
    filter_upwards [eq,he,we] with z hz hh hw
    rw [hh,hw]
    exact hz
  · intro b hb
    apply (unique b).mp
    obtain ⟨Q,aq,eq⟩ := hb
    refine ⟨Q,aq,?_⟩
    filter_upwards [eq,he,we] with z hz hh hw
    rw [hh,hw] at hz
    exact hz

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_definition_proposition_5_5
