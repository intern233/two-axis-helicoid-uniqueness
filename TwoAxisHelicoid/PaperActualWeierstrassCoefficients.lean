import TwoAxisHelicoid.PaperActualChartWeierstrass

/-! Local coefficients of the literal forms of2.4 and5.5, on the actual
original subset with its given normal. These are definitions by the ambient
height-plus-Hodge covector and by the actual stereographic Gauss map. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology Manifold ContDiff
set_option maxHeartbeats 1600000

def paperChartHeight {M : Set E3} (N : E3 → E3) (c : OpenPartialHomeomorph M ℂ) (z : ℂ) : ℂ :=
  paperHeightDifferentialAmbient (N (c.symm z)) (fderiv ℝ (fun w=>(c.symm w:E3)) z 1)

def paperChartGauss {M : Set E3} (N : E3 → E3) (c : OpenPartialHomeomorph M ℂ) (z : ℂ) : ℂ :=
  stereoGauss (N (c.symm z))

def paperChartOmega {M : Set E3} (N : E3 → E3) (c : OpenPartialHomeomorph M ℂ) : ℂ → ℂ :=
  logDeriv (paperChartGauss N c)

theorem paper_chart_coefficients_actual {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (normal : ContinuousOn N M) (unit : ∀ x∈M,‖N x‖=1) :
    letI:=S
    ∀ c∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M,∀ z∈c.target,
      (paperChartHeight N c =ᶠ[𝓝 z] fun w=>
        immersionComplexCoefficient ((fun x : M=>WithLp.ofLp (x:E3)) ∘ c.symm) w 2) ∧
      (paperChartGauss N c =ᶠ[𝓝 z] immersionGaussMap ((fun x : M=>WithLp.ofLp (x:E3)) ∘ c.symm)) ∧
      paperChartOmega N c z=immersionGaussLogDerivative ((fun x : M=>WithLp.ofLp (x:E3)) ∘ c.symm) z := by
  let _:=S
  let _:=hS.1
  intro c hc z hz
  have gh : paperChartGauss N c =ᶠ[𝓝 z] immersionGaussMap ((fun x : M=>WithLp.ofLp (x:E3)) ∘ c.symm) :=
    Filter.mem_of_superset (c.open_target.mem_nhds hz) (fun w hw=>(paper_maximal_chart_weierstrass hM hS normal unit c hc w hw).2)
  refine ⟨?_,gh,?_⟩
  · filter_upwards [c.open_target.mem_nhds hz] with w hw
    simpa only [paperChartHeight,mul_one] using (paper_maximal_chart_weierstrass hM hS normal unit c hc w hw).1 1
  · unfold paperChartOmega logDeriv immersionGaussLogDerivative
    dsimp only [Pi.div_apply]
    rw [gh.deriv_eq,gh.self_of_nhds]

theorem paper_chart_forms_regular {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (normal : ContinuousOn N M) (unit : ∀ x∈M,‖N x‖=1) :
    letI:=S
    ∀ c∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M,∀ z∈c.target,
      AnalyticAt ℂ (paperChartHeight N c) z ∧ MeromorphicAt (paperChartGauss N c) z ∧
      MeromorphicAt (paperChartOmega N c) z := by
  let _:=S
  let _:=hS.1
  intro c hc z hz
  have charts : ∀ d∈atlas ℂ M,HarmonicImmersionChart (fun x : M=>WithLp.ofLp (x:E3)) d := by
    intro d hd w hw
    obtain ⟨reg,harm⟩ := paper_induced_atlas_harmonic hM hS normal unit d hd
    exact ⟨fun j=>(harm w hw).1.comp_CLM (ContinuousLinearMap.proj j),(harm w hw).2,(reg w hw).2⟩
  have harm:=harmonic_immersion_chart_maximal charts hc z hz
  have analytic (j : Fin 3) := scalarComplexCoefficient_analyticAt (harm.1 j)
  obtain ⟨height,gauss,_⟩ := paper_chart_coefficients_actual hM hS normal unit c hc z hz
  have ag : MeromorphicAt (paperChartGauss N c) z := by
    have g : MeromorphicAt (immersionGaussMap ((fun x : M=>WithLp.ofLp (x:E3)) ∘ c.symm)) z :=
      (analytic 2).meromorphicAt.div ((analytic 0).sub (analyticAt_const.mul (analytic 1))).meromorphicAt
    exact g.congr (gauss.symm.filter_mono nhdsWithin_le_nhds)
  exact ⟨(analytic 2).congr height.symm,ag,ag.deriv.div ag⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_chart_coefficients_actual
#print axioms TwoAxisHelicoid.Paper.paper_chart_forms_regular
