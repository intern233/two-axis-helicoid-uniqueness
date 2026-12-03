import TwoAxisHelicoid.PaperGeometricUnitNormalCore
import TwoAxisHelicoid.PaperMeasuredLogGraphDistortion
import TwoAxisHelicoid.PaperInducedAtlasHarmonic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology
open scoped Topology Manifold ContDiff

/-- The original prescribed-normal surface and a genuine bounded-slope
graph give the regularity and Jacobian bound for every actual
holomorphic measurement. The graph transition is not an input. -/
theorem recovered_raw_log_holomorphic_measurement {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3} (normal : IsGeometricUnitNormalField M N)
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    {j : ℂ → M} {u : ℂ → ℝ} {z : ℂ} (su : ContDiffAt ℝ ∞ u z)
    (graph : (fun w => WithLp.ofLp (j w:E3)) =ᶠ[𝓝 z] logarithmicGraph u)
    (slope : ‖fderiv ℝ u z‖≤‖exp z‖) :
    letI := S
    ∀ H : M → ℂ, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω H (j z) →
    ContDiffAt ℝ ∞ (H ∘ j) z ∧ ‖fderiv ℝ (H ∘ j) z‖^2≤4*|(fderiv ℝ (H ∘ j) z).det| ∧
      (¬(H ∘ j =ᶠ[𝓝 z] fun _ => H (j z)) → 𝓝 (H (j z)) ≤ map (H ∘ j) (𝓝 z)) := by
  let _ := S
  let _ := hS.1
  intro H hh
  let X := fun p:M => WithLp.ofLp (p:E3)
  let e := chartAt ℂ (j z)
  let G := e ∘ j
  let K := H ∘ e.symm
  let Y := X ∘ e.symm
  have emb : IsEmbedding X := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal
  have cj : ContinuousAt j z := emb.isInducing.continuousAt_iff.mpr
    ((logarithmicGraph_contDiffAt su).continuousAt.congr_of_eventuallyEq graph)
  have inside : j z∈e.source := mem_chart_source _ _
  have target := e.map_source inside
  have key : e.symm (G z)=j z := e.left_inv inside
  have cg : ContinuousAt G z := (e.continuousAt inside).comp cj
  have src := cj.eventually (e.open_source.mem_nhds inside)
  have same : Y ∘ G =ᶠ[𝓝 z] logarithmicGraph u := by
    filter_upwards [src,graph] with p hp eq
    exact (congrArg X (e.left_inv hp)).trans eq
  have back : K ∘ G =ᶠ[𝓝 z] H ∘ j := src.mono fun p hp => congrArg H (e.left_inv hp)
  obtain ⟨regular,harm⟩ := paper_induced_atlas_harmonic hM hS normal.continuous normal.unit e (chart_mem_atlas _ _)
  have r := regular (G z) target
  have c := (harm (G z) target).2
  have hol : AnalyticAt ℂ K (G z) := by
    exact ((show ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω H (e.symm (G z)) by rw [key]; exact hh).comp (G z)
      (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (j z)) target)).contDiffAt.analyticAt
  obtain ⟨sm,dist⟩ := holomorphic_log_graph_measured_distortion r.1 r.2 c cg su same slope hol
  refine ⟨sm.congr_of_eventuallyEq back.symm,by simpa only [back.fderiv_eq (𝕜:=ℝ)] using dist,?_⟩
  intro nc
  have val : K (G z)=H (j z) := congrArg H key
  have non : ¬(K ∘ G =ᶠ[𝓝 z] fun _ => K (G z)) := by
    intro eq
    exact nc (back.symm.trans (eq.trans (Eventually.of_forall fun _ => val)))
  have openK := holomorphic_measurement_on_actual_log_graph r.1 r.2 cg su same hol non
  rwa [val,Filter.map_congr back] at openK

end TwoAxisHelicoid.Paper
