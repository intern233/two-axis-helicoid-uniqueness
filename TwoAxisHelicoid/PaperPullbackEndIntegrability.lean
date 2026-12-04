import TwoAxisHelicoid.IntrinsicJacobiPartialChart
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Measure.Area.InducedVolume
import TwoAxisHelicoid.ConformalChartIntrinsicStability
noncomputable section
namespace TwoAxisHelicoid.Paper
open Function Set Manifold Bundle MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Measure
open scoped ContDiff Manifold ENNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
private local instance {V:Type*} [TopologicalSpace V]:MeasurableSpace V:=borel V
private local instance {V:Type*} [TopologicalSpace V]:BorelSpace V:=⟨rfl⟩
private local instance (U:TopologicalSpace.Opens ℂ):SigmaCompactSpace U:=by
  let _:LocallyCompactSpace U:=U.isOpen.locallyCompactSpace
  infer_instance

theorem physical_integrable_on_partial_chart {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (Φ:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    (U:TopologicalSpace.Opens ℂ) (sub:(U:Set ℂ)⊆Φ.source) (B:M→ℝ)
    (finite:Integrable B (riemannianVolumeMeasure 𝓘(ℝ,ℂ) M g)):
    Integrable (fun x:U=>B (Φ x)) (riemannianVolumeMeasure 𝓘(ℝ,ℂ) U (partialChartMetric g Φ sub)):=by
  let W:TopologicalSpace.Opens M:=⟨Φ '' (U:Set ℂ),image_opens_isOpen Φ sub⟩
  let _:SigmaCompactSpace W:=by
    let _:SecondCountableTopology M:=ChartedSpace.secondCountable_of_sigmaCompact ℂ M
    let _:LocallyCompactSpace M:=Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ,ℂ)
    let _:LocallyCompactSpace W:=W.isOpen.locallyCompactSpace
    infer_instance
  let _ : MeasurableSpace W := borel W
  let _ : BorelSpace W := ⟨rfl⟩
  let _ : MeasurableSpace U := borel U
  let _ : BorelSpace U := ⟨rfl⟩
  let D:=DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo Φ sub
  have ev:MeasurableEmbedding (Subtype.val:W→M):=W.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have fw:Integrable (fun x:W=>B x) (riemannianVolumeMeasure 𝓘(ℝ,ℂ) W (g.restrictOpen W)):=by
    apply (ev.integrable_map_iff (g:=B) (μ:=riemannianVolumeMeasure 𝓘(ℝ,ℂ) W (g.restrictOpen W))).mp
    rw [riemannianVolumeMeasure_map_restrictOpen]
    exact finite.integrableOn
  change Integrable _ (riemannianVolumeMeasure 𝓘(ℝ,ℂ) U (Diffeomorph.pullbackMetricCross (g.restrictOpen W) D))
  rw [riemannianVolumeMeasure_pullback_cross]
  have ed:MeasurableEmbedding (D.symm:W→U):=D.symm.toHomeomorph.isClosedEmbedding.measurableEmbedding
  apply (ed.integrable_map_iff (g:=fun x:U=>B ((D x:W):M)) (μ:=riemannianVolumeMeasure 𝓘(ℝ,ℂ) W (g.restrictOpen W))).mpr
  change Integrable (fun x:W=>B ((D (D.symm x):W):M)) _
  simpa only [D.apply_symm_apply] using fw
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_integrable_on_partial_chart
