import TwoAxisHelicoid.PaperSingleTangentGraphInducedArea
import TwoAxisHelicoid.PaperQuantitativeTransversePlaneProjection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Metric Topology Manifold Bundle MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
theorem actual_uniformly_transverse_chart_physical_area_upper
    (s:PaperSurface) {N:E3→E3} (normal:IsGeometricUnitNormalField s.image N) {n:E3} (un:‖n‖=1) {δ:ℝ} (dp:0<δ)
    (Ψ:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ s.carrier 1)
    (angle:∀p∈Ψ.target,δ≤|inner ℝ n (N (coordinateToEuclidean (s.position p)))|)
    (coordinates:∀z∈Ψ.source,concentrationPlaneProjection un (coordinateToEuclidean (s.position (Ψ z)))=z)
    {U:Set ℂ} (meas:MeasurableSet U) (sub:U⊆Ψ.source):
    s.physicalRiemannianArea (Ψ '' U)≤ENNReal.ofReal ((1+1/δ)^2/(Measure.addHaarScalarFactor (modelHaar (E:=ℂ)) volume:ℝ))*(modelHaar (E:=ℂ)) U:=by
  let _:=s.physical_sigmaCompactSpace
  let X:=coordinateToEuclidean ∘ s.position
  let Y:=X ∘ Ψ
  let P:=concentrationPlaneProjection un
  let h:ℝ:=Measure.addHaarScalarFactor (modelHaar (E:=ℂ)) volume
  have hp:0<h:=by exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (modelHaar (E:=ℂ)) volume
  have db(z:ℂ)(hz:z∈U):paramDensity (I:=𝓘(ℝ,ℂ)) s.physicalInducedMetric Ψ z≤(1+1/δ)^2/h:=by
    have md:=Ψ.mdifferentiableAt one_ne_zero (sub hz)
    have xd:DifferentiableAt ℝ Y z:=mdifferentiableAt_iff_differentiableAt.mp (((s.physical_position_smooth_immersion.1.mdifferentiable (by simp)) (Ψ z)).comp z md)
    have ort:=normal.perpendicular Y z _ xd.hasFDerivAt (.of_forall fun w=>mem_range_self (Ψ w))
    have same:(P ∘ Y)=ᶠ[𝓝 z] id:=by filter_upwards [Ψ.open_source.mem_nhds (sub hz)] with w hw using coordinates w hw
    have der: P.comp (fderiv ℝ Y z)=ContinuousLinearMap.id ℝ ℂ:=by
      rw [←(P.hasFDerivAt.comp z xd.hasFDerivAt).fderiv,same.fderiv_eq,fderiv_id]
    have speed(v:ℂ)(nv:‖v‖=1):‖fderiv ℝ Y z v‖≤1+1/δ:=by
      have h₁:=uniform_transverse_tangent_projection_bound un (normal.unit _ (mem_range_self (Ψ z))) dp (angle _ (Ψ.map_source (sub hz))) _ (ort v)
      have alt:P ((fderiv ℝ Y z) v)=v:=congrArg (fun L:ℂ→L[ℝ]ℂ=>L v) der
      change ‖fderiv ℝ Y z v‖≤(1+1/δ)*‖P ((fderiv ℝ Y z) v)‖ at h₁
      simpa only [alt,nv,mul_one] using h₁
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm]
    exact physical_parameter_density_le_of_two_tangent_speeds s.physicalInducedMetric Ψ z _ (s.physical_induced_metric_on_any_parameter Ψ z md)
      (speed 1 norm_one) (speed I Complex.norm_I)
  change riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=s.carrier) s.physicalInducedMetric (Ψ '' U)≤_
  rw [riemannianVolumeMeasure_image_param_eq _ Ψ meas sub]
  calc
    _≤∫⁻ _ in U, ENNReal.ofReal ((1+1/δ)^2/h) ∂(modelHaar (E:=ℂ)):=setLIntegral_mono' meas (fun z hz=>ENNReal.ofReal_le_ofReal (db z hz))
    _=_:=by simp [h]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_uniformly_transverse_chart_physical_area_upper

