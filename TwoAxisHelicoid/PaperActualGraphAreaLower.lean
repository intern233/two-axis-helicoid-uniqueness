import TwoAxisHelicoid.PaperSingleTangentGraphInducedArea
import TwoAxisHelicoid.PaperLowerParameterAreaDensity
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
noncomputable section

theorem rescaled_actual_tangent_graph_riemannian_area_lower {s:PaperSurface} {a:ℝ} (pos:0<a)
    {N:s.carrier→E3} {p:s.carrier} {B D:ℝ}
    (G:UniformTangentGraph (fun q=>a • s.position q) N p B D) (unit:‖N p‖=1)
    {U:Set ℂ} (meas:MeasurableSet U) (sub:U⊆ball (0:ℂ) D):
    ENNReal.ofReal (1/(Measure.addHaarScalarFactor (modelHaar (E:=ℂ)) volume:ℝ))*(modelHaar (E:=ℂ)) U ≤
    (ENNReal.ofReal a)^2 * s.physicalRiemannianArea (G.complexParameter unit '' U):=by
  let _ := s.physical_sigmaCompactSpace
  obtain ⟨Φ,eq,domain⟩:=actual_single_tangent_graph_is_partial_diffeomorphism pos G unit
  let Ψ:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ s.carrier 1:=
    ⟨Φ.toPartialEquiv,Φ.open_source,Φ.open_target,Φ.contMDiffOn_toFun.of_le (by simp),Φ.contMDiffOn_invFun.of_le (by simp)⟩
  let X:=coordinateToEuclidean ∘ s.position
  let h:ℝ:=Measure.addHaarScalarFactor (modelHaar (E:=ℂ)) volume
  have hp:0<h:=by exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (modelHaar (E:=ℂ)) volume
  have par:(Ψ:ℂ→s.carrier)=G.complexParameter unit:=eq
  have dom:U⊆Ψ.source:=domain ▸ sub
  have rep:G.complexPosition unit=(fun z=>a • X (Ψ z)):=by
    funext z
    rw [par]
    exact map_smul _ _ _
  have db (z:ℂ) (hz:z∈U):(1/a)^2/h ≤ paramDensity (I:=𝓘(ℝ,ℂ)) s.physicalInducedMetric Ψ z:=by
    have md:=Ψ.mdifferentiableAt one_ne_zero (dom hz)
    have xd:DifferentiableAt ℝ (X ∘ Ψ) z:=by
      have mf:MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (X ∘ Ψ) z:=
        ((s.physical_position_smooth_immersion.1.mdifferentiable (by simp)) (Ψ z)).comp z md
      exact mdifferentiableAt_iff_differentiableAt.mp mf

    have speed (v:ℂ):(1/a)*‖v‖ ≤ ‖fderiv ℝ (X ∘ Ψ) z v‖ := by
      have g:=G.complexPosition_speed_lower unit (sub hz) v
      rw [rep] at g
      change ‖v‖ ≤ ‖fderiv ℝ (a • (X ∘ Ψ)) z v‖ at g
      rw [(xd.hasFDerivAt.const_smul a).fderiv,_root_.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos pos] at g
      rw [one_div,←div_eq_inv_mul]
      exact (div_le_iff₀ pos).mpr (by linarith only [g])
    apply (div_le_iff₀ hp).mpr
    rw [mul_comm]
    exact lower_physical_parameter_density s.physicalInducedMetric Ψ z _ (s.physical_induced_metric_on_any_parameter Ψ z md) (by positivity) speed
  have mb:ENNReal.ofReal ((1/a)^2/h)*(modelHaar (E:=ℂ)) U ≤ s.physicalRiemannianArea (G.complexParameter unit '' U) := by
    rw [←par]
    change _ ≤ riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=s.carrier) s.physicalInducedMetric (Ψ '' U)
    rw [riemannianVolumeMeasure_image_param_eq _ Ψ meas dom]
    calc
      _ = ∫⁻ _ in U, ENNReal.ofReal ((1/a)^2/h) ∂(modelHaar (E:=ℂ)) := by simp
      _ ≤ _ := setLIntegral_mono' meas (fun z hz=>ENNReal.ofReal_le_ofReal (db z hz))
  have final := mul_le_mul_of_nonneg_left mb (show 0 ≤ (ENNReal.ofReal a)^2 from bot_le)
  rw [←mul_assoc,←ENNReal.ofReal_pow pos.le,←ENNReal.ofReal_mul (sq_nonneg _)] at final
  have id:a^2*((1/a)^2/h)=1/h:=by field_simp [pos.ne',hp.ne']
  rwa [id,ENNReal.ofReal_pow pos.le] at final
end
end TwoAxisHelicoid.Paper
