import TwoAxisHelicoid.PaperPhysicalParameterRiemannianDensity
import TwoAxisHelicoid.PaperRawEuclideanInducedMetric
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
noncomputable section

theorem PaperSurface.physical_sigmaCompactSpace (s:PaperSurface):SigmaCompactSpace s.carrier:=by
  let _ := ChartedSpace.locallyCompactSpace ℂ s.carrier
  let _ := s.closedEmbedding.isEmbedding.secondCountableTopology
  infer_instance

def PaperSurface.physicalRiemannianArea (s:PaperSurface):@Measure s.carrier (borel s.carrier):=by
  let _ := s.physical_sigmaCompactSpace
  exact riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=s.carrier) s.physicalInducedMetric

/-- One true uniform tangent graph gives a uniform bound on the actual
induced Riemannian area, including the appropriate quadratic rescaling.
The disk need not itself be a conformal parameter. -/
theorem rescaled_single_tangent_graph_riemannian_area_bound {s:PaperSurface} {a:ℝ} (pos:0<a)
    {N:s.carrier→E3} {p:s.carrier} {B D:ℝ}
    (G:UniformTangentGraph (fun q=>a • s.position q) N p B D) (unit:‖N p‖=1)
    {U:Set ℂ} (meas:MeasurableSet U) (sub:U⊆ball (0:ℂ) D):
    (ENNReal.ofReal a)^2 * s.physicalRiemannianArea (G.complexParameter unit '' U)≤
      ENNReal.ofReal (4/(Measure.addHaarScalarFactor (modelHaar (E:=ℂ)) volume:ℝ))*(modelHaar (E:=ℂ)) U:=by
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
  have db (z:ℂ) (hz:z∈U):paramDensity (I:=𝓘(ℝ,ℂ)) s.physicalInducedMetric Ψ z≤(2/a)^2/h:=by
    have md:=Ψ.mdifferentiableAt one_ne_zero (dom hz)
    have xd:DifferentiableAt ℝ (X ∘ Ψ) z:=by
      have mf:MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) (X ∘ Ψ) z:=
        ((s.physical_position_smooth_immersion.1.mdifferentiable (by simp)) (Ψ z)).comp z md
      exact mdifferentiableAt_iff_differentiableAt.mp mf
    have sp (v:ℂ):a*‖fderiv ℝ (X ∘ Ψ) z v‖≤2*‖v‖:=by
      have g:=G.complexPosition_speed unit (sub hz) v
      rw [rep] at g
      change ‖fderiv ℝ (a • (X ∘ Ψ)) z v‖≤_ at g
      rwa [(xd.hasFDerivAt.const_smul a).fderiv,_root_.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos pos] at g
    have speed (v:ℂ) (nv:‖v‖=1):‖fderiv ℝ (X ∘ Ψ) z v‖≤2/a:=by
      apply (le_div_iff₀ pos).mpr
      simpa only [nv,mul_one,mul_comm a] using sp v
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm]
    exact physical_parameter_density_le_of_two_tangent_speeds s.physicalInducedMetric Ψ z _ (s.physical_induced_metric_on_any_parameter Ψ z md)
      (speed 1 norm_one) (speed I Complex.norm_I)
  have mb:s.physicalRiemannianArea (G.complexParameter unit '' U)≤ENNReal.ofReal ((2/a)^2/h)*(modelHaar (E:=ℂ)) U:=by
    rw [←par]
    change riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=s.carrier) s.physicalInducedMetric (Ψ '' U)≤_
    rw [riemannianVolumeMeasure_image_param_eq _ Ψ meas dom]
    calc
      _≤∫⁻ _ in U,ENNReal.ofReal ((2/a)^2/h) ∂(modelHaar (E:=ℂ)):=
        setLIntegral_mono' meas (fun z hz=>ENNReal.ofReal_le_ofReal (db z hz))
      _=_:=by simp
  refine (mul_le_mul_of_nonneg_left mb (show 0 ≤ (ENNReal.ofReal a)^2 from bot_le)).trans ?_
  rw [←mul_assoc,←ENNReal.ofReal_pow pos.le,←ENNReal.ofReal_mul (sq_nonneg _)]
  have id:a^2*((2/a)^2/h)=4/h:=by field_simp [pos.ne',hp.ne'];ring
  rw [id]
end
end TwoAxisHelicoid.Paper
