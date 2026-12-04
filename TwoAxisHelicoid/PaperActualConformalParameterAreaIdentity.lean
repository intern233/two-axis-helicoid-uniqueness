import TwoAxisHelicoid.PaperActualGraphAreaLower
import Mathlib.MeasureTheory.Measure.Haar.Unique
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- In any genuine conformal parameter, the actual unscaled physical
Riemannian area of every measurable subset equals its Euclidean area
density integral. The normalization of the coordinate Haar measure cancels. -/
theorem actual_conformal_parameter_area_identity (s:PaperSurface)
    (Φ:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ s.carrier ∞) {U:Set ℂ} (mu:MeasurableSet U) (sub:U⊆Φ.source)
    (X:ℂ→E3) (phys:(coordinateToEuclidean ∘ s.position) ∘ Φ=X)
    (conf:∀z∈U,inner ℝ (fderiv ℝ X z 1) (fderiv ℝ X z I)=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖) :
    s.physicalRiemannianArea (Φ '' U) = ∫⁻z in U,ENNReal.ofReal (‖fderiv ℝ X z 1‖^2) := by
  let _:=s.physical_sigmaCompactSpace
  let Ψ:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ s.carrier 1:=
    ⟨Φ.toPartialEquiv,Φ.open_source,Φ.open_target,Φ.contMDiffOn_toFun.of_le (by simp),Φ.contMDiffOn_invFun.of_le (by simp)⟩
  let h:=Measure.addHaarScalarFactor (modelHaar (E:=ℂ)) volume
  let E:=fun z=>paramDensity (I:=𝓘(ℝ,ℂ)) s.physicalInducedMetric Ψ z
  have eq (z:ℂ) (zu:z∈U) : (h:ℝ)*E z=‖fderiv ℝ X z 1‖^2 :=by
    change (Measure.addHaarScalarFactor _ _:ℝ)*paramDensity _ _ _=_
    rw [complex_parameter_density_in_orthonormal_coordinates]
    dsimp only
    have md:=Ψ.mdifferentiableAt one_ne_zero (sub zu)
    have metric:=s.physical_induced_metric_on_any_parameter Ψ z md
    have ph:(coordinateToEuclidean ∘ s.position) ∘ Ψ=X:=phys
    rw [ph] at metric
    erw [metric 1 1,metric I I,metric 1 I,(conf z zu).1,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,←(conf z zu).2]
    simp [←sq]
  change riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=s.carrier) s.physicalInducedMetric (Ψ '' U)=_
  rw [riemannianVolumeMeasure_image_param_eq _ Ψ mu (show U⊆Ψ.source from sub)]
  calc
    (∫⁻z in U,ENNReal.ofReal (E z) ∂(modelHaar (E:=ℂ))) =
      ∫⁻z in U,ENNReal.ofReal (E z) ∂(h • volume) := by
        exact congrArg (fun ν:Measure ℂ=>∫⁻z in U,ENNReal.ofReal (E z) ∂ν)
          (Measure.isAddLeftInvariant_eq_smul (modelHaar (E:=ℂ)) volume)
    _ = (h:ℝ≥0∞)*∫⁻z in U,ENNReal.ofReal (E z) :=by rw [Measure.restrict_smul,lintegral_smul_measure];rfl
    _ = _ := by
      rw [←lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      apply setLIntegral_congr_fun mu
      intro z zu
      change (h:ℝ≥0∞)*ENNReal.ofReal (E z)=ENNReal.ofReal (‖fderiv ℝ X z 1‖^2)
      rw [←eq z zu,ENNReal.ofReal_mul h.coe_nonneg,ENNReal.ofReal_coe_nnreal]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_conformal_parameter_area_identity

