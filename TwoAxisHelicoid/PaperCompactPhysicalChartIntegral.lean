import TwoAxisHelicoid.PaperSignedRiemannianChartIntegral
import TwoAxisHelicoid.PaperPhysicalParameterRiemannianDensity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Function Set Filter MeasureTheory Manifold Complex
open scoped Topology Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
local instance instMeasurableSpace_PaperCompactPhysicalChartIntegral : MeasurableSpace M := borel M
local instance instBorelSpace_PaperCompactPhysicalChartIntegral : BorelSpace M := ⟨rfl⟩

/-- Change of variables for a continuous signed function over a compact
piece of an actual conformal surface chart, in ordinary Lebesgue measure. -/
theorem compact_physical_conformal_chart_integral (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (q:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞) {B:Set ℂ}
    (compact:IsCompact B) (sub:B⊆q.source) (f:M→ℝ) (cf:Continuous f)
    (scale:ℂ→ℝ) (pos:∀ z∈B,0 ≤ scale z)
    (gram:∀ z∈B,∀ v w:ℂ, g.inner (q z)
      ((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) q z) v) ((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) q z) w)=scale z*inner ℝ v w):
    ∫ p in q '' B,f p ∂riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=M) g =
      ∫ z in B,scale z*f (q z) := by
  let μ:=riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=M) g
  let ν:=modelHaar (E:=ℂ)
  let c:=Measure.addHaarScalarFactor ν volume
  let q₁:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M 1:=
    ⟨q.toPartialEquiv,q.open_source,q.open_target,q.contMDiffOn_toFun.of_le (by simp),q.contMDiffOn_invFun.of_le (by simp)⟩
  let d:=paramDensity (I:=𝓘(ℝ,ℂ)) g q₁
  let _ : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I:=𝓘(ℝ,ℂ)) (M:=M) g
  have cont:=q.contMDiffOn_toFun.continuousOn.mono sub
  have tr:=signed_riemannian_chart_integral g q₁ compact.isClosed.measurableSet sub f
    (cf.continuousOn.integrableOn_compact (μ:=μ) (compact.image_of_continuousOn cont))
    ((((paramDensity_contOn (I:=𝓘(ℝ,ℂ)) g q₁).mono sub).mul (cf.comp_continuousOn cont)).integrableOn_compact compact)
  have density(z:ℂ) (hz:z∈B):(c:ℝ)*d z=scale z := by
    have eq:=complex_parameter_density_in_orthonormal_coordinates g q z
    simp only at eq
    rw [gram z hz,gram z hz,gram z hz] at eq
    change (Measure.addHaarScalarFactor (modelHaar (E:=ℂ)) volume:ℝ) * paramDensity (I:=𝓘(ℝ,ℂ)) g q z=scale z
    simpa [real_inner_eq_re_inner,←sq,Real.sqrt_sq (pos z hz)] using eq
  have m:ν=c • volume:=Measure.isAddLeftInvariant_eq_smul ν volume
  change (∫ p in q '' B,f p ∂μ)=∫ z in B,scale z*f (q z)
  calc
    _=∫ z in B,d z*f (q z) ∂ν:=tr
    _=(c:ℝ)*(∫ z in B,d z*f (q z)):=by rw [m,Measure.restrict_smul,integral_smul_nnreal_measure];rfl
    _=∫ z in B,scale z*f (q z):=by
      rw [←integral_const_mul]
      exact setIntegral_congr_fun compact.isClosed.measurableSet (fun z hz=>by rw [←mul_assoc,density z hz])

end TwoAxisHelicoid.Paper
