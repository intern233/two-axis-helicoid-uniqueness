import TwoAxisHelicoid.PlanarMetricEnergy
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Integration.Measure.VolumeDensity
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Integration.Measure.ModelHaar
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Integration.Measure.Riemannian.Euclidean

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

def planarMetricCoefficients (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ) (z : ℂ) :
    ℂ →L[ℝ] ℂ →L[ℝ] ℝ := g.inner z

/-- The actual Riemannian density of a planar metric relative to ordinary
Lebesgue measure; the arbitrary chart-basis Haar normalization cancels. -/
theorem planar_riemannian_volume_density
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ) (z : ℂ) :
    riemannianVolumeDensity (euclideanMetric (E := ℂ)) g z=
      metricCartesianAreaDensity (planarMetricCoefficients g) z := by
  have normalized (h : SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ) :
      (MeasureTheory.Measure.addHaarScalarFactor (modelHaar (E := ℂ)) volume : ℝ)*
        chartDensity h z z=metricCartesianAreaDensity (planarMetricCoefficients h) z := by
    have value := modelHaarScalarFactor_mul_chartDensity h z z Complex.orthonormalBasisOneI
    rw [TangentBundle.symmL_model_space] at value
    let B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := h.inner z
    change (MeasureTheory.Measure.addHaarScalarFactor (modelHaar (E := ℂ)) volume : ℝ)*
      chartDensity h z z=Real.sqrt (Matrix.of (fun i j : Fin 2 =>
        B (Complex.orthonormalBasisOneI i) (Complex.orthonormalBasisOneI j))).det at value
    have symmetric : B I (1:ℂ)=B (1:ℂ) I := h.symm z I (1:ℂ)
    change (MeasureTheory.Measure.addHaarScalarFactor (modelHaar (E := ℂ)) volume : ℝ)*
      chartDensity h z z=Real.sqrt (B 1 1*B I I-(B 1 I)^2)
    simpa [Matrix.det_fin_two,Complex.coe_orthonormalBasisOneI,symmetric,pow_two] using value
  have euclideanDensity : metricCartesianAreaDensity
      (planarMetricCoefficients (euclideanMetric (E := ℂ))) z=1 := by
    change Real.sqrt (inner ℝ (1:ℂ) 1*inner ℝ I I-(inner ℝ (1:ℂ) I)^2)=1
    simp [real_inner_eq_re_inner]
  have euclideanNormalized := normalized (euclideanMetric (E := ℂ))
  rw [euclideanDensity] at euclideanNormalized
  rw [riemannianVolumeDensity_apply_of_mem_chart_source _ _ z (mem_chart_source ℂ z)]
  apply (div_eq_iff (chartDensity_pos (euclideanMetric (E := ℂ)) z (mem_chart_source ℂ z)).ne').mpr
  calc
    chartDensity g z z=chartDensity g z z*
        ((MeasureTheory.Measure.addHaarScalarFactor (modelHaar (E := ℂ)) volume : ℝ)*
          chartDensity (euclideanMetric (E := ℂ)) z z) := by rw [euclideanNormalized,mul_one]
    _ = ((MeasureTheory.Measure.addHaarScalarFactor (modelHaar (E := ℂ)) volume : ℝ)*
        chartDensity g z z)*chartDensity (euclideanMetric (E := ℂ)) z z := by ring
    _ = _ := by rw [normalized]

theorem planar_riemannian_volume
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ) :
    riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := ℂ) g=
      (volume : Measure ℂ).withDensity
        (fun z => ENNReal.ofReal (metricCartesianAreaDensity (planarMetricCoefficients g) z)) := by
  rw [riemannianVolumeMeasure_eq_withDensity (euclideanMetric (E := ℂ)) g,
    riemannianVolumeMeasure_euclideanMetric]
  congr 1
  funext z
  rw [planar_riemannian_volume_density]

/-- Integration against the canonical Riemannian volume is exactly the
coordinate integral weighted by the actual square-root determinant. -/
theorem planar_riemannian_integral (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ) (f : ℂ → ℝ) :
    (∫ z,f z ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := ℂ) g)=
      ∫ z,metricCartesianAreaDensity (planarMetricCoefficients g) z*f z := by
  rw [planar_riemannian_volume]
  have continuousDensity : Continuous (fun z => metricCartesianAreaDensity (planarMetricCoefficients g) z) := by
    simp_rw [←planar_riemannian_volume_density]
    exact (riemannianVolumeDensity_contMDiff (euclideanMetric (E := ℂ)) g).continuous
  have measurableDensity : Measurable (fun z => ENNReal.ofReal
      (metricCartesianAreaDensity (planarMetricCoefficients g) z)) :=
    ENNReal.measurable_ofReal.comp continuousDensity.measurable
  rw [integral_withDensity_eq_integral_toReal_smul measurableDensity
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [metricCartesianAreaDensity,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),smul_eq_mul]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.planar_riemannian_integral
