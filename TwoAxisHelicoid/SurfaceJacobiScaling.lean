import TwoAxisHelicoid.IntrinsicJacobiPullback
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Scaling
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Integration.Measure.VolumeDensity
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex MeasureTheory
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
  DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M]

theorem surface_chartDensity_scale
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {c : ℝ} (positive : 0<c) (p q : M) :
    chartDensity (scaleMetric c positive g) p q=c*chartDensity g p q := by
  have gram : chartGramMatrix (scaleMetric c positive g) p q=c • chartGramMatrix g p q := by
    ext i j
    exact scaleMetric_inner c positive g q _ _
  unfold chartDensity
  rw [gram,Matrix.det_smul]
  simp only [Fintype.card_fin,Complex.finrank_real_complex]
  rw [Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq positive.le]

theorem surface_gradFun_scale
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {c : ℝ} (positive : 0<c) (f : M → ℝ) (p : M) :
    gradFun (scaleMetric c positive g) f p=c⁻¹ • gradFun g f p := by
  apply metricFlatLinear_injective (scaleMetric c positive g) p
  ext v
  change (scaleMetric c positive g).inner p (gradFun (scaleMetric c positive g) f p) v=
    (scaleMetric c positive g).inner p (c⁻¹ • gradFun g f p) v
  rw [inner_gradFun,←inner_gradFun g f p v,scaleMetric_inner]
  simp only [map_smul,_root_.smul_apply,smul_eq_mul]
  rw [←mul_assoc,mul_inv_cancel₀ positive.ne',one_mul]

theorem surface_normGradSqFun_scale
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {c : ℝ} (positive : 0<c) (f : M → ℝ) (p : M) :
    normGradSqFun (scaleMetric c positive g) f p=c⁻¹*normGradSqFun g f p := by
  simp only [normGradSqFun,surface_gradFun_scale g positive,scaleMetric_inner,
    map_smul,_root_.smul_apply,smul_eq_mul]
  field_simp

variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem surface_volumeDensity_scale
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {c : ℝ} (positive : 0<c) (p : M) :
    riemannianVolumeDensity g (scaleMetric c positive g) p=c := by
  rw [riemannianVolumeDensity_apply_of_mem_chart_source g _ p (mem_chart_source ℂ p),
    surface_chartDensity_scale g positive]
  exact mul_div_cancel_right₀ c (chartDensity_pos g p (mem_chart_source ℂ p)).ne'

/-- In two dimensions the actual intrinsic Jacobi form is invariant
under a constant metric dilation, with the potential scaled inversely.
The canonical Riemannian volume factor is proved, not assumed. -/
theorem surface_intrinsicJacobiEnergy_scale
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {c : ℝ} (positive : 0<c) (V u : M → ℝ) :
    intrinsicJacobiEnergy (scaleMetric c positive g) (fun x => c⁻¹*V x) u=
      intrinsicJacobiEnergy g V u := by
  unfold intrinsicJacobiEnergy
  rw [integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul g (scaleMetric c positive g)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [surface_volumeDensity_scale g positive,surface_normGradSqFun_scale g positive,smul_eq_mul]
  field_simp

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.surface_intrinsicJacobiEnergy_scale
