import TwoAxisHelicoid.PlanarRiemannianVolume
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Integration.Measure.Parametric.Evaluation
import TwoAxisHelicoid.TwoAxisLeafDoubleSheet
namespace TwoAxisHelicoid.Paper
open Complex Matrix Function Set MeasureTheory Manifold Bundle Filter Topology
open scoped Topology Manifold ContDiff ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
noncomputable section

/-- Ordinary Lebesgue-coordinate normalization of the true Riemannian
parameter density of any surface, in the usual real and imaginary unit
vectors of the complex parameter plane. -/
theorem complex_parameter_density_in_orthonormal_coordinates {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (q:ℂ→M) (z:ℂ):
    (Measure.addHaarScalarFactor (modelHaar (E:=ℂ)) volume:ℝ)*paramDensity (I:=𝓘(ℝ,ℂ)) g q z=
      let D:=mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) q z
      Real.sqrt (g.inner (q z) (D (1:ℂ)) (D (1:ℂ))*g.inner (q z) (D I) (D I)-(g.inner (q z) (D (1:ℂ)) (D I))^2):=by
  let D:=mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) q z
  let B:LinearMap.BilinForm ℝ ℂ:=(g.inner (q z)).toBilinForm.comp D.toLinearMap D.toLinearMap
  let e:=Complex.orthonormalBasisOneI
  have h:=modelHaarScalarFactor_mul_sqrt_det_toMatrix B e
  have left:LinearMap.BilinForm.toMatrix (chartModelBasis ℂ) B=paramGramMatrix (I:=𝓘(ℝ,ℂ)) g q z:=by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply,paramGramMatrix_apply]
    rfl
  have right:LinearMap.BilinForm.toMatrix e.toBasis B=Matrix.of (fun i j:Fin 2=>g.inner (q z) (D (e i)) (D (e j))):=by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  rw [left,right] at h
  have symm:=g.symm (q z) (D I) (D (1:ℂ))
  simpa only [paramDensity_apply,Matrix.det_fin_two,Matrix.of_apply,e,Complex.coe_orthonormalBasisOneI,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.head_cons,symm,pow_two] using h

/-- A chart with physical tangent speed at most b has Riemannian
parameter density bounded by b squared, after the single fixed model
Haar normalization. No conformality of this parameter is needed. -/
theorem physical_parameter_density_le_of_two_tangent_speeds {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (q:ℂ→M) (z:ℂ)
    (T:ℂ→L[ℝ]E3) (metric:∀ u v,g.inner (q z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) q z u)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) q z v)=inner ℝ (T u) (T v))
    {b:ℝ} (first:‖T 1‖≤b) (second:‖T I‖≤b):
    (Measure.addHaarScalarFactor (modelHaar (E:=ℂ)) volume:ℝ)*paramDensity (I:=𝓘(ℝ,ℂ)) g q z≤b^2:=by
  rw [complex_parameter_density_in_orthonormal_coordinates]
  dsimp only
  erw [metric (1:ℂ) (1:ℂ),metric I I,metric (1:ℂ) I,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨sq_nonneg _,?_⟩
  have bp:0≤b:=(norm_nonneg _).trans first
  have h:‖T 1‖^2*‖T I‖^2≤b^2*b^2:=mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) first 2)
    (pow_le_pow_left₀ (norm_nonneg _) second 2) (sq_nonneg _) (sq_nonneg _)
  nlinarith only [h,sq_nonneg (inner ℝ (T 1) (T I))]
end
end TwoAxisHelicoid.Paper
