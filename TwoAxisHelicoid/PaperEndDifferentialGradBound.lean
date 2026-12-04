import TwoAxisHelicoid.PaperPullbackEndIntegrability
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.PointwiseInner.Bounds
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex Bundle Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped ContDiff Manifold RealInnerProductSpace TwoAxisHelicoid.PlateauOperators
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem end_square_opNorm_of_vector_bound (D:ℂ→L[ℝ]ℝ) {K:ℝ} (kp:0≤K)
    (b:∀v,(D v)^2≤K*‖v‖^2):‖D‖^2≤K:=by
  have norm:‖D‖≤Real.sqrt K:=by
    apply D.opNorm_le_bound (Real.sqrt_nonneg K)
    intro v
    have non:0≤Real.sqrt K*‖v‖:=by positivity
    rw [Real.norm_eq_abs]
    have le:=b v
    have prod:(Real.sqrt K*‖v‖)^2=K*‖v‖^2:=by rw [mul_pow,Real.sq_sqrt kp]
    nlinarith [sq_abs (D v)]
  nlinarith [Real.sq_sqrt kp,norm_nonneg D,Real.sqrt_nonneg K]

theorem end_norm_derivative_of_metric (M:Type*) [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (φ:ℂ→M) (f:M→ℝ) {z:ℂ} (dφ:MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) φ z)
    (df:MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) f (φ z))
    {factor:ℝ} (lp:0≤factor)
    (metric:∀v:ℂ,g.inner (φ z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) φ z v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) φ z v)=factor*‖v‖^2):
    ‖fderiv ℝ (f ∘ φ) z‖^2≤factor*normGradSqFun g f (φ z):=by
  let q:=φ z
  let D:=mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) φ z
  have chain:=mfderiv_comp z df dφ
  rw [mfderiv_eq_fderiv] at chain
  apply end_square_opNorm_of_vector_bound _ (mul_nonneg lp (normGradSqFun_nonneg g f q))
  intro v
  have der:fderiv ℝ (f ∘ φ) z v=g.inner q (gradFun g f q) (D v):=by
    exact (congrArg (fun L:TangentSpace 𝓘(ℝ,ℂ) z→L[ℝ]TangentSpace 𝓘(ℝ,ℝ) ((f ∘ φ) z)=>L v) chain).trans (inner_gradFun g f q (D v)).symm
  rw [der]
  have cs:=g.metric_inner_cauchy_schwarz_sq q (gradFun g f q) (D v)
  change _≤normGradSqFun g f q*g.inner q (D v) (D v) at cs
  calc
    _ ≤ _:=cs
    _ = _:=by rw [show g.inner q (D v) (D v)=factor*‖v‖^2 from metric v];ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.end_norm_derivative_of_metric
