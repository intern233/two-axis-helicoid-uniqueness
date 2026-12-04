import TwoAxisHelicoid.PaperRadialBallsInsidePuncturedComponents
import TwoAxisHelicoid.PaperIntrinsicDifferentialLipschitz
import TwoAxisHelicoid.PaperLeafRadialMetricAtAnyPoint
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Bundle Manifold
open scoped Topology ContDiff Manifold ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Metric
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The actual radial metric on a bounded part of a Euclidean immersion.
The inclusion into the original induced surface metric is Lipschitz
with constant the radius of the outer ball. -/
theorem radial_metric_on_bounded_physical_part
    {M T:Type*} [TopologicalSpace M] [TopologicalSpace T] [ChartedSpace ℂ M] [ChartedSpace ℂ T]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] [IsManifold 𝓘(ℝ,ℂ) ∞ T] [T2Space M] [T2Space T]
    [PreconnectedSpace M] [PreconnectedSpace T]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) T) (i:M→T) (loc:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ i)
    (X:M→E3) (sm:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X) (nz:∀ p,X p≠0) (C:ℝ≥0) (size:∀ p,‖X p‖≤C)
    (ind:∀ p (v:TangentSpace 𝓘(ℝ,ℂ) p),(localPullMetric g i loc).inner p v v=‖mvfderiv 𝓘(ℝ,ℂ) X p v‖^2) :
    ∃ k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M,
      (∀ p v w,k.inner p v w=(‖X p‖^2)⁻¹*(localPullMetric g i loc).inner p v w) ∧
      (∀ p v,Real.sqrt (k.inner p v v)=‖mvfderiv 𝓘(ℝ,ℂ) X p v‖/‖X p‖) ∧
      (letI:=intrinsicSurfaceMetric k;letI:=intrinsicSurfaceMetric g; LipschitzWith C i) := by
  let f:=fun p:M=> -Real.log ‖X p‖
  have sf:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ f:=by
    intro p
    have hf:ContDiffAt ℝ ∞ (fun y:E3=> -Real.log ‖y‖) (X p):=((contDiffAt_id.norm ℝ (nz p)).log (norm_ne_zero_iff.mpr (nz p))).neg
    exact hf.contMDiffAt.comp p (sm p)
  let k:=conformalMetricOfContDiff (localPullMetric g i loc) f sf
  have form (p:M) (v w:TangentSpace 𝓘(ℝ,ℂ) p):k.inner p v w=(‖X p‖^2)⁻¹*(localPullMetric g i loc).inner p v w:=by
    rw [conformalMetricOfContDiff_inner]
    change Real.exp (2*(-Real.log ‖X p‖))*_=(‖X p‖^2)⁻¹*_
    rw [two_mul,Real.exp_add,Real.exp_neg,Real.exp_log (norm_pos_iff.mpr (nz p)),sq,mul_inv]
  have speed (p:M) (v:TangentSpace 𝓘(ℝ,ℂ) p):Real.sqrt (k.inner p v v)=‖mvfderiv 𝓘(ℝ,ℂ) X p v‖/‖X p‖:=by
    rw [form,ind,Real.sqrt_mul (inv_nonneg.mpr (sq_nonneg _)),Real.sqrt_inv,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _),div_eq_inv_mul]
  refine ⟨k,form,speed,intrinsic_map_lipschitz_of_differential k g i (loc.contMDiff.of_le (by simp)) C ?_⟩
  intro p v
  rw [←localPullMetric_inner g i loc p v v,ind,Real.sqrt_sq (norm_nonneg _),speed]
  let a:=‖mvfderiv 𝓘(ℝ,ℂ) X p v‖
  have b:0<‖X p‖:=norm_pos_iff.mpr (nz p)
  change a≤(C:ℝ)*(a/‖X p‖)
  have h:=mul_le_mul_of_nonneg_right (size p) (div_nonneg (show 0≤a from norm_nonneg (mvfderiv 𝓘(ℝ,ℂ) X p v)) b.le)
  calc a=‖X p‖*(a/‖X p‖):=by field_simp
       _ ≤ _:=h

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.radial_metric_on_bounded_physical_part
