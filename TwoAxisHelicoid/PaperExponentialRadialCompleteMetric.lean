import TwoAxisHelicoid.PaperHalfspaceHeightMetric

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Manifold Bundle
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Metric
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The original complete radius-rescaled metric remains complete when multiplied by exp(2b|X|²), for b nonnegative. This step compares the actual quadratic forms. -/
theorem complete_exponential_radial_metric {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (X:M→E3) (smooth:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X) (away:∀ q,X q≠0)
    (g rad:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (full:RiemannianMetricComplete rad)
    (form:∀ q v w,rad.inner q v w=(‖X q‖^2)⁻¹*g.inner q v w) {b:ℝ} (bn:0≤b):
    ∃ k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M,RiemannianMetricComplete k ∧
      ∀ q v w,k.inner q v w=Real.exp (2*(b*‖X q‖^2-Real.log ‖X q‖))*g.inner q v w := by
  let U:=fun q=>b*‖X q‖^2
  have sf:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ U:=by
    intro q
    have sd:ContDiffAt ℝ ∞ (fun z:E3=>b*‖z‖^2) (X q):=contDiffAt_const.mul ((contDiffAt_id.norm ℝ (away q)).pow 2)
    exact sd.contMDiffAt.comp q (smooth q)
  let k:=conformalMetricOfContDiff rad U sf
  refine ⟨k,RiemannianMetricComplete.of_lower full (c:=1) zero_lt_one ?_,?_⟩
  · intro q v
    rw [conformalMetricOfContDiff_inner]
    have e:1≤Real.exp (2*U q):=Real.one_le_exp (mul_nonneg (by norm_num) (mul_nonneg bn (sq_nonneg _)))
    have nn:0≤rad.inner q v v:=by
      by_cases hv:v=0
      · simp [hv]
      · exact (rad.pos q v hv).le
    simpa only [one_mul] using mul_le_mul_of_nonneg_right e nn
  · intro q v w
    rw [conformalMetricOfContDiff_inner,form,mul_sub,Real.exp_sub]
    have e:Real.exp (2*Real.log ‖X q‖)=‖X q‖^2:=by
      rw [two_mul,Real.exp_add,Real.exp_log (norm_pos_iff.mpr (away q)),sq]
    rw [e]
    dsimp only [U]
    ring

end TwoAxisHelicoid.Paper
