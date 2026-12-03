import TwoAxisHelicoid.PaperPhysicalParameterRiemannianDensity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Filter Metric Set MeasureTheory
open scoped Manifold Topology ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A lower bound for both singular values bounds the physical area of
every parameter parallelogram, regardless of the angle between its sides. -/
theorem lower_complex_tangent_gram (T : ℂ →L[ℝ] E3) {c : ℝ} (cp : 0 < c)
    (lower : ∀ v, c*‖v‖ ≤ ‖T v‖) :
    c^2 ≤ Real.sqrt (inner ℝ (T 1) (T 1)*inner ℝ (T I) (T I) -
      (inner ℝ (T 1) (T I))^2) := by
  let a := inner ℝ (T 1) (T 1)
  let b := inner ℝ (T I) (T I)
  let d := inner ℝ (T 1) (T I)
  have ac : c ≤ ‖T 1‖ := by simpa using lower 1
  have apos : 0 < a := by
    dsimp [a]
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (cp.trans_le ac)
  have al : c^2 ≤ a := by
    dsimp [a]
    rw [real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ cp.le ac 2
  let t := d/a
  have im : 1 ≤ ‖I - t • (1:ℂ)‖ := by
    simpa [Algebra.smul_def] using abs_im_le_norm (I - t • (1:ℂ))
  have h : c ≤ ‖T (I - t • (1:ℂ))‖ :=
    (le_mul_of_one_le_right cp.le im).trans (lower _)
  have h2 := pow_le_pow_left₀ cp.le h 2
  rw [← real_inner_self_eq_norm_sq,map_sub,map_smul] at h2
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm (T I) (T 1)] at h2
  have symm : inner ℝ (T I) (T 1) = d := real_inner_comm _ _
  rw [symm] at h2
  change c^2 ≤ b-t*d-(t*d-t*(t*a)) at h2
  have ta : t*a=d := div_mul_cancel₀ _ apos.ne'
  rw [ta] at h2
  have d2 : (t*d)*a=d^2 := by calc
    _ = (t*a)*d := by ring
    _ = _ := by rw [ta];ring
  have hh := mul_le_mul_of_nonneg_right h2 apos.le
  have hmin := mul_le_mul_of_nonneg_left al (sq_nonneg c)
  have det : (c^2)^2 ≤ a*b-d^2 := by nlinarith only [hh,hmin,d2]
  exact Real.le_sqrt_of_sq_le det

theorem lower_physical_parameter_density {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (q : ℂ → M) (z : ℂ)
    (T : ℂ →L[ℝ] E3) (metric : ∀ u v, g.inner (q z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) q z u)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) q z v) = inner ℝ (T u) (T v))
    {c : ℝ} (cp : 0 < c) (lower : ∀ v, c*‖v‖ ≤ ‖T v‖) :
    c^2 ≤ (Measure.addHaarScalarFactor (modelHaar (E:=ℂ)) volume:ℝ)*paramDensity (I:=𝓘(ℝ,ℂ)) g q z := by
  rw [complex_parameter_density_in_orthonormal_coordinates]
  dsimp only
  erw [metric (1:ℂ) (1:ℂ),metric I I,metric (1:ℂ) I]
  exact lower_complex_tangent_gram T cp lower

end TwoAxisHelicoid.Paper
