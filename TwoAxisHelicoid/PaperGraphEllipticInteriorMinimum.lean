import TwoAxisHelicoid.PaperStrictEllipticDiskBarrier
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped ContDiff

theorem disk_function_hessian_nonnegative_at_local_minimum (f : ℂ → ℝ) {z : ℂ}
    (smooth : ContDiffAt ℝ 2 f z) (hm : IsLocalMin f z) (v : ℂ) :
    0 ≤ fderiv ℝ (fderiv ℝ f) z v v := by
  let γ (t : ℝ) := z+t • v
  have zero : γ 0=z := by simp [γ]
  have cg : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have cv : Tendsto γ (𝓝 0) (𝓝 z) := by simpa only [zero] using cg.tendsto 0
  have m : IsLocalMin (f ∘ γ) 0 := by
    change ∀ᶠ t in 𝓝 (0:ℝ),f (γ 0) ≤ f (γ t)
    rw [zero];exact cv.eventually hm
  have ok := second_derivative_nonnegative_at_minimum (smooth.continuousAt.comp_of_eq cg.continuousAt zero) m
  have derivative : deriv (f ∘ γ) =ᶠ[𝓝 (0:ℝ)] (graphSlope f v) ∘ γ := by
    filter_upwards [cv.eventually (smooth.eventually (by norm_num))] with t h
    exact (parameter_line_hasDerivAt (v:=v) (z:=z) (t:=t) (h.differentiableAt (by simp))).deriv
  have d := graph_line_deriv ((graphSlope_smooth smooth v).differentiableAt one_ne_zero) v
  exact (derivative.deriv_eq.trans (d.deriv.trans (graphSlope_fderiv smooth v v))) ▸ ok

theorem diskGraphEllipticOperator_nonnegative_at_local_minimum (p q a b : ℝ)
    {f : ℂ → ℝ} {z : ℂ} (sf : ContDiffAt ℝ 2 f z) (m : IsLocalMin f z) :
    0 ≤ diskGraphEllipticOperator p q a b f z := by
  let D := fderiv ℝ (fderiv ℝ f) z
  have h₁ := disk_function_hessian_nonnegative_at_local_minimum f sf m 1
  have h₂ := disk_function_hessian_nonnegative_at_local_minimum f sf m I
  have h₃ := disk_function_hessian_nonnegative_at_local_minimum f sf m (q • (1:ℂ)-p • I)
  change 0 ≤ D _ _ at h₁ h₂ h₃
  have eq : D I 1 = D 1 I := (sf.isSymmSndFDerivAt (by simp)).eq I 1
  simp only [map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,smul_eq_mul,eq] at h₃
  change 0 ≤ (1+q^2)*D 1 1-2*p*q*D 1 I+(1+p^2)*D I I+
    a*fderiv ℝ f z 1+b*fderiv ℝ f z I
  rw [m.fderiv_eq_zero]
  simp only [_root_.zero_apply,mul_zero,add_zero]
  linarith only [h₁,h₂,h₃]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.diskGraphEllipticOperator_nonnegative_at_local_minimum
