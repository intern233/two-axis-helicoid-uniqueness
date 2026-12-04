import TwoAxisHelicoid.PaperSpinCauchyApproximateIdentity
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology MeasureTheory Metric
open scoped Topology ContDiff ComplexConjugate

theorem spinDbar_continuous_compact {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (supp : HasCompactSupport f) :
    Continuous (spinDbar f) ∧ HasCompactSupport (spinDbar f) := by
  have cont (v : ℂ) := (hf.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y:=v))
  have support (v : ℂ) := supp.fderiv_apply (𝕜:=ℝ) v
  constructor
  · exact ((cont 1).add (continuous_const.mul (cont I))).div_const _
  · have mulI : HasCompactSupport (fun z=>I*fderiv ℝ f z I) := (support I).mul_left
    have plus := (support 1).add mulI
    change HasCompactSupport (fun z=>(fderiv ℝ f z 1+I*fderiv ℝ f z I)/2)
    simpa only [div_eq_mul_inv,Pi.mul_apply,Pi.add_apply,Pi.mul_def,Pi.add_def] using (plus.mul_right (f':=fun _=>(2:ℂ)⁻¹))

theorem spinCauchyInverseNorm_locallyIntegrable :
    LocallyIntegrable (fun z : ℂ => ‖z‖⁻¹) volume := by
  apply locallyIntegrable_of_norm_le_rpow (C:=1) (α:=1) (by simp) (by simp)
  · apply ae_of_all
    intro z
    simp [Real.rpow_neg (norm_nonneg _)]
  · exact continuous_norm.measurable.inv.aestronglyMeasurable

theorem spinCauchyKernel_le_inverse_norm {eps : ℝ} (pos : 0<eps) (z : ℂ) :
    ‖spinCauchyKernel eps z‖ ≤ ‖z‖⁻¹ := by
  by_cases hz : z=0
  · simp [hz,spinCauchyKernel]
  · have hp : 0<‖z‖ := norm_pos_iff.mpr hz
    have hd : 0<‖z‖^2+eps := by positivity
    have den : z*conj z+eps = ((‖z‖^2+eps : ℝ):ℂ) := by simp [Complex.mul_conj']
    rw [spinCauchyKernel,norm_div,Complex.norm_conj,den,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
    rw [div_le_iff₀ hd]
    field_simp
    nlinarith

theorem spinCauchyKernel_limit (z : ℂ) :
    Tendsto (fun r : ℝ=>spinCauchyKernel (r^2) z) (𝓝[>] 0) (𝓝 z⁻¹) := by
  by_cases hz : z=0
  · simp [hz,spinCauchyKernel]
  · have nz : z*conj z ≠ 0 := mul_ne_zero hz (by simpa using hz)
    have lim : Tendsto (fun r : ℝ=>z*conj z+((r^2:ℝ):ℂ)) (𝓝[>] 0) (𝓝 (z*conj z)) := by
      have cont : Continuous (fun r : ℝ=>z*conj z+((r^2:ℝ):ℂ)) := by fun_prop
      simpa using (cont.continuousAt (x:=0)).continuousWithinAt.tendsto
    have hc : conj z ≠ 0 := by simpa using hz
    have eq : conj z/(z*conj z) = z⁻¹ := by field_simp [hc]
    rw [← eq]
    exact tendsto_const_nhds.div lim nz

/-- The locally integrable kernel 1/z satisfies d-bar(1/z)=π δ₀ as an actual
weak identity on compactly supported C¹ functions. -/
theorem spinCauchyFundamentalSolution (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f) (supp : HasCompactSupport f) :
    (∫ z, z⁻¹ * spinDbar f z) = -(Real.pi • f 0) := by
  obtain ⟨cD,sD⟩ := spinDbar_continuous_compact hf supp
  have identity (r : ℝ) (hr : 0<r) :
      (∫ z,spinCauchyKernel (r^2) z * spinDbar f z) = -(∫ z,spinCauchyDensity (r^2) z • f z) := by
    have pos : 0<r^2 := sq_pos_of_pos hr
    have smooth := spinCauchyKernel_smooth (r^2) pos
    have test : ContDiff ℝ 1 (fun z=>spinCauchyKernel (r^2) z*f z) := (smooth.of_le (by simp)).mul hf
    have supp' : HasCompactSupport (fun z=>spinCauchyKernel (r^2) z*f z) := supp.mul_left
    have law := spinDbar_stokes test supp'
    have intA : Integrable (fun z=>spinCauchyKernel (r^2) z * spinDbar f z) :=
      (smooth.continuous.mul cD).integrable_of_hasCompactSupport sD.mul_left
    have intB : Integrable (fun z=>spinCauchyDensity (r^2) z • f z) :=
      ((spinCauchyDensity_continuous pos).smul hf.continuous).integrable_of_hasCompactSupport supp.smul_left
    have diff (z : ℂ) : spinDbar (fun w=>spinCauchyKernel (r^2) w*f w) z =
        spinCauchyKernel (r^2) z * spinDbar f z + spinCauchyDensity (r^2) z • f z := by
      rw [spinDbar_product (smooth.differentiable (by simp) _) (hf.differentiable one_ne_zero _),
        spinCauchyKernel_dbar _ pos,Complex.real_smul,mul_comm (f z)]
    rw [funext diff,integral_add intA intB] at law
    exact eq_neg_of_add_eq_zero_left law
  have lim : Tendsto (fun r : ℝ=>∫ z,spinCauchyKernel (r^2) z*spinDbar f z) (𝓝[>] 0)
      (𝓝 (∫ z : ℂ,z⁻¹*spinDbar f z)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z : ℂ=>‖z‖⁻¹*‖spinDbar f z‖)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact ((spinCauchyKernel_smooth _ (sq_pos_of_pos hr)).continuous.mul cD).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact ae_of_all _ (fun z=>by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (spinCauchyKernel_le_inverse_norm (sq_pos_of_pos hr) z) (norm_nonneg _))
    · exact spinCauchyInverseNorm_locallyIntegrable.integrable_smul_right_of_hasCompactSupport cD.norm sD.norm
    · exact ae_of_all _ (fun z=>(spinCauchyKernel_limit z).mul tendsto_const_nhds)
  apply tendsto_nhds_unique lim
  apply (spinCauchyDensity_approximate_identity f hf.continuous supp).neg.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr using (identity r hr).symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCauchyInverseNorm_locallyIntegrable
#print axioms TwoAxisHelicoid.Paper.spinCauchyKernel_limit
#print axioms TwoAxisHelicoid.Paper.spinCauchyFundamentalSolution
