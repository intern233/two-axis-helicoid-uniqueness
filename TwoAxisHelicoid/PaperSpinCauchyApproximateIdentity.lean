import TwoAxisHelicoid.PaperSpinCauchyDensityMass
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology MeasureTheory Metric
open scoped Topology

theorem spinCauchyDensity_nonneg {eps : ℝ} (pos : 0≤eps) (z : ℂ) : 0 ≤ spinCauchyDensity eps z :=
  div_nonneg pos (sq_nonneg _)

theorem spinCauchyDensity_continuous {eps : ℝ} (pos : 0<eps) : Continuous (spinCauchyDensity eps) := by
  unfold spinCauchyDensity
  fun_prop (disch:=intro; positivity)

/-- After rescaling, all integrals have the same integrable weight. -/
theorem spinCauchyDensity_change_scale (f : ℂ → ℂ) (r : ℝ) (pos : 0<r) :
    (∫ z, spinCauchyDensity (r^2) z • f z) = ∫ z, spinCauchyDensity 1 z • f (r • z) := by
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ) (fun z=>spinCauchyDensity (r^2) z • f z) r (hR:=pos.le)
  have dim := Complex.finrank_real_complex
  simp only [dim,spinCauchyDensity_dilate r pos,mul_smul,integral_smul] at h
  have nz : (r^2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ pos.ne')
  exact ((smul_right_injective _ nz) h).symm

/-- The regularized Cauchy kernels converge to π times the point mass on every
continuous compactly supported complex test function. -/
theorem spinCauchyDensity_approximate_identity (f : ℂ → ℂ) (hf : Continuous f) (supp : HasCompactSupport f) :
    Tendsto (fun r : ℝ=>∫ z, spinCauchyDensity (r^2) z • f z) (𝓝[>] (0:ℝ)) (𝓝 (Real.pi • f 0)) := by
  obtain ⟨C,bound⟩ := hf.bounded_above_of_compact_support supp
  let F (r : ℝ) (z : ℂ) := spinCauchyDensity 1 z • f (r • z)
  let g (z : ℂ) := spinCauchyDensity 1 z • f 0
  have int := (spinCauchyDensity_mass 1 zero_lt_one).1
  have lim : Tendsto (fun r=>∫ z,F r z) (𝓝[>] (0:ℝ)) (𝓝 (∫ z,g z)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z=>spinCauchyDensity 1 z*C)
    · exact Eventually.of_forall (fun r=>((spinCauchyDensity_continuous zero_lt_one).smul
        (hf.comp (continuous_const_smul r))).aestronglyMeasurable)
    · apply Eventually.of_forall
      intro r
      apply ae_of_all
      intro z
      change ‖spinCauchyDensity 1 z • f (r • z)‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (spinCauchyDensity_nonneg zero_le_one _)]
      exact mul_le_mul_of_nonneg_left (bound _) (spinCauchyDensity_nonneg zero_le_one _)
    · exact int.mul_const C
    · apply ae_of_all
      intro z
      have arg : Tendsto (fun r : ℝ=>r • z) (𝓝[>] 0) (𝓝 0) := by
        have c : Continuous (fun r : ℝ=>r • z) := by fun_prop
        simpa only [zero_smul] using c.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))
      exact tendsto_const_nhds.smul (hf.continuousAt.tendsto.comp arg)
  have mass : (∫ z,g z) = Real.pi • f 0 := by
    change (∫ z, spinCauchyDensity 1 z • f 0) = _
    rw [integral_smul_const,(spinCauchyDensity_mass 1 zero_lt_one).2]
  rw [mass] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (spinCauchyDensity_change_scale f r hr).symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCauchyDensity_change_scale
#print axioms TwoAxisHelicoid.Paper.spinCauchyDensity_approximate_identity
