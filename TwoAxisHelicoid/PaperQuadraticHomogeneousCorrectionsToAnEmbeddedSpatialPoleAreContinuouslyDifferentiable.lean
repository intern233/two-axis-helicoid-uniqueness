import TwoAxisHelicoid.PaperSpatialPolePlusRegular

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology
open scoped Topology ComplexConjugate

/-- Every degree-two homogeneous function that is continuously differentiable
away from the origin is continuously differentiable across the origin. -/
theorem quadratic_homogeneous_complex_plane_function_is_continuously_differentiable
    {F : ℂ → ℂ} (zero : F 0=0) (smooth : ∀ z≠0, ContDiffAt ℝ 1 F z)
    (hom : ∀ (t : ℝ), 0<t → ∀ z, F (t • z)=t^2 • F z) : ContDiff ℝ 1 F := by
  let D := fderiv ℝ F
  have diff {z : ℂ} (h : z≠0) := (smooth z h).differentiableAt (by decide)
  have scale (t : ℝ) (ht : 0<t) (q : ℂ) (hq : q≠0) : D (t • q)=t • D q := by
    have d1 := (diff (smul_ne_zero ht.ne' hq)).hasFDerivAt.comp q ((hasFDerivAt_id (𝕜:=ℝ) q).const_smul t)
    have d2 := (diff hq).hasFDerivAt.const_smul (t^2)
    have eq := d1.unique (d2.congr_of_eventuallyEq (Eventually.of_forall (hom t ht)))
    ext v
    have e := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) eq
    change D (t • q) (t • v) = t^2 • D q v at e
    rw [map_smul,pow_two,mul_smul] at e
    exact smul_right_injective (ℂ) ht.ne' e
  have n1 (z : ℂ) (hz : z∈sphere (0:ℂ) 1) : z≠0 :=
    norm_pos_iff.mp ((mem_sphere_zero_iff_norm.mp hz).symm ▸ zero_lt_one)
  obtain ⟨B,bound⟩ := (isCompact_sphere (0:ℂ) 1).exists_bound_of_continuousOn
    (f:=F) (fun z hz => (smooth z (n1 z hz)).continuousAt.continuousWithinAt)
  obtain ⟨C,derBound⟩ := (isCompact_sphere (0:ℂ) 1).exists_bound_of_continuousOn
    (f:=D) (fun z hz => ((smooth z (n1 z hz)).continuousAt_fderiv (by decide)).continuousWithinAt)
  have estimates (z : ℂ) (nz : z≠0) : ‖F z‖≤‖z‖^2*B ∧ ‖D z‖≤‖z‖*C := by
    let q := ‖z‖⁻¹ • z
    have pos := norm_pos_iff.mpr nz
    have size : ‖q‖=1 := by
      rw [show q=‖z‖⁻¹ • z from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']
    have hq := mem_sphere_zero_iff_norm.mpr size
    have back : ‖z‖ • q=z := by rw [show q=‖z‖⁻¹ • z from rfl,smul_smul,mul_inv_cancel₀ pos.ne',one_smul]
    constructor
    · calc
        ‖F z‖= ‖z‖^2 * ‖F q‖ := by nth_rw 1 [←back];rw [hom _ pos,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        _ ≤ _ := mul_le_mul_of_nonneg_left (bound q hq) (sq_nonneg _)
    · calc
        ‖D z‖= ‖z‖ * ‖D q‖ := by nth_rw 1 [←back];rw [scale _ pos _ (n1 _ hq),norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
        _ ≤ _ := mul_le_mul_of_nonneg_left (derBound q hq) pos.le
  have d0 : HasFDerivAt F (0 : ℂ →L[ℝ] ℂ) 0 := by
    rw [hasFDerivAt_iff_tendsto]
    simp only [zero,sub_zero,zero_apply]
    have lim : Tendsto (fun z : ℂ => ‖z‖*B) (𝓝 0) (𝓝 0) := by
      simpa only [norm_zero,zero_mul] using (continuous_norm.continuousAt (x:=(0:ℂ))).tendsto.mul_const B
    apply squeeze_zero' (.of_forall fun z => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) _ lim
    apply Eventually.of_forall
    intro z
    by_cases nz : z=0
    · simp [nz]
    have h := mul_le_mul_of_nonneg_left (estimates z nz).1 (inv_nonneg.mpr (norm_nonneg z))
    rwa [show ‖z‖⁻¹*(‖z‖^2*B)=‖z‖*B by field_simp] at h
  apply contDiff_one_iff_fderiv.mpr
  refine ⟨fun z => ?_,continuous_iff_continuousAt.mpr fun z => ?_⟩
  · by_cases h : z=0
    · exact h ▸ d0.differentiableAt
    · exact diff h
  · by_cases h : z=0
    · subst z
      change Tendsto D (𝓝 0) (𝓝 (D 0))
      rw [show D 0=0 from d0.fderiv,tendsto_zero_iff_norm_tendsto_zero]
      have lim : Tendsto (fun z : ℂ => ‖z‖*C) (𝓝 0) (𝓝 0) := by
        simpa only [norm_zero,zero_mul] using (continuous_norm.continuousAt (x:=(0:ℂ))).tendsto.mul_const C
      apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) (.of_forall fun z => ?_) lim
      by_cases zz : z=0
      · simp [zz,D,d0.fderiv]
      · exact (estimates z zz).2
    · exact (smooth z h).continuousAt_fderiv (by decide)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quadratic_homogeneous_complex_plane_function_is_continuously_differentiable
