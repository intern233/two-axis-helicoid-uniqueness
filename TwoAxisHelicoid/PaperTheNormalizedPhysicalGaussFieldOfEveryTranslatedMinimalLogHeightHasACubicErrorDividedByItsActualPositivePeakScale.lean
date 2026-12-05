import TwoAxisHelicoid.PaperTheActualCartesianGaussSlopeOnAUnitLogDiskSatisfiesLinearGradientAndCubicCauchyRiemannBoundsDirectlyFromItsMinimalLogHeightAndAUniformPhysicalSlopeBound
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Metric Topology
open scoped Topology ComplexConjugate ContDiff

def normalizedPhysicalLogGauss (h : ℂ → ℝ) (a : ℂ) (b : ℝ) (z : ℂ) : ℂ :=
  b⁻¹ • conj (utsMgGauss (materialCartesianSlopeOfLogHeight h 1 (z+a)))

theorem normalized_physical_log_gauss_norm_le (h : ℂ → ℝ) (a z : ℂ) {b : ℝ} (hb : 0 < b) :
    ‖normalizedPhysicalLogGauss h a b z‖ ≤ ‖materialCartesianSlopeOfLogHeight h 1 (z+a)‖ / b := by
  let p := materialCartesianSlopeOfLogHeight h 1 (z+a)
  have hn : ‖utsMgGauss p‖ ≤ ‖p‖ := by
    simpa only [show utsMgGauss 0=0 by simp [utsMgGauss], sub_zero] using uts_mg_gauss_lipschitz p 0
  unfold normalizedPhysicalLogGauss
  rw [norm_smul, Complex.norm_conj, Real.norm_of_nonneg (inv_nonneg.mpr hb.le), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hb.le)

/-- Both estimates use the positive peak scale of the same physical field. -/
theorem normalized_physical_log_gauss_local_jet (h : ℂ → ℝ) (a z : ℂ) {b M : ℝ} (hb : 0 < b) (small : M ≤ 1/3)
    (data : ∀ w ∈ ball (z+a) 1, ContDiffAt ℝ ∞ h w ∧ coordinateMeanCurvature (logarithmicGraph h) w = 0 ∧
      ‖materialCartesianSlopeOfLogHeight h 1 w‖ ≤ M) :
    let F := normalizedPhysicalLogGauss h a b
    ContDiffAt ℝ 1 F z ∧ ‖fderiv ℝ F z‖ ≤ 4096*M/b ∧
      ‖I*fderiv ℝ F z 1 - fderiv ℝ F z I‖ ≤ 8192*M^3/b := by
  intro F
  let G := fun w => conj (utsMgGauss (materialCartesianSlopeOfLogHeight h 1 w))
  obtain ⟨smooth, grad, err⟩ := the_canonical_cartesian_gauss_map_of_a_true_minimal_log_height_on_a_unit_disk_has_linear_first_derivative_and_cubic_antiholomorphic_error_at_its_center h (z+a) small data
  have c : ContDiffAt ℝ 1 (fun u => G (u+a)) z := by
    change ContDiffAt ℝ 1 (G ∘ (fun u : ℂ => u+a)) z
    have cg : ContDiffAt ℝ 1 G (z+a) := smooth
    exact cg.comp z (contDiffAt_id.add contDiffAt_const)
  have eqd : fderiv ℝ F z = b⁻¹ • fderiv ℝ G (z+a) := by
    change fderiv ℝ (fun u => b⁻¹ • G (u+a)) z = _
    rw [fderiv_fun_const_smul (c.differentiableAt one_ne_zero), fderiv_comp_add_right]
  have inv : ‖b⁻¹‖ = b⁻¹ := Real.norm_of_nonneg (inv_nonneg.mpr hb.le)
  have sc : ContDiffAt ℝ 1 F z := by
    change ContDiffAt ℝ 1 ((fun _ : ℂ => b⁻¹) • (fun u => G (u+a))) z
    exact (contDiffAt_const (c := b⁻¹)).smul c
  refine ⟨sc, ?_, ?_⟩
  · rw [eqd, norm_smul, inv, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left grad (inv_nonneg.mpr hb.le)
  · have commute (u v : ℂ) : I * (b⁻¹ • u) - b⁻¹ • v = b⁻¹ • (I*u-v) := by
      simp only [Complex.real_smul]; ring
    rw [eqd,smul_apply,smul_apply,commute,norm_smul,inv,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left err (inv_nonneg.mpr hb.le)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.normalized_physical_log_gauss_local_jet
