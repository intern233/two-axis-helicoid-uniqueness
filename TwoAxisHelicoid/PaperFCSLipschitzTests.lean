import TwoAxisHelicoid.PaperFCSGroundStateEnergy
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Calculus.LipschitzConvolution

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter MeasureTheory Topology InnerProductSpace Laplacian Metric
open scoped Topology ContDiff NNReal

/-- The ground-state inequality extends to actual compactly supported
nonnegative Lipschitz cutoffs. The energy uses the ordinary a.e. Fréchet
derivative, and the two weights only need continuity in the domain. -/
theorem fcs_energy_on_lipschitz_tests {U : Set ℂ} (ou : IsOpen U) {A B : ℂ→ℝ}
    (ca : ContinuousOn A U) (cb : ContinuousOn B U)
    (stable : ∀ g : ℂ→ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g⊆U →
      0≤∫ z, A z*planeGradientSq g z-B z*(g z)^2)
    {f : ℂ→ℝ} {C : ℝ≥0} (lip : LipschitzWith C f) (pos : ∀ z, 0≤f z)
    (compact : HasCompactSupport f) (inside : tsupport f⊆U) :
    0≤∫ z, A z*planeGradientSq f z-B z*(f z)^2 := by
  obtain ⟨K,kc,ku,fk,g,sg,lg,gk,_,uniform,derivatives⟩ :=
    lip.exists_contDiff_nonneg_tsupport_subset_tendstoUniformly_fderiv (μ:=volume) pos compact ou inside
  let Q (v : ℂ→ℝ) := fun z => A z*planeGradientSq v z-B z*(v z)^2
  have restricted (v : ℂ→ℝ) (vk : tsupport v⊆K) : (∫ z in K, Q v z)=∫ z, Q v z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have out : z∉tsupport v := fun mem => hz (vk mem)
    simp [Q,planeGradientSq,planePartial,image_eq_zero_of_notMem_tsupport out,fderiv_of_notMem_tsupport ℝ out]
  change 0≤∫ z, Q f z
  rw [←restricted f fk]
  apply le_of_tendsto_of_tendsto (show Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0) from tendsto_const_nhds) (g:=fun n : ℕ => ∫ z in K, Q (g n) z)
  · obtain ⟨a,ba⟩ := kc.bddAbove_image ((ca.mono ku).norm)
    obtain ⟨b,bb⟩ := kc.bddAbove_image ((cb.mono ku).norm)
    obtain ⟨d,bd⟩ := compact.exists_bound_of_continuous lip.continuous
    have ev : ∀ᶠ n in atTop, ∀ z, ‖g n z‖≤d+1 := by
      filter_upwards [(Metric.tendstoUniformly_iff.mp uniform) 1 zero_lt_one] with n near z
      have tri := dist_triangle (g n z) (f z) 0
      simp only [dist_zero_right] at tri
      have eq : dist (g n z) (f z)<1 := by simpa only [dist_comm] using near z
      linarith [bd z]
    let M := a*(2*(C:ℝ)^2)+b*(d+1)^2
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : ℂ => M)
    · apply Eventually.of_forall
      intro n
      have contD (v : ℂ) : Continuous (planePartial v (g n)) :=
        ((sg n).continuous_fderiv (by simp)).clm_apply continuous_const
      exact (((ca.mono ku).mul ((contD 1).pow 2 |>.add ((contD I).pow 2)).continuousOn).sub
        ((cb.mono ku).mul ((sg n).continuous.pow 2).continuousOn)).aestronglyMeasurable kc.measurableSet
    · filter_upwards [ev] with n bound
      filter_upwards [ae_restrict_mem kc.measurableSet] with z hz
      have op := norm_fderiv_le_of_lipschitz ℝ (lg n) (x₀:=z)
      have component (v : ℂ) (unit : ‖v‖=1) : (planePartial v (g n) z)^2≤(C:ℝ)^2 := by
        have p := (fderiv ℝ (g n) z).le_opNorm v
        rw [unit,mul_one] at p
        apply (sq_le_sq).mpr
        simpa only [planePartial,←Real.norm_eq_abs,Real.norm_of_nonneg C.coe_nonneg] using p.trans op
      have c1 := component 1 norm_one
      have ci := component I norm_I
      have dim : ‖planeGradientSq (g n) z‖≤2*(C:ℝ)^2 := by
        rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [planeGradientSq]; positivity : 0≤planeGradientSq (g n) z)]
        dsimp only [planeGradientSq]
        linarith
      have sqb : ‖(g n z)^2‖≤(d+1)^2 := by rw [norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) (bound z) 2
      have ta := mul_le_mul (ba (mem_image_of_mem _ hz)) dim (norm_nonneg _) ((norm_nonneg _).trans (ba (mem_image_of_mem _ hz)))
      have tb := mul_le_mul (bb (mem_image_of_mem _ hz)) sqb (norm_nonneg _) ((norm_nonneg _).trans (bb (mem_image_of_mem _ hz)))
      exact (norm_sub_le _ _).trans (by simpa only [norm_mul] using add_le_add ta tb)
    · exact integrableOn_const kc.measure_ne_top
    · filter_upwards [ae_restrict_of_ae derivatives] with z dz
      have d (v : ℂ) : Tendsto (fun n => planePartial v (g n) z) atTop (𝓝 (planePartial v f z)) :=
        (ContinuousLinearMap.apply ℝ ℝ v).continuous.continuousAt.tendsto.comp dz
      exact (tendsto_const_nhds.mul (((d 1).pow 2).add ((d I).pow 2))).sub
        (tendsto_const_nhds.mul ((uniform.tendsto_at z).pow 2))
  · apply Eventually.of_forall
    intro n
    change 0≤∫ z in K, Q (g n) z
    rw [restricted (g n) (gk n)]
    exact stable (g n) (sg n) (kc.of_isClosed_subset (isClosed_tsupport _) (gk n)) ((gk n).trans ku)

end TwoAxisHelicoid.Paper
