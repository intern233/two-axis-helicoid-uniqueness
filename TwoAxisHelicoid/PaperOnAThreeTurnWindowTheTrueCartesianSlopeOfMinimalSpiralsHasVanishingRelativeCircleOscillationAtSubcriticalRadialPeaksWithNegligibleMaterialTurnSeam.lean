import TwoAxisHelicoid.PaperTheNormalizedPhysicalGaussFieldOfEveryTranslatedMinimalLogHeightHasACubicErrorDividedByItsActualPositivePeakScale
import TwoAxisHelicoid.PaperOnEveryFixedThreeTurnBandNormalizedGenuinePhysicalGaussProfilesWithSubcriticalRadialGrowthAndVanishingSeamAndCubicErrorHaveVanishingAngularOscillationOnTheMiddleCircle
import TwoAxisHelicoid.PaperTheCartesianSlopeOfAnActualShallowGraphIsLipschitzInItsStereographicNormalAndItsAngularMomentDriftHasAnAbsoluteCubicSlopeBound
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Metric Topology
open scoped Topology ComplexConjugate ContDiff

theorem subcritical_physical_log_slope_peaks_with_vanishing_true_turn_seam_have_vanishing_relative_cartesian_slope_oscillation_on_the_entire_central_circle
    {ι : Type*} (l : Ultrafilter ι) (h : ι → ℂ → ℝ) (a : ι → ℂ) (b : ι → ℝ)
    {β B : ℝ} (bn : 0 ≤ β) (sk : β < 1) (Bp : 0 < B) (bp : ∀ i, 0 < b i)
    (decay : Tendsto b (l : Filter ι) (𝓝 0)) :
    let k := 2*Real.pi
    let U : Set ℂ := {z | z.im ∈ Ioo (-k) (2*k)}
    let τ : ℂ := (k:ℂ)*I
    let p := fun i z => materialCartesianSlopeOfLogHeight (h i) 1 (z+a i)
    (∀ A > 0, ∀ᶠ i in (l : Filter ι), ∀ z ∈ U, ‖z‖ ≤ A →
      ∀ w ∈ ball (z+a i) 1, ContDiffAt ℝ ∞ (h i) w ∧ coordinateMeanCurvature (logarithmicGraph (h i)) w = 0 ∧
        ‖materialCartesianSlopeOfLogHeight (h i) 1 w‖ ≤ (B*Real.exp (β*|z.re|))*b i) →
    (∀ z ∈ U, z+τ ∈ U → Tendsto (fun i => ‖p i (z+τ)-p i z‖/b i) (l : Filter ι) (𝓝 0)) →
    ∀ ε > 0, ∀ᶠ i in (l : Filter ι), ∀ s ∈ Icc (0:ℝ) k, ∀ t ∈ Icc (0:ℝ) k,
      ‖p i ((s:ℂ)*I) - p i ((t:ℂ)*I)‖ ≤ ε*b i := by
  intro k U τ p data seam
  let F := fun i => normalizedPhysicalLogGauss (h i) (a i) (b i)
  have op : IsOpen U := isOpen_Ioo.preimage Complex.continuous_im
  have opw (A : ℝ) (ap : 0 < A) :
      let C := B*Real.exp (β*A)
      ∀ᶠ i in (l : Filter ι), ∀ z ∈ U, ‖z‖ ≤ A → ContDiffAt ℝ 1 (F i) z ∧
        ‖p i z‖ ≤ C*b i ∧ ‖fderiv ℝ (F i) z‖ ≤ 4096*C ∧
        ‖I*fderiv ℝ (F i) z 1-fderiv ℝ (F i) z I‖ ≤ (8192*C^3)*(b i)^2 := by
    intro C
    have m : Tendsto (fun i => C*b i) (l : Filter ι) (𝓝 0) := by simpa using decay.const_mul C
    filter_upwards [data A ap,(tendsto_order.mp m).2 (1/3) (by norm_num)] with i di sm z hz za
    have u := di z hz za
    have bound : B*Real.exp (β*|z.re|) ≤ C := by
      apply mul_le_mul_of_nonneg_left _ Bp.le
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm z).trans za) bn)
    have wle := mul_le_mul_of_nonneg_right bound (bp i).le
    have cdata (w : ℂ) (hw : w ∈ ball (z+a i) 1) : ContDiffAt ℝ ∞ (h i) w ∧ coordinateMeanCurvature (logarithmicGraph (h i)) w=0 ∧ ‖materialCartesianSlopeOfLogHeight (h i) 1 w‖ ≤ C*b i := ⟨(u w hw).1,(u w hw).2.1,(u w hw).2.2.trans wle⟩
    obtain ⟨cs,g,e⟩ := normalized_physical_log_gauss_local_jet (h i) (a i) z (bp i) sm.le cdata
    refine ⟨cs,(u _ (mem_ball_self (by norm_num))).2.2.trans wle, g.trans_eq ?_,e.trans_eq ?_⟩ <;>
      field_simp [(bp i).ne']
  have cap (z : ℂ) (hz : z ∈ U) : ∀ᶠ i in (l : Filter ι), ‖F i z‖ ≤ B*Real.exp (β*|z.re|) := by
    filter_upwards [data (‖z‖+1) (by positivity)] with i di
    exact (normalized_physical_log_gauss_norm_le (h i) (a i) z (bp i)).trans
      ((div_le_iff₀ (bp i)).mpr (di z hz (by linarith) _ (mem_ball_self (by norm_num))).2.2)
  have disks (x : ℂ) (hx : x ∈ U) : ∃ r > 0, ball x r ⊆ U ∧ ∃ C : ℝ, ∀ᶠ i in (l : Filter ι), ∀ y ∈ ball x r,
      ‖F i y‖ ≤ C ∧ DifferentiableAt ℝ (F i) y ∧ ‖fderiv ℝ (F i) y‖ ≤ C := by
    obtain ⟨r,rp,sub⟩ := Metric.isOpen_iff.mp op x hx
    let A := ‖x‖+r
    have ap : 0 < A := add_pos_of_nonneg_of_pos (norm_nonneg _) rp
    let C := B*Real.exp (β*A)
    have cp : 0 ≤ C := mul_nonneg Bp.le (Real.exp_pos _).le
    refine ⟨r,rp,sub,4096*C,?_⟩
    filter_upwards [opw A ap] with i di y hy
    have ya : ‖y‖ ≤ A := by
      have t : ‖y‖ ≤ dist y x + ‖x‖ := by simpa only [dist_zero_right] using dist_triangle y x 0
      linarith only [t,mem_ball.mp hy]
    obtain ⟨cs,ps,gs,_⟩ := di y (sub hy) ya
    exact ⟨(normalized_physical_log_gauss_norm_le (h i) (a i) y (bp i)).trans
      (((div_le_iff₀ (bp i)).mpr ps).trans (by linarith only [cp])),cs.differentiableAt one_ne_zero,gs⟩
  have err (K : Set ℂ) (ck : IsCompact K) (sub : K ⊆ U) (ε : ℝ) (ep : 0 < ε) :
      ∀ᶠ i in (l : Filter ι), ∀ z ∈ K, ContDiffAt ℝ 1 (F i) z ∧
        ‖I*fderiv ℝ (F i) z 1-fderiv ℝ (F i) z I‖ ≤ ε := by
    obtain ⟨A,ap,al⟩ := ck.isBounded.exists_pos_norm_le
    let C := B*Real.exp (β*A)
    have m : Tendsto (fun i => (8192*C^3)*(b i)^2) (l : Filter ι) (𝓝 0) := by simpa using (decay.pow 2).const_mul (8192*C^3)
    filter_upwards [opw A ap,(tendsto_order.mp m).2 ε ep] with i di ei z hz
    have v := di z (sub hz) (al z hz)
    exact ⟨v.1,v.2.2.2.trans ei.le⟩
  have sF (z : ℂ) (hz : z ∈ U) (hz' : z+τ ∈ U) : Tendsto (fun i => F i (z+τ)-F i z) (l : Filter ι) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun i => norm_nonneg _) _ (seam z hz hz')
    intro i
    change ‖(b i)⁻¹ • conj (utsMgGauss (p i (z+τ))) - (b i)⁻¹ • conj (utsMgGauss (p i z))‖ ≤ _
    rw [←smul_sub,←map_sub,norm_smul,Complex.norm_conj,Real.norm_of_nonneg (inv_nonneg.mpr (bp i).le),div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (uts_mg_gauss_lipschitz _ _) (inv_nonneg.mpr (bp i).le)
  have osc := subcritical_normalized_gauss_profiles_on_a_fixed_three_turn_strip_with_vanishing_true_seam_and_cauchy_riemann_errors_have_vanishing_oscillation_on_the_whole_middle_circle l F sk cap disks err sF
  intro ε ep
  have kp : 0 < k := by dsimp [k]; positivity
  let C := B*Real.exp (β*(k+1))
  have m : Tendsto (fun i => C*b i) (l : Filter ι) (𝓝 0) := by simpa using decay.const_mul C
  filter_upwards [osc (ε/6) (by positivity),opw (k+1) (by linarith),(tendsto_order.mp m).2 (1/2) (by norm_num)] with i oi di sm s hs t ht
  have caps (v : ℝ) (hv : v ∈ Icc (0:ℝ) k) : ‖p i ((v:ℂ)*I)‖ ≤ 1/2 := by
    have inside : (v:ℂ)*I ∈ U := by change ((v:ℂ)*I).im ∈ Ioo (-k) (2*k); simp only [Complex.mul_I_im,Complex.ofReal_re,mem_Ioo]; constructor <;> linarith only [hv.1,hv.2,kp]
    have vb : ‖(v:ℂ)*I‖ ≤ k+1 := by rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg hv.1]; linarith only [hv.2]
    exact (di _ inside vb).2.1.trans sm.le
  have sep := on_the_half_unit_graph_slope_disk_the_true_cartesian_slopes_differ_by_at_most_six_times_their_stereographic_normal_difference _ _ (caps s hs) (caps t ht)
  have o := oi s hs t ht
  change ‖(b i)⁻¹ • conj (utsMgGauss (p i ((s:ℂ)*I))) - (b i)⁻¹ • conj (utsMgGauss (p i ((t:ℂ)*I)))‖ ≤ ε/6 at o
  rw [←smul_sub,norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (bp i).le),←div_eq_inv_mul,div_le_iff₀ (bp i)] at o
  linarith only [sep,o]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.subcritical_physical_log_slope_peaks_with_vanishing_true_turn_seam_have_vanishing_relative_cartesian_slope_oscillation_on_the_entire_central_circle
