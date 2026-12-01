import TwoAxisHelicoid.AlmostFlatSubsectorLength
import TwoAxisHelicoid.CoordinateLocalStability
import Mathlib.MeasureTheory.Integral.Prod

/-!
# CM I Lemma II.1.1: the stability inequality for product tests on the strip

* `almost_flat_strip_energy_eq`: for the strip metric `dt² + J² ds²` the planar
  Jacobi energy is `∫ J f_t² + f_s²/J - V J f²`.
* `almost_flat_integral_eq_iterated`: Fubini on a closed rectangle.
* `almost_flat_radial_stability`: for a lateral cutoff `χ` (`0 ≤ χ ≤ 1`,
  support inside `0 < s < L`) and a radial `C¹` profile `φ` supported in
  `[t₁, t₂] ⊂ (0, R)`, stability with weight `c` gives the one-variable inequality
  `c ∫ φ² p ≤ (1+δ) ∫ φ′² ℓ + (1 + 1/δ) ∫ φ² e + c ∫ φ² q`,
  with `p(t) = ∫ V J ds` the level potential, `ℓ` the level length,
  `e(t) = ∫ (J χ_t² + χ_s²/J) ds` the lateral energy and
  `q(t) = ∫ V J (1 - χ²) ds` the lateral potential loss.

Everything after this is one-variable calculus in `t`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter MeasureTheory
open scoped ContDiff Interval Topology

/-- The level potential `p(t) = ∫ V J ds = 2 ℓ″(t)`. -/
def almostFlatLevelPotential (J : ℂ → ℝ) (s₁ s₂ t : ℝ) : ℝ :=
  ∫ s in s₁..s₂, almostFlatPotential J (polarParameterCLM (t, s)) * J (polarParameterCLM (t, s))

/-- The lateral energy `e(t) = ∫ (J χ_t² + χ_s²/J) ds` of a cutoff `χ` at level `t`. -/
def almostFlatSideEnergy (J χ : ℂ → ℝ) (L t : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..L, (J (polarParameterCLM (t, s)) * fderiv ℝ χ (polarParameterCLM (t, s)) 1 ^ 2 +
    fderiv ℝ χ (polarParameterCLM (t, s)) I ^ 2 / J (polarParameterCLM (t, s)))

/-- The lateral potential loss `q(t) = ∫ V J (1 - χ²) ds` at level `t`. -/
def almostFlatSideLoss (J χ : ℂ → ℝ) (L t : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..L, almostFlatPotential J (polarParameterCLM (t, s)) *
    J (polarParameterCLM (t, s)) * (1 - χ (polarParameterCLM (t, s)) ^ 2)

theorem almost_flat_area_density {J : ℂ → ℝ} {z : ℂ} (positive : 0 < J z) :
    metricCartesianAreaDensity (polarDiagonalBilinear J) z = J z := by
  rw [metricCartesianAreaDensity, polarDiagonalBilinear_radial, polarDiagonalBilinear_angular,
    polarDiagonalBilinear_cross]
  simp [Real.sqrt_sq positive.le]

/-- The planar Jacobi energy of the strip metric. -/
theorem almost_flat_strip_energy_eq {J : ℂ → ℝ} (positive : ∀ z, 0 < J z) (V f : ℂ → ℝ) :
    planarMetricJacobiEnergy (polarDiagonalBilinear J) V f =
      ∫ z, J z * fderiv ℝ f z 1 ^ 2 + fderiv ℝ f z I ^ 2 / J z - V z * J z * f z ^ 2 := by
  unfold planarMetricJacobiEnergy coordinateQuadraticEnergy
  congr 1
  funext z
  have Jz := positive z
  simp only [Fin.sum_univ_two, planarMetricEnergyCoefficients, planarMetricDeterminant,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, polarDiagonalBilinear_radial,
    polarDiagonalBilinear_cross, polarDiagonalBilinear_angular, almost_flat_area_density Jz]
  field_simp
  ring

/-- Fubini for a function vanishing off a closed rectangle. -/
theorem almost_flat_integral_eq_iterated {G : ℂ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (integrable : IntegrableOn G (Icc a b ×ℂ Icc c d))
    (support : ∀ z, z ∉ Icc a b ×ℂ Icc c d → G z = 0) :
    ∫ z, G z = ∫ t in a..b, ∫ s in c..d, G (polarParameterCLM (t, s)) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero support]
  let e := Complex.measurableEquivRealProd.symm
  have pres : MeasurePreserving e := Complex.volume_preserving_equiv_real_prod.symm _
  have emb : MeasurableEmbedding e := e.measurableEmbedding
  have integ : IntegrableOn (fun p : ℝ × ℝ => G (e p)) (Icc a b ×ˢ Icc c d)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (pres.integrableOn_comp_preimage emb).mpr integrable
  rw [← pres.setIntegral_preimage_emb emb]
  change (∫ p in Icc a b ×ˢ Icc c d, G (e p)) = _
  rw [Measure.volume_eq_prod, setIntegral_prod _ integ]
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd,
    integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s _
  show G (e (t, s)) = G (polarParameterCLM (t, s))
  rw [polarParameterCLM_apply]
  exact congrArg G (Complex.mk_eq_add_mul_I t s)

/-- Strip stability extends to `C¹` tests. -/
theorem almost_flat_strip_stability_c1 {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (positive : ∀ z, 0 < J z) {U : Set ℂ} (openU : IsOpen U) {c : ℝ}
    (stable : ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      0 ≤ planarMetricJacobiEnergy (polarDiagonalBilinear J)
        (fun z => c * almostFlatPotential J z) f)
    {f : ℂ → ℝ} (smoothF : ContDiff ℝ 1 f) (compact : HasCompactSupport f)
    (inside : tsupport f ⊆ U) :
    0 ≤ planarMetricJacobiEnergy (polarDiagonalBilinear J)
      (fun z => c * almostFlatPotential J z) f :=
  coordinate_local_stability_extends_to_c1 ![1, I]
    (planarMetricEnergyCoefficients_continuous (polarDiagonalBilinear_smooth smooth).continuous
      (polarDiagonalBilinear_symmetric J)
      (fun z v hv => polarDiagonalBilinear_positive z (positive z) v hv))
    ((continuous_const.mul (almost_flat_potential_smooth smooth positive).continuous).mul
      (metricCartesianAreaDensity_continuous (polarDiagonalBilinear_smooth smooth).continuous))
    openU stable smoothF compact inside

private theorem almost_flat_young {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + 1 / δ) * b ^ 2 := by
  have h : (1 + δ) * a ^ 2 + (1 + 1 / δ) * b ^ 2 - (a + b) ^ 2 = (δ * a - b) ^ 2 / δ := by
    field_simp
    ring
  have : 0 ≤ (δ * a - b) ^ 2 / δ := div_nonneg (sq_nonneg _) hδ.le
  linarith

private theorem almost_flat_parametric_continuous {G : ℂ → ℝ} (continuous : Continuous G)
    (s₁ s₂ : ℝ) : Continuous fun t : ℝ => ∫ s in s₁..s₂, G (polarParameterCLM (t, s)) :=
  almost_flat_level_integral_continuous continuous s₁ s₂

theorem almost_flat_slice_continuous {G : ℂ → ℝ} (continuous : Continuous G) (t : ℝ) :
    Continuous fun s : ℝ => G (polarParameterCLM (t, s)) :=
  continuous.comp (polarParameterCLM.continuous.comp (continuous_const.prodMk continuous_id))

/-- The radial stability inequality for product tests `φ(t) χ(t, s)`. -/
theorem almost_flat_radial_stability {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (positive : ∀ z, 0 < J z) {L R c : ℝ} (hL : 0 < L)
    (stable : ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ almostFlatStrip L R →
      0 ≤ planarMetricJacobiEnergy (polarDiagonalBilinear J)
        (fun z => c * almostFlatPotential J z) f)
    {χ : ℂ → ℝ} (smoothχ : ContDiff ℝ 1 χ) (rangeχ : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (lateral : tsupport χ ⊆ {z : ℂ | 0 < z.im ∧ z.im < L})
    {φ : ℝ → ℝ} (smoothφ : ContDiff ℝ 1 φ) {t₁ t₂ : ℝ} (h₁ : 0 < t₁) (h₁₂ : t₁ ≤ t₂)
    (h₂ : t₂ < R) (supportφ : ∀ t, t ∉ Icc t₁ t₂ → φ t = 0) {δ : ℝ} (hδ : 0 < δ) :
    c * ∫ t in t₁..t₂, φ t ^ 2 * almostFlatLevelPotential J 0 L t ≤
      (1 + δ) * (∫ t in t₁..t₂, deriv φ t ^ 2 * almostFlatLevelLength J 0 L t) +
      (1 + 1 / δ) * (∫ t in t₁..t₂, φ t ^ 2 * almostFlatSideEnergy J χ L t) +
      c * ∫ t in t₁..t₂, φ t ^ 2 * almostFlatSideLoss J χ L t := by
  -- the test function and its support
  set f : ℂ → ℝ := fun z => φ z.re * χ z with hf
  have smoothF : ContDiff ℝ 1 f := (smoothφ.comp Complex.reCLM.contDiff).mul smoothχ
  have reSupport : tsupport (fun z : ℂ => φ z.re) ⊆ {z : ℂ | z.re ∈ Icc t₁ t₂} := by
    apply closure_minimal _ (isClosed_Icc.preimage Complex.continuous_re)
    intro z hz
    by_contra out
    exact hz (supportφ _ out)
  have supportF : tsupport f ⊆ {z : ℂ | z.re ∈ Icc t₁ t₂} ∩ {z : ℂ | 0 < z.im ∧ z.im < L} :=
    subset_inter ((tsupport_mul_subset_left).trans reSupport)
      ((tsupport_mul_subset_right).trans lateral)
  have rect : tsupport f ⊆ Icc t₁ t₂ ×ℂ Icc 0 L := by
    intro z hz
    obtain ⟨hre, him⟩ := supportF hz
    exact ⟨hre, him.1.le, him.2.le⟩
  have inStrip : tsupport f ⊆ almostFlatStrip L R := by
    intro z hz
    obtain ⟨hre, him⟩ := supportF hz
    exact ⟨h₁.trans_le hre.1, hre.2.trans_lt h₂, him.1, him.2⟩
  have compactRect : IsCompact (Icc t₁ t₂ ×ℂ Icc (0:ℝ) L) :=
    (isCompact_Icc.reProdIm isCompact_Icc)
  have compactF : HasCompactSupport f :=
    compactRect.of_isClosed_subset (isClosed_tsupport f) rect
  have energy := almost_flat_strip_stability_c1 smooth positive (isOpen_almostFlatStrip L R)
    stable smoothF compactF inStrip
  rw [almost_flat_strip_energy_eq positive] at energy
  -- derivatives of the test function
  have derivF : ∀ z, fderiv ℝ f z 1 = deriv φ z.re * χ z + φ z.re * fderiv ℝ χ z 1 ∧
      fderiv ℝ f z I = φ z.re * fderiv ℝ χ z I := by
    intro z
    have dφ : HasFDerivAt (fun w : ℂ => φ w.re) (deriv φ z.re • Complex.reCLM) z :=
      ((smoothφ.differentiable one_ne_zero z.re).hasDerivAt).comp_hasFDerivAt z
        Complex.reCLM.hasFDerivAt
    have dχ := ((smoothχ.differentiable one_ne_zero) z).hasFDerivAt
    have d := (dφ.fun_mul dχ).fderiv
    constructor
    · rw [hf, d]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
        Complex.reCLM_apply, Complex.one_re]
      ring
    · rw [hf, d]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
        Complex.reCLM_apply, Complex.I_re]
      ring
  -- the energy integrand and its pointwise bound
  set E : ℂ → ℝ := fun z => J z * fderiv ℝ f z 1 ^ 2 + fderiv ℝ f z I ^ 2 / J z -
    c * almostFlatPotential J z * J z * f z ^ 2 with hE
  have continuousDF : Continuous (fderiv ℝ f) := smoothF.continuous_fderiv one_ne_zero
  have continuousDχ : Continuous (fderiv ℝ χ) := smoothχ.continuous_fderiv one_ne_zero
  have continuousV : Continuous (almostFlatPotential J) :=
    (almost_flat_potential_smooth smooth positive).continuous
  have continuousE : Continuous E := by
    have pJ : ∀ z, J z ≠ 0 := fun z => (positive z).ne'
    exact ((smooth.continuous.mul ((continuousDF.clm_apply continuous_const).pow 2)).add
      (((continuousDF.clm_apply continuous_const).pow 2).div smooth.continuous pJ)).sub
      (((continuous_const.mul continuousV).mul smooth.continuous).mul (smoothF.continuous.pow 2))
  have zeroOff : ∀ z, z ∉ Icc t₁ t₂ ×ℂ Icc 0 L → E z = 0 := by
    intro z hz
    have out : z ∉ tsupport f := fun h => hz (rect h)
    have d0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) out
    have f0 := image_eq_zero_of_notMem_tsupport out
    simp only [hE, d0, f0, zero_apply]
    ring
  have fubini := almost_flat_integral_eq_iterated h₁₂ hL.le
    (continuousE.continuousOn.integrableOn_compact compactRect) zeroOff
  rw [fubini] at energy
  -- the inner bound at each level
  set g : ℝ → ℝ := fun t => (1 + δ) * (deriv φ t ^ 2 * almostFlatLevelLength J 0 L t) +
      (1 + 1 / δ) * (φ t ^ 2 * almostFlatSideEnergy J χ L t) -
      c * (φ t ^ 2 * almostFlatLevelPotential J 0 L t) +
      c * (φ t ^ 2 * almostFlatSideLoss J χ L t) with hg
  have inner : ∀ t, (∫ s in (0:ℝ)..L, E (polarParameterCLM (t, s))) ≤ g t := by
    intro t
    set G : ℝ → ℝ := fun s =>
      (1 + δ) * deriv φ t ^ 2 * J (polarParameterCLM (t, s)) +
        (1 + 1 / δ) * φ t ^ 2 * (J (polarParameterCLM (t, s)) *
          fderiv ℝ χ (polarParameterCLM (t, s)) 1 ^ 2 +
          fderiv ℝ χ (polarParameterCLM (t, s)) I ^ 2 / J (polarParameterCLM (t, s))) -
        c * φ t ^ 2 * (almostFlatPotential J (polarParameterCLM (t, s)) *
          J (polarParameterCLM (t, s))) +
        c * φ t ^ 2 * (almostFlatPotential J (polarParameterCLM (t, s)) *
          J (polarParameterCLM (t, s)) * (1 - χ (polarParameterCLM (t, s)) ^ 2)) with hG
    have pointwise : ∀ s, E (polarParameterCLM (t, s)) ≤ G s := by
      intro s
      set z := polarParameterCLM (t, s) with hz
      have hre : z.re = t := by rw [hz]; simp
      obtain ⟨d1, dI⟩ := derivF z
      have Jz := positive z
      obtain ⟨χ0, χ1⟩ := rangeχ z
      have young := almost_flat_young hδ (deriv φ t * χ z) (φ t * fderiv ℝ χ z 1)
      have sq1 : (deriv φ t * χ z) ^ 2 ≤ deriv φ t ^ 2 := by
        rw [mul_pow]
        have : χ z ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (deriv φ t)]
      have term1 : J z * fderiv ℝ f z 1 ^ 2 ≤
          J z * ((1 + δ) * deriv φ t ^ 2 + (1 + 1 / δ) * (φ t * fderiv ℝ χ z 1) ^ 2) := by
        rw [d1, hre]
        apply mul_le_mul_of_nonneg_left _ Jz.le
        have hδ' : 0 ≤ 1 + δ := by linarith
        nlinarith [mul_le_mul_of_nonneg_left sq1 hδ']
      have term2 : fderiv ℝ f z I ^ 2 / J z ≤
          (1 + 1 / δ) * φ t ^ 2 * (fderiv ℝ χ z I ^ 2 / J z) := by
        rw [dI, hre, mul_pow]
        have one : (1 : ℝ) ≤ 1 + 1 / δ := by
          have : 0 ≤ 1 / δ := by positivity
          linarith
        have nonneg : 0 ≤ φ t ^ 2 * (fderiv ℝ χ z I ^ 2 / J z) := by positivity
        calc φ t ^ 2 * fderiv ℝ χ z I ^ 2 / J z = φ t ^ 2 * (fderiv ℝ χ z I ^ 2 / J z) := by
              ring
          _ ≤ (1 + 1 / δ) * (φ t ^ 2 * (fderiv ℝ χ z I ^ 2 / J z)) :=
              le_mul_of_one_le_left nonneg one
          _ = _ := by ring
      have fz : f z = φ t * χ z := by rw [hf]; simp only [hre]
      simp only [hE, hG, fz]
      rw [← hz]
      nlinarith [term1, term2]
    have intE : IntervalIntegrable (fun s => E (polarParameterCLM (t, s))) volume 0 L :=
      (almost_flat_slice_continuous continuousE t).intervalIntegrable _ _
    have continuousS : Continuous fun z : ℂ => J z * fderiv ℝ χ z 1 ^ 2 + fderiv ℝ χ z I ^ 2 / J z := by
      have pJ : ∀ z, J z ≠ 0 := fun z => (positive z).ne'
      exact (smooth.continuous.mul ((continuousDχ.clm_apply continuous_const).pow 2)).add
        (((continuousDχ.clm_apply continuous_const).pow 2).div smooth.continuous pJ)
    have continuousP : Continuous fun z : ℂ => almostFlatPotential J z * J z :=
      continuousV.mul smooth.continuous
    have continuousQ : Continuous fun z : ℂ => almostFlatPotential J z * J z * (1 - χ z ^ 2) :=
      continuousP.mul (continuous_const.sub (smoothχ.continuous.pow 2))
    have i1 := (almost_flat_slice_continuous smooth.continuous t).intervalIntegrable (μ := volume) 0 L
    have i2 := (almost_flat_slice_continuous continuousS t).intervalIntegrable (μ := volume) 0 L
    have i3 := (almost_flat_slice_continuous continuousP t).intervalIntegrable (μ := volume) 0 L
    have i4 := (almost_flat_slice_continuous continuousQ t).intervalIntegrable (μ := volume) 0 L
    have intG : (∫ s in (0:ℝ)..L, G s) = g t := by
      simp only [hG, hg]
      rw [intervalIntegral.integral_add ((((i1.const_mul _).add (i2.const_mul _)).sub
          (i3.const_mul _))) (i4.const_mul _),
        intervalIntegral.integral_sub (((i1.const_mul _).add (i2.const_mul _)))
          (i3.const_mul _),
        intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      simp only [almostFlatLevelLength, almostFlatSideEnergy, almostFlatLevelPotential,
        almostFlatSideLoss]
      ring
    have intGG : IntervalIntegrable G volume 0 L :=
      (((i1.const_mul _).add (i2.const_mul _)).sub (i3.const_mul _)).add (i4.const_mul _)
    rw [← intG]
    exact intervalIntegral.integral_mono_on hL.le intE intGG (fun s _ => pointwise s)
  -- integrate in `t`
  have continuousInner : Continuous fun t : ℝ => ∫ s in (0:ℝ)..L, E (polarParameterCLM (t, s)) :=
    almost_flat_parametric_continuous continuousE 0 L
  have continuousφ : Continuous φ := smoothφ.continuous
  have continuousDφ : Continuous (deriv φ) := smoothφ.continuous_deriv le_rfl
  have continuousℓ : Continuous (almostFlatLevelLength J 0 L) :=
    (almost_flat_level_length_smooth smooth 0 L).continuous
  have continuousSE : Continuous (almostFlatSideEnergy J χ L) := by
    have pJ : ∀ z, J z ≠ 0 := fun z => (positive z).ne'
    exact almost_flat_parametric_continuous
      ((smooth.continuous.mul ((continuousDχ.clm_apply continuous_const).pow 2)).add
        (((continuousDχ.clm_apply continuous_const).pow 2).div smooth.continuous pJ)) 0 L
  have continuousLP : Continuous (almostFlatLevelPotential J 0 L) :=
    almost_flat_parametric_continuous (continuousV.mul smooth.continuous) 0 L
  have continuousSL : Continuous (almostFlatSideLoss J χ L) :=
    almost_flat_parametric_continuous ((continuousV.mul smooth.continuous).mul
      (continuous_const.sub (smoothχ.continuous.pow 2))) 0 L
  have j1 : IntervalIntegrable (fun t => deriv φ t ^ 2 * almostFlatLevelLength J 0 L t) volume
      t₁ t₂ := ((continuousDφ.pow 2).mul continuousℓ).intervalIntegrable t₁ t₂
  have j2 : IntervalIntegrable (fun t => φ t ^ 2 * almostFlatSideEnergy J χ L t) volume
      t₁ t₂ := ((continuousφ.pow 2).mul continuousSE).intervalIntegrable t₁ t₂
  have j3 : IntervalIntegrable (fun t => φ t ^ 2 * almostFlatLevelPotential J 0 L t) volume
      t₁ t₂ := ((continuousφ.pow 2).mul continuousLP).intervalIntegrable t₁ t₂
  have j4 : IntervalIntegrable (fun t => φ t ^ 2 * almostFlatSideLoss J χ L t) volume
      t₁ t₂ := ((continuousφ.pow 2).mul continuousSL).intervalIntegrable t₁ t₂
  have outer := intervalIntegral.integral_mono_on h₁₂
    (continuousInner.intervalIntegrable _ _)
    ((((j1.const_mul _).add (j2.const_mul _)).sub (j3.const_mul _)).add (j4.const_mul _))
    (fun t _ => inner t)
  rw [intervalIntegral.integral_add ((((j1.const_mul _).add (j2.const_mul _)).sub
      (j3.const_mul _))) (j4.const_mul _),
    intervalIntegral.integral_sub (((j1.const_mul _).add (j2.const_mul _))) (j3.const_mul _),
    intervalIntegral.integral_add (j1.const_mul _) (j2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at outer
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_strip_energy_eq
#print axioms TwoAxisHelicoid.almost_flat_integral_eq_iterated
#print axioms TwoAxisHelicoid.almost_flat_radial_stability
