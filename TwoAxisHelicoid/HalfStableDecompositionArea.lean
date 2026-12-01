import TwoAxisHelicoid.ExponentialPolarArea
import TwoAxisHelicoid.CoordinateLocalStability
import TwoAxisHelicoid.RegularizedRadialCutoff

/-!
# CM II Lemma 3.1 in Gauss coordinates

Let `b` be a planar metric in Gauss form (for instance the radial extension of the exponential
pullback of a minimal surface) and `V = -2K = |A|²` its curvature potential. Suppose
`0 ≤ V ≤ 4` on `D_R` and that the conclusion of CM II Lemma 2.15 holds on `D_R`
(`HalfStableDecomposition`): an open set `U` (the union of the `Ω_j`) that is `½`-stable,
`∫ ½ V φ² ≤ ∫ |∇φ|²` for smooth tests supported in `U` (CM II Lemma 2.6), and a C¹ cutoff
`0 ≤ χ ≤ 1` supported in `U` inside `D_R` with

* (2.16) `Area({χ < 1} ∩ D_R) ≤ C₁ R³`,
* (2.17) `∫_{D_R} |∇χ|² ≤ C₁ R³`.

Then **CM II (3.2)**:

  `∫₀^R ∫₀^t ∫_{D_s} |A|² = 2 (Area(D_R) - π R²) ≤ 6 π R² + 20 C₁ R⁵`

(`half_stable_decomposition_area_bound`).

The proof is the one of CM II: `½`-stability is tested with `χ ψ`, `ψ = 1 - r/R`, through
its C¹ regularizations `halfStableRadialProfile R ε` (`|∇ψ_ε| ≤ 1/R` by the Gauss lemma), the
cross term is absorbed (`planarCovectorEnergy_combination_le`, giving (3.3)), (2.16) gives
(3.4), `ε → 0`, and the weighted identity `polar_iterated_potential_eq_weighted` together with
Gauss–Bonnet (`polar_disk_area_gauss_bonnet`, `gauss_metric_jacobi`) converts (3.4) into (3.2).

The module also records CM II Corollary 1.7 for a global Gauss metric that is nonpositively
curved on `D_r` (`polar_disk_area_curvature_bound`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Metric MeasureTheory
open scoped ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry.Analysis

/-! ### A C¹ positive part -/

/-- The C¹ (Huber) positive part `((x₊)² - ((x - δ)₊)²) / (2δ)`: it is `0` for `x ≤ 0`,
`x² / (2δ)` on `[0, δ]` and `x - δ / 2` for `x ≥ δ`. -/
def huberPositivePart (δ x : ℝ) : ℝ :=
  (squaredPositivePart x - squaredPositivePart (x - δ)) / (2 * δ)

/-- The derivative of `huberPositivePart δ`. -/
def huberSlope (δ x : ℝ) : ℝ := (max x 0 - max (x - δ) 0) / δ

theorem huberPositivePart_hasDerivAt {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (huberPositivePart δ) (huberSlope δ x) x := by
  have hδ' : δ ≠ 0 := hδ.ne'
  have h2 : HasDerivAt (fun y => squaredPositivePart (y - δ)) (2 * max (x - δ) 0) x :=
    (squaredPositivePart_hasDerivAt (x - δ)).comp_sub_const x δ
  have h3 := ((squaredPositivePart_hasDerivAt x).sub h2).div_const (2 * δ)
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => rfl)
  unfold huberSlope
  rw [div_eq_div_iff (by positivity) hδ']
  ring

theorem huberPositivePart_c1 (δ : ℝ) : ContDiff ℝ 1 (huberPositivePart δ) :=
  (squaredPositivePart_c1.sub (squaredPositivePart_c1.comp (contDiff_id.sub contDiff_const))).div_const
    (2 * δ)

theorem huberSlope_bounds {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 ≤ huberSlope δ x ∧ huberSlope δ x ≤ 1 := by
  unfold huberSlope
  have lower : max (x - δ) 0 ≤ max x 0 := max_le_max (by linarith) le_rfl
  have upper : max x 0 ≤ max (x - δ) 0 + δ :=
    max_le (by linarith [le_max_left (x - δ) 0]) (by linarith [le_max_right (x - δ) 0])
  refine ⟨div_nonneg (by linarith) hδ.le, ?_⟩
  rw [div_le_one hδ]
  linarith

theorem huberPositivePart_eq_zero {δ x : ℝ} (hδ : 0 ≤ δ) (hx : x ≤ 0) :
    huberPositivePart δ x = 0 := by
  unfold huberPositivePart squaredPositivePart
  rw [max_eq_right hx, max_eq_right (by linarith : x - δ ≤ 0)]
  norm_num

theorem huberPositivePart_bounds {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 ≤ huberPositivePart δ x ∧ huberPositivePart δ x ≤ max x 0 ∧
      max x 0 - δ / 2 ≤ huberPositivePart δ x := by
  unfold huberPositivePart squaredPositivePart
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_right (by linarith : x - δ ≤ 0)]
    have e : ((0:ℝ) ^ 2 - 0 ^ 2) / (2 * δ) = 0 := by norm_num
    rw [e]
    exact ⟨le_rfl, le_rfl, by linarith⟩
  · rcases le_total x δ with h' | h'
    · rw [max_eq_left h, max_eq_right (by linarith : x - δ ≤ 0)]
      have e : (x ^ 2 - (0:ℝ) ^ 2) / (2 * δ) = x ^ 2 / (2 * δ) := by norm_num
      rw [e]
      refine ⟨by positivity, ?_, ?_⟩
      · rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg h (sub_nonneg.mpr h')]
      · rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (x - δ)]
    · rw [max_eq_left h, max_eq_left (by linarith : 0 ≤ x - δ)]
      have e : (x ^ 2 - (x - δ) ^ 2) / (2 * δ) = x - δ / 2 := by
        rw [div_eq_iff (by positivity)]
        ring
      rw [e]
      exact ⟨by linarith, by linarith, le_rfl⟩

/-! ### The regularized radial profile `ψ_ε ≈ 1 - |z|/R` -/

/-- The C¹ regularization of `ψ = 1 - |z|/R` used as the radial factor of the test function:
smooth at the origin (through `regularizedRadius`) and C¹ across its outer edge (through
`huberPositivePart`). -/
def halfStableRadialProfile (R ε : ℝ) (z : ℂ) : ℝ :=
  huberPositivePart ε (1 - regularizedRadius ε z / R)

theorem halfStableRadialProfile_c1 (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (halfStableRadialProfile R ε) :=
  (huberPositivePart_c1 ε).comp (contDiff_const.sub
    (((regularizedRadius_smooth hε).of_le (by simp)).div_const R))

theorem halfStableRadialProfile_hasFDerivAt (R : ℝ) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    HasFDerivAt (halfStableRadialProfile R ε)
      ((-huberSlope ε (1 - regularizedRadius ε z / R) / R / regularizedRadius ε z) •
        innerSL ℝ z) z := by
  have divided : HasFDerivAt (fun w : ℂ => regularizedRadius ε w / R)
      ((R⁻¹ * (regularizedRadius ε z)⁻¹) • innerSL ℝ z) z := by
    have scaled := (regularizedRadius_hasFDerivAt hε z).const_smul (R⁻¹)
    change HasFDerivAt (fun w : ℂ => R⁻¹ * regularizedRadius ε w)
      (R⁻¹ • ((regularizedRadius ε z)⁻¹ • innerSL ℝ z)) z at scaled
    simpa only [smul_smul, div_eq_inv_mul] using scaled
  have inner := (hasFDerivAt_const (1:ℝ) z).sub divided
  have chain := (huberPositivePart_hasDerivAt hε (1 - regularizedRadius ε z / R)).comp_hasFDerivAt
    z inner
  change HasFDerivAt (halfStableRadialProfile R ε)
    (huberSlope ε (1 - regularizedRadius ε z / R) •
      (0 - (R⁻¹ * (regularizedRadius ε z)⁻¹) • innerSL ℝ z)) z at chain
  have linear : (huberSlope ε (1 - regularizedRadius ε z / R) •
      (0 - (R⁻¹ * (regularizedRadius ε z)⁻¹) • innerSL ℝ z) : ℂ →L[ℝ] ℝ) =
      (-huberSlope ε (1 - regularizedRadius ε z / R) / R / regularizedRadius ε z) •
        innerSL ℝ z := by
    ext v
    simp only [_root_.smul_apply, _root_.sub_apply, _root_.zero_apply, smul_eq_mul,
      div_eq_mul_inv]
    ring
  rwa [linear] at chain

theorem halfStableRadialProfile_support {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    tsupport (halfStableRadialProfile R ε) ⊆ ball (0:ℂ) R := by
  have closedS : IsClosed {z : ℂ | ‖z‖ ^ 2 + ε ^ 2 ≤ R ^ 2} :=
    isClosed_le ((continuous_norm.pow 2).add continuous_const) continuous_const
  have inS : tsupport (halfStableRadialProfile R ε) ⊆ {z : ℂ | ‖z‖ ^ 2 + ε ^ 2 ≤ R ^ 2} := by
    apply closure_minimal _ closedS
    intro z hz
    have positiveX : 0 < 1 - regularizedRadius ε z / R := by
      by_contra hle
      exact hz (huberPositivePart_eq_zero hε.le (not_lt.mp hle))
    have lt : regularizedRadius ε z < R := by
      have : regularizedRadius ε z / R < 1 := by linarith
      rwa [div_lt_one hR] at this
    have sq : regularizedRadius ε z ^ 2 = ‖z‖ ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
    have nonneg : 0 ≤ regularizedRadius ε z := Real.sqrt_nonneg _
    show ‖z‖ ^ 2 + ε ^ 2 ≤ R ^ 2
    nlinarith
  intro z hz
  have h' : ‖z‖ ^ 2 + ε ^ 2 ≤ R ^ 2 := inS hz
  rw [mem_ball_zero_iff]
  by_contra hge
  have hRz : R ≤ ‖z‖ := not_lt.mp hge
  nlinarith [mul_le_mul hRz hRz hR.le (norm_nonneg z), mul_pos hε hε]

theorem halfStableRadialProfile_compact {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    HasCompactSupport (halfStableRadialProfile R ε) :=
  (isCompact_closedBall (0:ℂ) R).of_isClosed_subset isClosed_closure
    ((halfStableRadialProfile_support hR hε).trans ball_subset_closedBall)

theorem halfStableRadialProfile_bounds {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (z : ℂ) :
    0 ≤ halfStableRadialProfile R ε z ∧ halfStableRadialProfile R ε z ≤ 1 := by
  obtain ⟨h0, h1, -⟩ := huberPositivePart_bounds hε (1 - regularizedRadius ε z / R)
  refine ⟨h0, h1.trans (max_le ?_ zero_le_one)⟩
  have : 0 ≤ regularizedRadius ε z / R := div_nonneg (Real.sqrt_nonneg _) hR.le
  linarith

/-- On `D_R` the profile is within `ε/2 + ε/R` below `1 - |z|/R`. -/
theorem halfStableRadialProfile_close {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) {z : ℂ}
    (hz : ‖z‖ < R) :
    halfStableRadialProfile R ε z ≤ 1 - ‖z‖ / R ∧
      1 - ‖z‖ / R - (ε / 2 + ε / R) ≤ halfStableRadialProfile R ε z := by
  obtain ⟨-, h1, h2⟩ := huberPositivePart_bounds hε (1 - regularizedRadius ε z / R)
  have ge := regularizedRadius_ge_norm ε z
  have le : regularizedRadius ε z ≤ ‖z‖ + ε := by
    have : ‖z‖ ^ 2 + ε ^ 2 ≤ (‖z‖ + ε) ^ 2 := by nlinarith [norm_nonneg z]
    calc regularizedRadius ε z = Real.sqrt (‖z‖ ^ 2 + ε ^ 2) := rfl
      _ ≤ Real.sqrt ((‖z‖ + ε) ^ 2) := Real.sqrt_le_sqrt this
      _ = ‖z‖ + ε := Real.sqrt_sq (by positivity)
  have d1 : ‖z‖ / R ≤ regularizedRadius ε z / R := by gcongr
  have d2 : regularizedRadius ε z / R ≤ ‖z‖ / R + ε / R := by
    rw [← add_div]
    gcongr
  have hz' : ‖z‖ / R < 1 := (div_lt_one hR).mpr hz
  constructor
  · exact h1.trans (max_le (by linarith) (by linarith))
  · have := le_max_left (1 - regularizedRadius ε z / R) 0
    show 1 - ‖z‖ / R - (ε / 2 + ε / R) ≤ huberPositivePart ε (1 - regularizedRadius ε z / R)
    linarith

/-! ### The Dirichlet density of a covector -/

/-- The Dirichlet energy density `|L|²_b dA_b` of a covector `L` at `z`, in the coordinates of
`planarMetricJacobiEnergy`. -/
def planarCovectorEnergy (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (z : ℂ) (L : ℂ →L[ℝ] ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    planarMetricEnergyCoefficients b i j z * L (![1, I] i) * L (![1, I] j)

theorem planarCovectorEnergy_eq_of_pairing {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (symmetric : ∀ z u v, b z u v = b z v u) (positive : ∀ z v, v ≠ 0 → 0 < b z v v)
    {z grad : ℂ} {L : ℂ →L[ℝ] ℝ} (pairing : ∀ v, b z grad v = L v) :
    planarCovectorEnergy b z L = b z grad grad * metricCartesianAreaDensity b z := by
  have h := planar_metric_energy_gradient_identity symmetric positive (f := (L : ℂ → ℝ))
    (z := z) (grad := grad) (fun v => by rw [L.fderiv]; exact pairing v)
  rw [L.fderiv] at h
  exact h

theorem planarCovectorEnergy_nonneg {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (symmetric : ∀ z u v, b z u v = b z v u) (positive : ∀ z v, v ≠ 0 → 0 < b z v v)
    (z : ℂ) (L : ℂ →L[ℝ] ℝ) : 0 ≤ planarCovectorEnergy b z L := by
  have hdet := planarMetricDeterminant_positive symmetric positive z
  have hE : 0 < b z 1 1 := positive z 1 one_ne_zero
  have harea : 0 ≤ metricCartesianAreaDensity b z := Real.sqrt_nonneg _
  have expand : planarCovectorEnergy b z L = metricCartesianAreaDensity b z /
      planarMetricDeterminant b z *
        (b z I I * L 1 ^ 2 - 2 * b z 1 I * L 1 * L I + b z 1 1 * L I ^ 2) := by
    simp only [planarCovectorEnergy, Fin.sum_univ_two, planarMetricEnergyCoefficients,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hdet' : 0 < b z 1 1 * b z I I - b z 1 I ^ 2 := hdet
  have key : 0 ≤ b z I I * L 1 ^ 2 - 2 * b z 1 I * L 1 * L I + b z 1 1 * L I ^ 2 := by
    have identity : b z 1 1 * (b z I I * L 1 ^ 2 - 2 * b z 1 I * L 1 * L I + b z 1 1 * L I ^ 2) =
        (b z 1 1 * L I - b z 1 I * L 1) ^ 2 + (b z 1 1 * b z I I - b z 1 I ^ 2) * L 1 ^ 2 := by
      ring
    have h : 0 ≤ b z 1 1 *
        (b z I I * L 1 ^ 2 - 2 * b z 1 I * L 1 * L I + b z 1 1 * L I ^ 2) := by
      rw [identity]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hdet'.le (sq_nonneg _))
    nlinarith
  rw [expand]
  exact mul_nonneg (div_nonneg harea hdet.le) key

/-- The absorbing inequality `|α L₁ + β L₂|² ≤ (3/2) α² |L₁|² + 3 β² |L₂|²`. -/
theorem planarCovectorEnergy_combination_le {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (symmetric : ∀ z u v, b z u v = b z v u) (positive : ∀ z v, v ≠ 0 → 0 < b z v v)
    (z : ℂ) (L₁ L₂ : ℂ →L[ℝ] ℝ) (α β : ℝ) :
    planarCovectorEnergy b z (α • L₁ + β • L₂) ≤
      3 / 2 * α ^ 2 * planarCovectorEnergy b z L₁ +
        3 * β ^ 2 * planarCovectorEnergy b z L₂ := by
  have nn := planarCovectorEnergy_nonneg symmetric positive z (α • L₁ - (2 * β) • L₂)
  have identity : planarCovectorEnergy b z (α • L₁ + β • L₂) +
      1 / 2 * planarCovectorEnergy b z (α • L₁ - (2 * β) • L₂) =
      3 / 2 * α ^ 2 * planarCovectorEnergy b z L₁ +
        3 * β ^ 2 * planarCovectorEnergy b z L₂ := by
    simp only [planarCovectorEnergy, Fin.sum_univ_two, _root_.add_apply, _root_.sub_apply,
      _root_.smul_apply, smul_eq_mul]
    ring
  linarith

theorem planarCovectorEnergy_continuous {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (continuousB : Continuous b)
    (symmetric : ∀ z u v, b z u v = b z v u) (positive : ∀ z v, v ≠ 0 → 0 < b z v v)
    {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (fun z => planarCovectorEnergy b z (fderiv ℝ f z)) := by
  have cd (i : Fin 2) : Continuous (fun z => fderiv ℝ f z (![1, I] i)) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have ca := planarMetricEnergyCoefficients_continuous continuousB symmetric positive
  unfold planarCovectorEnergy
  exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ =>
    ((ca i j).mul (cd i)).mul (cd j)))

/-- By the Gauss lemma the profile has `|∇ψ_ε|_b ≤ 1/R`. -/
theorem halfStableRadialProfile_energy_le {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (symmetric : ∀ z u v, b z u v = b z v u) (positive : ∀ z v, v ≠ 0 → 0 < b z v v)
    (gauss : ∀ z v, b z z v = inner ℝ z v) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (z : ℂ) :
    planarCovectorEnergy b z (fderiv ℝ (halfStableRadialProfile R ε) z) ≤
      metricCartesianAreaDensity b z / R ^ 2 := by
  have hρ := regularizedRadius_positive hε z
  have hnorm := regularizedRadius_ge_norm ε z
  have hs := huberSlope_bounds hε (1 - regularizedRadius ε z / R)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = -huberSlope ε (1 - regularizedRadius ε z / R) / R /
      regularizedRadius ε z := ⟨_, rfl⟩
  have hderiv : fderiv ℝ (halfStableRadialProfile R ε) z = c • innerSL ℝ z := by
    rw [hc]
    exact (halfStableRadialProfile_hasFDerivAt R hε z).fderiv
  have pairing : ∀ v, b z (c • z) v = (c • innerSL ℝ z) v := by
    intro v
    simp only [map_smul, _root_.smul_apply, smul_eq_mul, gauss, innerSL_apply_apply]
  rw [hderiv, planarCovectorEnergy_eq_of_pairing symmetric positive pairing]
  have value : b z (c • z) (c • z) = c ^ 2 * ‖z‖ ^ 2 := by
    simp only [map_smul, _root_.smul_apply, smul_eq_mul, gauss, real_inner_self_eq_norm_sq]
    ring
  rw [value]
  have harea : 0 ≤ metricCartesianAreaDensity b z := Real.sqrt_nonneg _
  have ratio : ‖z‖ ^ 2 / regularizedRadius ε z ^ 2 ≤ 1 :=
    (div_le_one (by positivity)).mpr (pow_le_pow_left₀ (norm_nonneg z) hnorm 2)
  have slope : huberSlope ε (1 - regularizedRadius ε z / R) ^ 2 ≤ 1 := by
    nlinarith [hs.1, hs.2]
  have e : c ^ 2 * ‖z‖ ^ 2 = huberSlope ε (1 - regularizedRadius ε z / R) ^ 2 *
      (‖z‖ ^ 2 / regularizedRadius ε z ^ 2) / R ^ 2 := by
    rw [hc]
    ring
  have key : c ^ 2 * ‖z‖ ^ 2 ≤ 1 / R ^ 2 := by
    rw [e]
    have : huberSlope ε (1 - regularizedRadius ε z / R) ^ 2 *
        (‖z‖ ^ 2 / regularizedRadius ε z ^ 2) ≤ 1 :=
      (mul_le_mul slope ratio (by positivity) zero_le_one).trans (le_of_eq (one_mul 1))
    gcongr
  calc c ^ 2 * ‖z‖ ^ 2 * metricCartesianAreaDensity b z ≤
        1 / R ^ 2 * metricCartesianAreaDensity b z := mul_le_mul_of_nonneg_right key harea
    _ = metricCartesianAreaDensity b z / R ^ 2 := by ring

/-! ### CM II Lemma 3.1 -/

/-- The conclusion of CM II Lemma 2.15 on `D_R` in Gauss coordinates: an open `½`-stable set
`U` (the union of the `Ω_j`; `½`-stability for `|A|² = -2K` reads
`0 ≤ ∫ |∇φ|² - (-K) φ²`) and a C¹ cutoff `0 ≤ χ ≤ 1` whose support meets `D_R` only inside
`U`, with (2.16) and (2.17). -/
structure HalfStableDecomposition (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (R C₁ : ℝ) (U : Set ℂ)
    (χ : ℂ → ℝ) : Prop where
  isOpen : IsOpen U
  stable : ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
    0 ≤ planarMetricJacobiEnergy b (fun z => -coefficientSectional b z 1 I) f
  smooth : ContDiff ℝ 1 χ
  bounds : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1
  support : tsupport χ ∩ ball (0:ℂ) R ⊆ U
  area : (∫ z in ball (0:ℂ) R ∩ {z | χ z < 1}, metricCartesianAreaDensity b z) ≤ C₁ * R ^ 3
  energy : (∫ z in ball (0:ℂ) R, planarCovectorEnergy b z (fderiv ℝ χ z)) ≤ C₁ * R ^ 3

/-- **CM II Lemma 3.1, (3.2)**, in Gauss coordinates. -/
theorem half_stable_decomposition_area_bound
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (smoothB : ContDiff ℝ ∞ b)
    (symmetric : ∀ z u v, b z u v = b z v u) (positive : ∀ z v, v ≠ 0 → 0 < b z v v)
    (gauss : ∀ z v, b z z v = inner ℝ z v) (origin : ∀ u v, b 0 u v = inner ℝ u v)
    {R C₁ : ℝ} (hR : 0 < R)
    (curvature : ∀ z ∈ ball (0:ℂ) R, 0 ≤ -2 * coefficientSectional b z 1 I ∧
      -2 * coefficientSectional b z 1 I ≤ 4)
    {U : Set ℂ} {χ : ℂ → ℝ} (data : HalfStableDecomposition b R C₁ U χ) :
    (∫ τ in (0:ℝ)..R, ∫ ρ in (0:ℝ)..τ,
        polarDiskPotential b (fun w => -2 * coefficientSectional b w 1 I) ρ) =
      2 * ((∫ z in ball (0:ℂ) R, metricCartesianAreaDensity b z) - Real.pi * R ^ 2) ∧
    2 * ((∫ z in ball (0:ℂ) R, metricCartesianAreaDensity b z) - Real.pi * R ^ 2) ≤
      6 * Real.pi * R ^ 2 + 20 * C₁ * R ^ 5 := by
  have contK : Continuous (fun z => coefficientSectional b z 1 I) :=
    planar_coefficientSectional_continuous smoothB symmetric positive
  have contV : Continuous (fun w => -2 * coefficientSectional b w 1 I) :=
    continuous_const.mul contK
  have contArea : Continuous (metricCartesianAreaDensity b) :=
    metricCartesianAreaDensity_continuous smoothB.continuous
  have contW : Continuous
      (fun z => -coefficientSectional b z 1 I * metricCartesianAreaDensity b z) :=
    contK.neg.mul contArea
  have areaNonneg (z : ℂ) : 0 ≤ metricCartesianAreaDensity b z := Real.sqrt_nonneg _
  have integrableBall {f : ℂ → ℝ} (hf : Continuous f) : IntegrableOn f (ball (0:ℂ) R) :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) R)).mono_set
      ball_subset_closedBall
  have contQχ := planarCovectorEnergy_continuous smoothB.continuous symmetric positive data.smooth
  have GB : (∫ z in ball (0:ℂ) R, metricCartesianAreaDensity b z) = Real.pi * R ^ 2 +
      (∫ τ in (0:ℝ)..R, ∫ ρ in (0:ℝ)..τ,
        polarDiskPotential b (fun w => -2 * coefficientSectional b w 1 I) ρ) / 2 :=
    polar_disk_area_gauss_bonnet smoothB symmetric positive gauss origin contV
      (gauss_metric_jacobi smoothB symmetric positive gauss origin) hR.le
  have WI : (∫ τ in (0:ℝ)..R, ∫ ρ in (0:ℝ)..τ,
        polarDiskPotential b (fun w => -2 * coefficientSectional b w 1 I) ρ) =
      polarDiskPotential b
        (fun w => (R - ‖w‖) ^ 2 / 2 * (-2 * coefficientSectional b w 1 I)) R :=
    polar_iterated_potential_eq_weighted smoothB symmetric positive gauss origin contV hR.le
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∫ z in ball (0:ℂ) R, metricCartesianAreaDensity b z :=
    ⟨_, rfl⟩
  rw [← hA] at GB ⊢
  have A0 : 0 ≤ A := by
    rw [hA]
    exact setIntegral_nonneg measurableSet_ball (fun z _ => areaNonneg z)
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = ∫ z in ball (0:ℂ) R,
      -coefficientSectional b z 1 I * metricCartesianAreaDensity b z * (1 - ‖z‖ / R) ^ 2 :=
    ⟨_, rfl⟩
  have contψ₀ : Continuous (fun z : ℂ => (1 - ‖z‖ / R) ^ 2) :=
    (continuous_const.sub (continuous_norm.div_const R)).pow 2
  -- the estimate with the regularized profile, (3.3) and (3.4)
  have approx : ∀ ε > 0, Z ≤ 3 / (2 * R ^ 2) * A + 5 * C₁ * R ^ 3 +
      ε * (2 * (1 + 2 / R) * A) := by
    intro ε hε
    have c1ψ := halfStableRadialProfile_c1 R hε
    have boundψ := halfStableRadialProfile_bounds hR hε
    obtain ⟨φ, hφ⟩ : ∃ φ : ℂ → ℝ, φ = fun z => χ z * halfStableRadialProfile R ε z :=
      ⟨_, rfl⟩
    have c1φ : ContDiff ℝ 1 φ := by
      rw [hφ]
      exact data.smooth.mul c1ψ
    have cptφ : HasCompactSupport φ := by
      rw [hφ]
      exact (halfStableRadialProfile_compact hR hε).mul_left
    have suppφball : tsupport φ ⊆ ball (0:ℂ) R := by
      rw [hφ]
      exact tsupport_mul_subset_right.trans (halfStableRadialProfile_support hR hε)
    have suppφ : tsupport φ ⊆ U := by
      refine (subset_inter ?_ suppφball).trans data.support
      rw [hφ]
      exact tsupport_mul_subset_left
    have contQφ := planarCovectorEnergy_continuous smoothB.continuous symmetric positive c1φ
    have contPφ : Continuous (fun x => -coefficientSectional b x 1 I *
        metricCartesianAreaDensity b x * φ x * φ x) :=
      (contW.mul c1φ.continuous).mul c1φ.continuous
    have intPψ : IntegrableOn (fun x => -coefficientSectional b x 1 I *
        metricCartesianAreaDensity b x * halfStableRadialProfile R ε x ^ 2) (ball (0:ℂ) R) :=
      integrableBall (contW.mul (c1ψ.continuous.pow 2))
    have intPψ₀ : IntegrableOn (fun x => -coefficientSectional b x 1 I *
        metricCartesianAreaDensity b x * (1 - ‖x‖ / R) ^ 2) (ball (0:ℂ) R) :=
      integrableBall (contW.mul contψ₀)
    -- `½`-stability for `χ ψ_ε`
    have st := coordinate_local_stability_extends_to_c1 ![1, I]
      (planarMetricEnergyCoefficients_continuous smoothB.continuous symmetric positive)
      contW data.isOpen data.stable c1φ cptφ suppφ
    rw [coordinate_energy_restrict_support _ _ _ _ measurableSet_ball suppφball] at st
    have st' : (∫ x in ball (0:ℂ) R, -coefficientSectional b x 1 I *
        metricCartesianAreaDensity b x * φ x * φ x) ≤
        ∫ x in ball (0:ℂ) R, planarCovectorEnergy b x (fderiv ℝ φ x) := by
      have split : (∫ x in ball (0:ℂ) R, (planarCovectorEnergy b x (fderiv ℝ φ x) -
          -coefficientSectional b x 1 I * metricCartesianAreaDensity b x * φ x * φ x)) =
          (∫ x in ball (0:ℂ) R, planarCovectorEnergy b x (fderiv ℝ φ x)) -
          ∫ x in ball (0:ℂ) R, -coefficientSectional b x 1 I *
            metricCartesianAreaDensity b x * φ x * φ x :=
        integral_sub (integrableBall contQφ) (integrableBall contPφ)
      have st'' : 0 ≤ ∫ x in ball (0:ℂ) R, (planarCovectorEnergy b x (fderiv ℝ φ x) -
          -coefficientSectional b x 1 I * metricCartesianAreaDensity b x * φ x * φ x) := st
      linarith
    -- (3.3): the absorbing inequality and (2.17)
    have Qbound : ∀ x ∈ ball (0:ℂ) R, planarCovectorEnergy b x (fderiv ℝ φ x) ≤
        3 / (2 * R ^ 2) * metricCartesianAreaDensity b x +
          3 * planarCovectorEnergy b x (fderiv ℝ χ x) := by
      intro x _
      have dφ : fderiv ℝ φ x = χ x • fderiv ℝ (halfStableRadialProfile R ε) x +
          halfStableRadialProfile R ε x • fderiv ℝ χ x := by
        rw [hφ]
        exact ((data.smooth.differentiable one_ne_zero x).hasFDerivAt.mul
          (c1ψ.differentiable one_ne_zero x).hasFDerivAt).fderiv
      rw [dφ]
      have comb := planarCovectorEnergy_combination_le symmetric positive x
        (fderiv ℝ (halfStableRadialProfile R ε) x) (fderiv ℝ χ x) (χ x)
        (halfStableRadialProfile R ε x)
      have gψ := halfStableRadialProfile_energy_le symmetric positive gauss hR hε x
      have nψ := planarCovectorEnergy_nonneg symmetric positive x
        (fderiv ℝ (halfStableRadialProfile R ε) x)
      have nχ := planarCovectorEnergy_nonneg symmetric positive x (fderiv ℝ χ x)
      have hχ2 : χ x ^ 2 ≤ 1 := by nlinarith [data.bounds x]
      have hψ2 : halfStableRadialProfile R ε x ^ 2 ≤ 1 := by nlinarith [boundψ x]
      have t1 := mul_le_mul_of_nonneg_right hχ2 nψ
      have t2 := mul_le_mul_of_nonneg_right hψ2 nχ
      have e : 3 / 2 * (metricCartesianAreaDensity b x / R ^ 2) =
          3 / (2 * R ^ 2) * metricCartesianAreaDensity b x := by ring
      linarith
    have intQ : (∫ x in ball (0:ℂ) R, planarCovectorEnergy b x (fderiv ℝ φ x)) ≤
        3 / (2 * R ^ 2) * A + 3 * (C₁ * R ^ 3) := by
      have hg : IntegrableOn (fun x => 3 / (2 * R ^ 2) * metricCartesianAreaDensity b x +
          3 * planarCovectorEnergy b x (fderiv ℝ χ x)) (ball (0:ℂ) R) :=
        integrableBall ((continuous_const.mul contArea).add (continuous_const.mul contQχ))
      have mono := setIntegral_mono_on (integrableBall contQφ) hg measurableSet_ball Qbound
      rw [integral_add (Integrable.const_mul (integrableBall contArea) _)
        (Integrable.const_mul (integrableBall contQχ) _), integral_const_mul,
        integral_const_mul, ← hA] at mono
      linarith [data.energy]
    -- (3.4): the set `{χ < 1}`
    have meas : MeasurableSet {z : ℂ | χ z < 1} :=
      (isOpen_lt data.smooth.continuous continuous_const).measurableSet
    have pt34 : ∀ x ∈ ball (0:ℂ) R, -coefficientSectional b x 1 I *
        metricCartesianAreaDensity b x * halfStableRadialProfile R ε x ^ 2 ≤
        -coefficientSectional b x 1 I * metricCartesianAreaDensity b x * φ x * φ x +
          2 * {z : ℂ | χ z < 1}.indicator (metricCartesianAreaDensity b) x := by
      intro x hx
      have hK := curvature x hx
      have hφx : φ x = χ x * halfStableRadialProfile R ε x := by rw [hφ]
      rw [hφx]
      by_cases hlt : χ x < 1
      · rw [indicator_of_mem (show x ∈ {z : ℂ | χ z < 1} from hlt)]
        have a : 1 - χ x ^ 2 ≤ 1 := by nlinarith [data.bounds x]
        have a0 : 0 ≤ 1 - χ x ^ 2 := by nlinarith [data.bounds x]
        have bψ : halfStableRadialProfile R ε x ^ 2 ≤ 1 := by nlinarith [boundψ x]
        have h1 : 0 ≤ (1 - χ x ^ 2) * halfStableRadialProfile R ε x ^ 2 :=
          mul_nonneg a0 (sq_nonneg _)
        have h2 := mul_le_mul a bψ (sq_nonneg _) zero_le_one
        have h3 := mul_le_mul_of_nonneg_right hK.2 h1
        have h4 : -coefficientSectional b x 1 I *
            ((1 - χ x ^ 2) * halfStableRadialProfile R ε x ^ 2) ≤ 2 := by linarith
        have h5 := mul_le_mul_of_nonneg_right h4 (areaNonneg x)
        linarith
      · have h1 : χ x = 1 := le_antisymm (data.bounds x).2 (not_lt.mp hlt)
        rw [indicator_of_notMem (show x ∉ {z : ℂ | χ z < 1} from hlt), h1]
        exact le_of_eq (by ring)
    have int34 : (∫ x in ball (0:ℂ) R, -coefficientSectional b x 1 I *
        metricCartesianAreaDensity b x * halfStableRadialProfile R ε x ^ 2) ≤
        (∫ x in ball (0:ℂ) R, -coefficientSectional b x 1 I *
          metricCartesianAreaDensity b x * φ x * φ x) + 2 * (C₁ * R ^ 3) := by
      have intInd : IntegrableOn ({z : ℂ | χ z < 1}.indicator (metricCartesianAreaDensity b))
          (ball (0:ℂ) R) := (integrableBall contArea).indicator meas
      have hg : IntegrableOn (fun x => -coefficientSectional b x 1 I *
          metricCartesianAreaDensity b x * φ x * φ x +
            2 * {z : ℂ | χ z < 1}.indicator (metricCartesianAreaDensity b) x) (ball (0:ℂ) R) :=
        (integrableBall contPφ).add (Integrable.const_mul intInd 2)
      have mono := setIntegral_mono_on intPψ hg measurableSet_ball pt34
      rw [integral_add (integrableBall contPφ) (Integrable.const_mul intInd 2),
        integral_const_mul, integral_indicator meas, Measure.restrict_restrict meas,
        inter_comm] at mono
      linarith [data.area]
    -- passing from `ψ_ε` to `ψ = 1 - |z|/R`
    have pt35 : ∀ x ∈ ball (0:ℂ) R, -coefficientSectional b x 1 I *
        metricCartesianAreaDensity b x * (1 - ‖x‖ / R) ^ 2 ≤
        -coefficientSectional b x 1 I * metricCartesianAreaDensity b x *
          halfStableRadialProfile R ε x ^ 2 +
            ε * (2 * (1 + 2 / R)) * metricCartesianAreaDensity b x := by
      intro x hx
      have hK := curvature x hx
      have hxR : ‖x‖ < R := mem_ball_zero_iff.mp hx
      obtain ⟨c1, c2⟩ := halfStableRadialProfile_close hR hε hxR
      have p0 := (boundψ x).1
      have q0 : 0 ≤ 1 - ‖x‖ / R := by
        have := (div_lt_one hR).mpr hxR
        linarith
      have hdiff : (1 - ‖x‖ / R) ^ 2 - halfStableRadialProfile R ε x ^ 2 ≤
          ε * (1 + 2 / R) := by
        have m := mul_le_mul
          (show 1 - ‖x‖ / R - halfStableRadialProfile R ε x ≤ ε / 2 + ε / R by linarith)
          (show 1 - ‖x‖ / R + halfStableRadialProfile R ε x ≤ 2 by
            have : 0 ≤ ‖x‖ / R := div_nonneg (norm_nonneg x) hR.le
            linarith [(boundψ x).2])
          (by linarith) (by positivity)
        have e : (ε / 2 + ε / R) * 2 = ε * (1 + 2 / R) := by ring
        linarith
      have hdiff0 : 0 ≤ (1 - ‖x‖ / R) ^ 2 - halfStableRadialProfile R ε x ^ 2 := by
        have := mul_nonneg (sub_nonneg.mpr c1) (add_nonneg q0 p0)
        linarith
      have h3 := mul_le_mul_of_nonneg_right hK.2 hdiff0
      have h4 : -coefficientSectional b x 1 I *
          ((1 - ‖x‖ / R) ^ 2 - halfStableRadialProfile R ε x ^ 2) ≤
            2 * (ε * (1 + 2 / R)) := by linarith
      have h5 := mul_le_mul_of_nonneg_right h4 (areaNonneg x)
      linarith
    have int35 : Z ≤ (∫ x in ball (0:ℂ) R, -coefficientSectional b x 1 I *
        metricCartesianAreaDensity b x * halfStableRadialProfile R ε x ^ 2) +
        ε * (2 * (1 + 2 / R)) * A := by
      have hg : IntegrableOn (fun x => -coefficientSectional b x 1 I *
          metricCartesianAreaDensity b x * halfStableRadialProfile R ε x ^ 2 +
            ε * (2 * (1 + 2 / R)) * metricCartesianAreaDensity b x) (ball (0:ℂ) R) :=
        intPψ.add (Integrable.const_mul (integrableBall contArea) _)
      have mono := setIntegral_mono_on intPψ₀ hg measurableSet_ball pt35
      rw [integral_add intPψ (Integrable.const_mul (integrableBall contArea) _),
        integral_const_mul, ← hA, ← hZ] at mono
      exact mono
    linarith
  -- `ε → 0`
  have mainBound : Z ≤ 3 / (2 * R ^ 2) * A + 5 * C₁ * R ^ 3 := by
    apply le_of_forall_pos_le_add
    intro η hη
    have D0 : 0 ≤ 2 * (1 + 2 / R) * A := by positivity
    have hε : 0 < η / (2 * (1 + 2 / R) * A + 1) := by positivity
    have h := approx _ hε
    have small : η / (2 * (1 + 2 / R) * A + 1) * (2 * (1 + 2 / R) * A) ≤ η := by
      calc η / (2 * (1 + 2 / R) * A + 1) * (2 * (1 + 2 / R) * A) =
            η * ((2 * (1 + 2 / R) * A) / (2 * (1 + 2 / R) * A + 1)) := by ring
        _ ≤ η * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by positivity)).mpr (by linarith)) hη.le
        _ = η := mul_one η
    linarith
  -- the weighted identity and Gauss–Bonnet
  have weighted : polarDiskPotential b
      (fun w => (R - ‖w‖) ^ 2 / 2 * (-2 * coefficientSectional b w 1 I)) R = R ^ 2 * Z := by
    rw [hZ, ← integral_const_mul]
    unfold polarDiskPotential
    refine setIntegral_congr_fun measurableSet_ball (fun z _ => ?_)
    have hRne : R ≠ 0 := hR.ne'
    have h1 : (1 - ‖z‖ / R) * R = R - ‖z‖ := by rw [sub_mul, div_mul_cancel₀ _ hRne, one_mul]
    show (R - ‖z‖) ^ 2 / 2 * (-2 * coefficientSectional b z 1 I) *
        metricCartesianAreaDensity b z =
      R ^ 2 * (-coefficientSectional b z 1 I * metricCartesianAreaDensity b z *
        (1 - ‖z‖ / R) ^ 2)
    rw [← h1]
    ring
  have iterated := WI.trans weighted
  refine ⟨by linarith, ?_⟩
  have key : R ^ 2 * Z ≤ 3 / 2 * A + 5 * C₁ * R ^ 5 := by
    have h := mul_le_mul_of_nonneg_left mainBound (sq_nonneg R)
    have e1 : R ^ 2 * (3 / (2 * R ^ 2)) = 3 / 2 := by
      rw [mul_div_assoc', div_eq_div_iff (by positivity) (by norm_num)]
      ring
    have e : R ^ 2 * (3 / (2 * R ^ 2) * A + 5 * C₁ * R ^ 3) = 3 / 2 * A + 5 * C₁ * R ^ 5 := by
      rw [mul_add, ← mul_assoc, e1]
      ring
    linarith
  linarith

/-! ### CM II Corollary 1.7 for a global Gauss metric -/

/-- **CM II Corollary 1.7**: if `K ≤ 0` on `D_r` then
`t² ∫_{D_{r-2t}} |A|² ≤ 2 (Area(D_r) - π r²)`. -/
theorem polar_disk_area_curvature_bound
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (smoothB : ContDiff ℝ ∞ b)
    (symmetric : ∀ z u v, b z u v = b z v u) (positive : ∀ z v, v ≠ 0 → 0 < b z v v)
    (gauss : ∀ z v, b z z v = inner ℝ z v) (origin : ∀ u v, b 0 u v = inner ℝ u v)
    {r t : ℝ} (ht : 0 ≤ t) (fits : 2 * t ≤ r)
    (nonpositive : ∀ z ∈ ball (0:ℂ) r, 0 ≤ -2 * coefficientSectional b z 1 I) :
    t ^ 2 * polarDiskPotential b (fun w => -2 * coefficientSectional b w 1 I) (r - 2 * t) ≤
      2 * ((∫ z in ball (0:ℂ) r, metricCartesianAreaDensity b z) - Real.pi * r ^ 2) := by
  have contV : Continuous (fun w => -2 * coefficientSectional b w 1 I) :=
    continuous_const.mul (planar_coefficientSectional_continuous smoothB symmetric positive)
  have hr : 0 ≤ r := by linarith
  have GB : (∫ z in ball (0:ℂ) r, metricCartesianAreaDensity b z) = Real.pi * r ^ 2 +
      (∫ τ in (0:ℝ)..r, ∫ ρ in (0:ℝ)..τ,
        polarDiskPotential b (fun w => -2 * coefficientSectional b w 1 I) ρ) / 2 :=
    polar_disk_area_gauss_bonnet smoothB symmetric positive gauss origin contV
      (gauss_metric_jacobi smoothB symmetric positive gauss origin) hr
  have contV' : Continuous (fun w => max (-2 * coefficientSectional b w 1 I) 0) :=
    contV.max continuous_const
  have cacc := polar_potential_caccioppoli smoothB symmetric positive gauss origin contV'
    (fun z => le_max_right _ _) ht fits
  have same : ∀ ρ, ρ ≤ r →
      polarDiskPotential b (fun w => max (-2 * coefficientSectional b w 1 I) 0) ρ =
        polarDiskPotential b (fun w => -2 * coefficientSectional b w 1 I) ρ := by
    intro ρ hρ
    unfold polarDiskPotential
    refine setIntegral_congr_fun measurableSet_ball (fun z hz => ?_)
    have hz' : z ∈ ball (0:ℂ) r := ball_subset_ball hρ hz
    show max (-2 * coefficientSectional b z 1 I) 0 * metricCartesianAreaDensity b z =
      -2 * coefficientSectional b z 1 I * metricCartesianAreaDensity b z
    rw [max_eq_left (nonpositive z hz')]
  rw [same (r - 2 * t) (by linarith)] at cacc
  have sameInt : (∫ τ in (0:ℝ)..r, ∫ ρ in (0:ℝ)..τ,
      polarDiskPotential b (fun w => max (-2 * coefficientSectional b w 1 I) 0) ρ) =
      ∫ τ in (0:ℝ)..r, ∫ ρ in (0:ℝ)..τ,
        polarDiskPotential b (fun w => -2 * coefficientSectional b w 1 I) ρ := by
    apply intervalIntegral.integral_congr
    intro τ hτ
    rw [uIcc_of_le hr] at hτ
    apply intervalIntegral.integral_congr
    intro ρ hρ
    rw [uIcc_of_le hτ.1] at hρ
    exact same ρ (hρ.2.trans hτ.2)
  rw [sameInt] at cacc
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.half_stable_decomposition_area_bound
#print axioms TwoAxisHelicoid.polar_disk_area_curvature_bound
