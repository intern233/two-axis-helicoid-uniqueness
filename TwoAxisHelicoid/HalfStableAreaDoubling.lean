import TwoAxisHelicoid.HalfStableDecompositionArea
import TwoAxisHelicoid.AreaDoublingScale

/-!
# CM II Corollary 3.5 in Gauss coordinates

Let `b` be a global planar metric in Gauss form with `0 ≤ |A|² = -2K ≤ 4` on `D_{R₂}`, and
suppose the conclusion of CM II Lemma 2.15 (`HalfStableDecomposition`, constant `C₁`) holds on
every `D_r`, `R₀ ≤ r ≤ R₂`. CM II Lemma 3.1 (`half_stable_decomposition_area_bound`) gives the
polynomial growth `Area(D_r) ≤ (4π + 10 C₁) r⁵` (`half_stable_decomposition_area_growth`), and
then the doubling iteration (`area_doubling_scale`) together with CM II Corollary 1.7
(`polar_disk_area_curvature_bound`) gives **CM II (3.6)**: for `β = 4^q` there is
`R₀ ≤ R ≤ R₂ / (2β)` with

  `∫_{D_{3R}} |A|² + β⁻¹⁰ ∫_{D_{2βR}} |A|² ≤ C₂ R⁻² Area(D_R)`,   `C₂ = 20 · 4¹⁰`

(`half_stable_decomposition_doubling`). `R₂` depends only on `C₁`, `q` and `R₀`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Metric MeasureTheory
open scoped ContDiff Topology
open DifferentialGeometry.Analysis

/-- Polynomial area growth from CM II Lemma 3.1. -/
theorem half_stable_decomposition_area_growth
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (smoothB : ContDiff ℝ ∞ b)
    (symmetric : ∀ z u v, b z u v = b z v u) (positive : ∀ z v, v ≠ 0 → 0 < b z v v)
    (gauss : ∀ z v, b z z v = inner ℝ z v) (origin : ∀ u v, b 0 u v = inner ℝ u v)
    {r C₁ : ℝ} (hr : 1 ≤ r)
    (curvature : ∀ z ∈ ball (0:ℂ) r, 0 ≤ -2 * coefficientSectional b z 1 I ∧
      -2 * coefficientSectional b z 1 I ≤ 4)
    {U : Set ℂ} {χ : ℂ → ℝ} (data : HalfStableDecomposition b r C₁ U χ) :
    (∫ z in ball (0:ℂ) r, metricCartesianAreaDensity b z) ≤ (4 * Real.pi + 10 * C₁) * r ^ 5 := by
  have h := (half_stable_decomposition_area_bound smoothB symmetric positive gauss origin
    (by linarith) curvature data).2
  have r2 : r ^ 2 ≤ r ^ 5 := pow_le_pow_right₀ hr (by norm_num)
  have hpi := mul_le_mul_of_nonneg_left r2 Real.pi_pos.le
  nlinarith

/-- **CM II Corollary 3.5, (3.6)**, in Gauss coordinates. -/
theorem half_stable_decomposition_doubling {C₁ R₀ : ℝ} (hR₀ : 1 ≤ R₀) (q : ℕ) :
    ∃ R₂ : ℝ, R₀ ≤ R₂ ∧ ∀ b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ, ContDiff ℝ ∞ b →
      (∀ z u v, b z u v = b z v u) → (∀ z v, v ≠ 0 → 0 < b z v v) →
      (∀ z v, b z z v = inner ℝ z v) → (∀ u v, b 0 u v = inner ℝ u v) →
      (∀ z ∈ ball (0:ℂ) R₂, 0 ≤ -2 * coefficientSectional b z 1 I ∧
        -2 * coefficientSectional b z 1 I ≤ 4) →
      (∀ r ∈ Icc R₀ R₂, ∃ U : Set ℂ, ∃ χ : ℂ → ℝ, HalfStableDecomposition b r C₁ U χ) →
      ∃ R ∈ Icc R₀ (R₂ / (2 * 4 ^ q)),
        polarDiskPotential b (fun w => -2 * coefficientSectional b w 1 I) (3 * R) +
          ((4:ℝ) ^ q)⁻¹ ^ 10 *
            polarDiskPotential b (fun w => -2 * coefficientSectional b w 1 I) (2 * 4 ^ q * R) ≤
        20 * 4 ^ 10 / R ^ 2 * ∫ z in ball (0:ℂ) R, metricCartesianAreaDensity b z := by
  obtain ⟨R₂, hR₂, hdouble⟩ := area_doubling_scale (C := 4 * Real.pi + 10 * C₁) hR₀ q
  refine ⟨R₂, hR₂, ?_⟩
  intro b smoothB symmetric positive gauss origin curvature decomposition
  have contArea : Continuous (metricCartesianAreaDensity b) :=
    metricCartesianAreaDensity_continuous smoothB.continuous
  have areaNonneg (z : ℂ) : 0 ≤ metricCartesianAreaDensity b z := Real.sqrt_nonneg _
  obtain ⟨Aof, hAof⟩ : ∃ f : ℝ → ℝ, f = fun r => ∫ z in ball (0:ℂ) r, metricCartesianAreaDensity b z :=
    ⟨_, rfl⟩
  have hA (r : ℝ) : Aof r = ∫ z in ball (0:ℂ) r, metricCartesianAreaDensity b z := by rw [hAof]
  have mono : MonotoneOn Aof (Icc R₀ R₂) := by
    intro r _ s _ hrs
    rw [hA, hA]
    exact setIntegral_mono_set
      ((contArea.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) s)).mono_set
        ball_subset_closedBall)
      (Filter.Eventually.of_forall (fun z => areaNonneg z)) (ball_subset_ball hrs).eventuallyLE
  have lowerArea : ∀ r ∈ Icc R₀ R₂, Real.pi * r ^ 2 ≤ Aof r := by
    intro r hr
    have h := polar_disk_area_curvature_bound smoothB symmetric positive gauss origin
      (r := r) (t := 0) le_rfl (by linarith [hr.1])
      (fun z hz => (curvature z (ball_subset_ball hr.2 hz)).1)
    have z0 : (0:ℝ) ^ 2 * polarDiskPotential b (fun w => -2 * coefficientSectional b w 1 I)
        (r - 2 * 0) = 0 := by ring
    rw [hA]
    linarith
  have pos : ∀ r ∈ Icc R₀ R₂, 0 < Aof r := by
    intro r hr
    have : 0 < Real.pi * r ^ 2 := by
      have : 0 < r := by linarith [hr.1]
      positivity
    linarith [lowerArea r hr]
  have lower : R₀ ^ 2 ≤ Aof R₀ := by
    have h := lowerArea R₀ ⟨le_rfl, hR₂⟩
    have : R₀ ^ 2 ≤ Real.pi * R₀ ^ 2 := by
      have := Real.pi_gt_three
      nlinarith [sq_nonneg R₀]
    linarith
  have growth : ∀ r ∈ Icc R₀ R₂, Aof r ≤ (4 * Real.pi + 10 * C₁) * r ^ 5 := by
    intro r hr
    obtain ⟨U, χ, data⟩ := decomposition r hr
    rw [hA]
    exact half_stable_decomposition_area_growth smoothB symmetric positive gauss origin
      (by linarith [hr.1]) (fun z hz => curvature z (ball_subset_ball hr.2 hz)) data
  obtain ⟨R, hR, hβR, d1, d2⟩ := hdouble Aof mono pos lower growth
  refine ⟨R, hR, ?_⟩
  have R1 : 1 ≤ R := hR₀.trans hR.1
  have Rpos : 0 < R := by linarith
  have hβ1 : (1:ℝ) ≤ 4 ^ q := one_le_pow₀ (by norm_num)
  have h4R : 4 * R ≤ R₂ := by
    have : 4 * R ≤ 4 * 4 ^ q * R := by nlinarith
    linarith
  -- Corollary 1.7 at `r = 4R`, `t = R/2` and at `r = 4βR`, `t = βR`
  have c1 := polar_disk_area_curvature_bound smoothB symmetric positive gauss origin
    (r := 4 * R) (t := R / 2) (by positivity) (by linarith)
    (fun z hz => (curvature z (ball_subset_ball h4R hz)).1)
  have e1 : 4 * R - 2 * (R / 2) = 3 * R := by ring
  rw [e1] at c1
  have c2 := polar_disk_area_curvature_bound smoothB symmetric positive gauss origin
    (r := 4 * 4 ^ q * R) (t := 4 ^ q * R) (by positivity) (by nlinarith)
    (fun z hz => (curvature z (ball_subset_ball hβR hz)).1)
  have e2 : 4 * 4 ^ q * R - 2 * (4 ^ q * R) = 2 * 4 ^ q * R := by ring
  rw [e2] at c2
  rw [← hA (4 * R)] at c1
  rw [← hA (4 * 4 ^ q * R)] at c2
  rw [← hA R]
  obtain ⟨X, hX⟩ : ∃ X : ℝ,
      X = polarDiskPotential b (fun w => -2 * coefficientSectional b w 1 I) (3 * R) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ,
      Y = polarDiskPotential b (fun w => -2 * coefficientSectional b w 1 I) (2 * 4 ^ q * R) :=
    ⟨_, rfl⟩
  rw [← hX] at c1 ⊢
  rw [← hY] at c2 ⊢
  have Y0 : 0 ≤ Y := by
    rw [hY]
    refine setIntegral_nonneg measurableSet_ball (fun z hz => ?_)
    have h2 : 2 * 4 ^ q * R ≤ R₂ := by nlinarith
    exact mul_nonneg (curvature z (ball_subset_ball h2 hz)).1 (areaNonneg z)
  have a0 : 0 < Aof R := pos R ⟨hR.1, by
    have : R ≤ 4 * 4 ^ q * R := by nlinarith
    linarith⟩
  have bound1 : R ^ 2 * X ≤ 16 * 4 ^ 10 * Aof R := by
    nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg (4 * R))]
  have hγ0 : 0 ≤ ((4:ℝ) ^ q)⁻¹ ^ 10 := by positivity
  have hγ : ((4:ℝ) ^ q)⁻¹ ^ 10 * ((4:ℝ) ^ q) ^ 10 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
  have bound2 : R ^ 2 * (((4:ℝ) ^ q)⁻¹ ^ 10 * Y) ≤ 4 * 4 ^ 10 * Aof R := by
    have c2' : (4 ^ q * R) ^ 2 * Y ≤ 4 * (4 * 4 ^ q) ^ 10 * Aof R := by
      nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg (4 * 4 ^ q * R))]
    have step := mul_le_mul_of_nonneg_left c2' hγ0
    have rhs : ((4:ℝ) ^ q)⁻¹ ^ 10 * (4 * (4 * 4 ^ q) ^ 10 * Aof R) = 4 * 4 ^ 10 * Aof R := by
      calc ((4:ℝ) ^ q)⁻¹ ^ 10 * (4 * (4 * 4 ^ q) ^ 10 * Aof R) =
            4 * 4 ^ 10 * Aof R * (((4:ℝ) ^ q)⁻¹ ^ 10 * ((4:ℝ) ^ q) ^ 10) := by ring
        _ = 4 * 4 ^ 10 * Aof R := by rw [hγ, mul_one]
    have lhs : R ^ 2 * (((4:ℝ) ^ q)⁻¹ ^ 10 * Y) ≤
        ((4:ℝ) ^ q)⁻¹ ^ 10 * ((4 ^ q * R) ^ 2 * Y) := by
      have h1 : (1:ℝ) ≤ ((4:ℝ) ^ q) ^ 2 := one_le_pow₀ hβ1
      have h2 : 0 ≤ R ^ 2 * (((4:ℝ) ^ q)⁻¹ ^ 10 * Y) := by positivity
      calc R ^ 2 * (((4:ℝ) ^ q)⁻¹ ^ 10 * Y) = 1 * (R ^ 2 * (((4:ℝ) ^ q)⁻¹ ^ 10 * Y)) :=
            (one_mul _).symm
        _ ≤ ((4:ℝ) ^ q) ^ 2 * (R ^ 2 * (((4:ℝ) ^ q)⁻¹ ^ 10 * Y)) :=
            mul_le_mul_of_nonneg_right h1 h2
        _ = ((4:ℝ) ^ q)⁻¹ ^ 10 * ((4 ^ q * R) ^ 2 * Y) := by ring
    linarith
  have e : 20 * 4 ^ 10 / R ^ 2 * Aof R = 20 * 4 ^ 10 * Aof R / R ^ 2 := by ring
  rw [e, le_div_iff₀ (by positivity)]
  nlinarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.half_stable_decomposition_doubling
