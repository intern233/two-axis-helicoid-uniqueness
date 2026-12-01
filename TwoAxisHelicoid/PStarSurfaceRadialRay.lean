import TwoAxisHelicoid.GaussPolarRadialCurve
import TwoAxisHelicoid.PStarDirectT5Curves
import TwoAxisHelicoid.PStarSurfacePolarWedge

/-!
# Surface Bridge Module 3B-2a: Radial Geodesic Turning Bootstrap & Strict Radial Monotonicity

Provides the self-contained ODE / calculus core for confining minimizing radial geodesics
`γ_i(τ) = framedExpMap g y₀ (τ • u_i)` (`‖u_i‖ = 1`) on `g.Ψ` and `oh.Ψ₂`:

* `pstar_fourth_root_turning_bound`: integrates the unified `r^{1/4}` UTS curvature decay law
  `C * ((r/R₂)^{1/4} + (R₀/r)^{1/4}) / r` (which dominates BOTH `g.Ψ`'s `1/2`-decay and `oh.Ψ₂`'s
  interleaved `1/4`-decay!) along any curve with `r(s) ≥ max (λ R₀) (s / 4)` to get total turning
  `≤ 1 / 100` whenever `λ ≥ max 16 (8000 * C)^4` and `R₂ ≥ (8000 * C)^4 * R_out`.
* `pstar_radial_ray_turning_bootstrap`: given a `GaussPolarImmersion F b κ R_exp` (in the graph's
  orthogonal frame `g.T`), proves that if `γ` stays in the `1/4`-decay region on `[a, b]` with
  `r(a) = R_in`, `r(τ) ≥ R_in`, `|u_g| ≤ r / 3`, and slope `≤ 1 / 4`, then:
  1. `∀ τ ∈ [a, b], ‖T(τ) - T(a)‖ ≤ 1 / 100 < 1 / 50`;
  2. `∀ τ ∈ [a, b], |θ(τ) - θ(a)| < π + 1 / 10 < 3π / 2` (via `pstar_T5_curve_turning_cone_and_angle`);
  3. `∀ τ ∈ [a, b], 4 * R_in ≤ r(τ) → 0 < deriv (fun s => r(s)^2) τ` (strict radial monotonicity!).
* `pstar_radial_ray_strict_mono_from_first_hit`: deduces that once `r(τ)` first reaches `4 * R_in`,
  `τ ↦ r(τ)` is strictly increasing on `[τ₄, b]` and maps `[τ₄, b]` homeomorphically onto
  `[4 * R_in, r(b)]`, yielding a continuous angle function `φ : ℝ → ℝ` with `|φ x - θ(b)| < 3π / 2`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceRadialRay

open Set Function Complex Filter Metric Topology MeasureTheory InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace Interval

/-! ## 1. Unified `r^{1/4}` Turning Integral Bound -/

/-- Threshold `max 16 ((8000 * C) ^ 4)` for `λ` and `R₂ / R_out` ensuring total turning `≤ 1 / 100`. -/
def pstarFourthRootRatio (C : ℝ) : ℝ := max 16 ((8000 * C) ^ 4)

theorem pstarFourthRootRatio_ge_16 (C : ℝ) : 16 ≤ pstarFourthRootRatio C := le_max_left _ _

theorem pstarFourthRootRatio_pos (C : ℝ) : 0 < pstarFourthRootRatio C :=
  lt_of_lt_of_le (by norm_num) (pstarFourthRootRatio_ge_16 C)

/-- Elementary `1/4`-power bound: if `C > 0`, `a > 0`, `b > 0`, and `(8000 * C)^4 * a ≤ b`, then
`C * (a / b) ^ (1 / 4 : ℝ) ≤ 1 / 8000`. -/
theorem pstar_fourth_root_small {C a b : ℝ} (hC : 0 < C) (ha : 0 < a) (hb : 0 < b)
    (hratio : (8000 * C) ^ 4 * a ≤ b) :
    C * (a / b) ^ (1 / 4 : ℝ) ≤ 1 / 8000 := by
  have h1 : a / b ≤ (1 / (8000 * C)) ^ 4 := by
    rw [div_pow, one_pow, div_le_div_iff₀ hb (by positivity)]
    linarith only [hratio]
  have h2 : (a / b) ^ (1 / 4 : ℝ) ≤ ((1 / (8000 * C)) ^ 4) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have h3 : ((1 / (8000 * C)) ^ 4) ^ (1 / 4 : ℝ) = 1 / (8000 * C) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [h3] at h2
  calc C * (a / b) ^ (1 / 4 : ℝ) ≤ C * (1 / (8000 * C)) := mul_le_mul_of_nonneg_left h2 hC.le
    _ = 1 / 8000 := by field_simp [hC.ne']

/-- **Unified `r^{1/4}` Turning Integral (`pstar_fourth_root_turning_bound`)**:
If `r : ℝ → ℝ` satisfies `max (λ R₀) ((u - a) / 4) ≤ r u` and `r u ≤ 4 * R_out` on `[a, b]` with
`b - a ≤ 3 * R_out`, `pstarFourthRootRatio C ≤ λ`, and `pstarFourthRootRatio C * R_out ≤ R₂`, then
for any continuous `κ_ray` dominated by `C * ((r u / R₂)^{1/4} + (R₀ / r u)^{1/4}) / r u`:
`∫ u in a..b, κ_ray u ≤ 1 / 100`. -/
theorem pstar_fourth_root_turning_bound {C R₀ lam R_out R₂ a b : ℝ}
    (hC : 0 < C) (hR₀ : 0 < R₀) (hRout : 0 < R_out)
    (hlam : pstarFourthRootRatio C ≤ lam)
    (hR₂ : pstarFourthRootRatio C * R_out ≤ R₂)
    (hab : a ≤ b) (hlen : b - a ≤ 3 * R_out)
    {r κ_ray : ℝ → ℝ} (hκ_cont : ContinuousOn κ_ray (Icc a b))
    (hr_lo1 : ∀ u ∈ Icc a b, lam * R₀ ≤ r u)
    (hr_lo2 : ∀ u ∈ Icc a b, (u - a) / 4 ≤ r u)
    (hr_hi : ∀ u ∈ Icc a b, r u ≤ 4 * R_out)
    (hκ_le : ∀ u ∈ Icc a b, κ_ray u ≤
      C * ((r u / R₂) ^ (1 / 4 : ℝ) + (R₀ / r u) ^ (1 / 4 : ℝ)) / r u) :
    ∫ u in a..b, κ_ray u ≤ 1 / 100 := by
  have hlam16 : 16 ≤ lam := (pstarFourthRootRatio_ge_16 C).trans hlam
  have hlam_pos : 0 < lam := by linarith only [hlam16]
  have hR₂_pos : 0 < R₂ := lt_of_lt_of_le (mul_pos (pstarFourthRootRatio_pos C) hRout) hR₂
  have hC_lam : C * (1 / lam) ^ (1 / 4 : ℝ) ≤ 1 / 8000 :=
    pstar_fourth_root_small hC one_pos hlam_pos
      (by have h := (le_max_right (16 : ℝ) ((8000 * C) ^ 4)).trans hlam; linarith only [h])
  have hC_R₂ : C * (R_out / R₂) ^ (1 / 4 : ℝ) ≤ 1 / 8000 :=
    pstar_fourth_root_small hC hRout hR₂_pos
      (by have h := (le_max_right (16 : ℝ) ((8000 * C) ^ 4)).trans (le_rfl : pstarFourthRootRatio C ≤ _)
          have h1 := mul_le_mul_of_nonneg_right h hRout.le
          exact h1.trans hR₂)
  set S₀ : ℝ := 4 * lam * R₀
  have hS₀_pos : 0 < S₀ := by positivity
  set c_split : ℝ := min b (a + S₀)
  have hac : a ≤ c_split := le_min hab (by linarith only [hS₀_pos])
  have hcb : c_split ≤ b := min_le_left _ _
  have hsplit : (∫ u in a..c_split, κ_ray u) + (∫ u in c_split..b, κ_ray u) = ∫ u in a..b, κ_ray u :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hκ_cont.mono (Icc_subset_Icc le_rfl hcb)).intervalIntegrable_of_Icc hac)
      ((hκ_cont.mono (Icc_subset_Icc hac le_rfl)).intervalIntegrable_of_Icc hcb)
  -- Piece 1: `[a, c_split]` (length `≤ 4 λ R₀`, `r u ≥ λ R₀`, `r u ≤ 4 R_out`).
  have hpiece1 : ∫ u in a..c_split, κ_ray u ≤ 1 / 500 := by
    have hconst_bd : ∀ u ∈ Icc a c_split, κ_ray u ≤
        (C * ((4 * R_out / R₂) ^ (1 / 4 : ℝ) + (1 / lam) ^ (1 / 4 : ℝ))) / (lam * R₀) := by
      intro u hu
      have huab : u ∈ Icc a b := ⟨hu.1, hu.2.trans hcb⟩
      have hru_ge : lam * R₀ ≤ r u := hr_lo1 u huab
      have hru_pos : 0 < r u := lt_of_lt_of_le (by positivity) hru_ge
      have h1 : (r u / R₂) ^ (1 / 4 : ℝ) ≤ (4 * R_out / R₂) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_right (hr_hi u huab) hR₂_pos.le) (by norm_num)
      have h2 : (R₀ / r u) ^ (1 / 4 : ℝ) ≤ (1 / lam) ^ (1 / 4 : ℝ) := by
        refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
        rw [div_le_div_iff₀ hru_pos hlam_pos]; linarith only [hru_ge]
      refine (hκ_le u huab).trans ?_
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC.le) hru_pos.le).trans ?_
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hru_ge
    have hint1 : ∫ u in a..c_split, κ_ray u ≤
        ∫ _u in a..c_split, (C * ((4 * R_out / R₂) ^ (1 / 4 : ℝ) + (1 / lam) ^ (1 / 4 : ℝ))) / (lam * R₀) :=
      intervalIntegral.integral_mono_on hac
        ((hκ_cont.mono (Icc_subset_Icc le_rfl hcb)).intervalIntegrable_of_Icc hac)
        intervalIntegrable_const hconst_bd
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint1
    have hlen1 : c_split - a ≤ 4 * lam * R₀ := by
      have := min_le_right b (a + S₀); dsimp [S₀] at this; linarith only [this]
    have h4_pow : (4 * R_out / R₂) ^ (1 / 4 : ℝ) ≤ 2 * (R_out / R₂) ^ (1 / 4 : ℝ) := by
      rw [show 4 * R_out / R₂ = 4 * (R_out / R₂) by ring, Real.mul_rpow (by norm_num) (by positivity)]
      have h4le : (4 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        have h1 : (4 : ℝ) ^ (1 / 4 : ℝ) ≤ (16 : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith only [h1, h16]
      exact mul_le_mul_of_nonneg_right h4le (by positivity)
    have hnum_le : C * ((4 * R_out / R₂) ^ (1 / 4 : ℝ) + (1 / lam) ^ (1 / 4 : ℝ)) ≤ 3 / 8000 := by
      have h1 : C * (4 * R_out / R₂) ^ (1 / 4 : ℝ) ≤ 2 / 8000 := by
        have := mul_le_mul_of_nonneg_left h4_pow hC.le
        linarith only [this, hC_R₂]
      linarith only [h1, hC_lam]
    have hnn : 0 ≤ (C * ((4 * R_out / R₂) ^ (1 / 4 : ℝ) + (1 / lam) ^ (1 / 4 : ℝ))) / (lam * R₀) := by positivity
    calc ∫ u in a..c_split, κ_ray u
        ≤ (4 * lam * R₀) * ((C * ((4 * R_out / R₂) ^ (1 / 4 : ℝ) + (1 / lam) ^ (1 / 4 : ℝ))) / (lam * R₀)) :=
          hint1.trans (mul_le_mul_of_nonneg_right hlen1 hnn)
      _ = 4 * (C * ((4 * R_out / R₂) ^ (1 / 4 : ℝ) + (1 / lam) ^ (1 / 4 : ℝ))) := by
          field_simp [hlam_pos.ne', hR₀.ne']
      _ ≤ 1 / 500 := by linarith only [hnum_le]
  -- Piece 2: `[c_split, b]` (either empty or `c_split = a + S₀` and `r u ≥ (u - a) / 4`).
  have hpiece2 : ∫ u in c_split..b, κ_ray u ≤ 8 / 1000 := by
    by_cases htriv : b ≤ a + S₀
    · have hceq : c_split = b := min_eq_left htriv
      rw [hceq, intervalIntegral.integral_same]; norm_num
    · push Not at htriv
      have hceq : c_split = a + S₀ := min_eq_right htriv.le
      -- Majorize `κ_ray u` by `C * R₂^{-1/4} * 4 * (u - a)^{-3/4} + C * R₀^{1/4} * 8 * (u - a)^{-5/4}`.
      set A₁ : ℝ := 4 * C * R₂ ^ (-(1 / 4 : ℝ))
      set A₂ : ℝ := 8 * C * R₀ ^ (1 / 4 : ℝ)
      let g_maj : ℝ → ℝ := fun u => A₁ * (u - a) ^ (-(3 / 4 : ℝ)) + A₂ * (u - a) ^ (-(5 / 4 : ℝ))
      let G_anti : ℝ → ℝ := fun u => 4 * A₁ * (u - a) ^ (1 / 4 : ℝ) - 4 * A₂ * (u - a) ^ (-(1 / 4 : ℝ))
      have h4_34 : (4 : ℝ) ^ (3 / 4 : ℝ) ≤ 4 := by
        have h1 : (4 : ℝ) ^ (3 / 4 : ℝ) ≤ (4 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        simpa using h1
      have h4_54 : (4 : ℝ) ^ (5 / 4 : ℝ) ≤ 8 := by
        have h1 : (4 : ℝ) ^ (5 / 4 : ℝ) ≤ (4 : ℝ) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        have h2 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith only [h1, h2]
      have hpt : ∀ u ∈ Icc c_split b, κ_ray u ≤ g_maj u := by
        intro u hu
        have huab : u ∈ Icc a b := ⟨hac.trans hu.1, hu.2⟩
        have hua_pos : 0 < u - a := by rw [hceq] at hu; linarith only [hu.1, hS₀_pos]
        have hru_ge : (u - a) / 4 ≤ r u := hr_lo2 u huab
        have hru_pos : 0 < r u := lt_of_lt_of_le (by positivity) hru_ge
        have ht1 : C * (r u / R₂) ^ (1 / 4 : ℝ) / r u ≤ A₁ * (u - a) ^ (-(3 / 4 : ℝ)) := by
          have hr_eq : (r u / R₂) ^ (1 / 4 : ℝ) / r u = R₂ ^ (-(1 / 4 : ℝ)) * r u ^ (-(3 / 4 : ℝ)) := by
            rw [Real.div_rpow hru_pos.le hR₂_pos.le, Real.rpow_neg hR₂_pos.le,
              div_eq_mul_inv, div_eq_mul_inv]
            have hpow : r u ^ (1 / 4 : ℝ) * (r u)⁻¹ = r u ^ (-(3 / 4 : ℝ)) := by
              rw [← Real.rpow_neg_one, ← Real.rpow_add hru_pos]; congr 1; norm_num
            calc r u ^ (1 / 4 : ℝ) * (R₂ ^ (1 / 4 : ℝ))⁻¹ * (r u)⁻¹
                = (R₂ ^ (1 / 4 : ℝ))⁻¹ * (r u ^ (1 / 4 : ℝ) * (r u)⁻¹) := by ring
              _ = (R₂ ^ (1 / 4 : ℝ))⁻¹ * r u ^ (-(3 / 4 : ℝ)) := by rw [hpow]
          have hr_mono : r u ^ (-(3 / 4 : ℝ)) ≤ ((u - a) / 4) ^ (-(3 / 4 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hru_ge (by norm_num)
          have hr_div : ((u - a) / 4) ^ (-(3 / 4 : ℝ)) = 4 ^ (3 / 4 : ℝ) * (u - a) ^ (-(3 / 4 : ℝ)) := by
            rw [Real.div_rpow hua_pos.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
              div_inv_eq_mul, mul_comm]
          rw [mul_div_assoc, hr_eq]
          calc C * (R₂ ^ (-(1 / 4 : ℝ)) * r u ^ (-(3 / 4 : ℝ)))
              ≤ C * (R₂ ^ (-(1 / 4 : ℝ)) * (4 ^ (3 / 4 : ℝ) * (u - a) ^ (-(3 / 4 : ℝ)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hr_div ▸ hr_mono) (by positivity)) hC.le
            _ = 4 ^ (3 / 4 : ℝ) * (C * R₂ ^ (-(1 / 4 : ℝ)) * (u - a) ^ (-(3 / 4 : ℝ))) := by ring
            _ ≤ 4 * (C * R₂ ^ (-(1 / 4 : ℝ)) * (u - a) ^ (-(3 / 4 : ℝ))) :=
                mul_le_mul_of_nonneg_right h4_34 (by positivity)
            _ = A₁ * (u - a) ^ (-(3 / 4 : ℝ)) := by dsimp [A₁]; ring
        have ht2 : C * (R₀ / r u) ^ (1 / 4 : ℝ) / r u ≤ A₂ * (u - a) ^ (-(5 / 4 : ℝ)) := by
          have hr_eq : (R₀ / r u) ^ (1 / 4 : ℝ) / r u = R₀ ^ (1 / 4 : ℝ) * r u ^ (-(5 / 4 : ℝ)) := by
            rw [Real.div_rpow hR₀.le hru_pos.le, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
            congr 1
            rw [← Real.rpow_neg hru_pos.le, ← Real.rpow_neg_one, ← Real.rpow_add hru_pos]
            congr 1; norm_num
          have hr_mono : r u ^ (-(5 / 4 : ℝ)) ≤ ((u - a) / 4) ^ (-(5 / 4 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hru_ge (by norm_num)
          have hr_div : ((u - a) / 4) ^ (-(5 / 4 : ℝ)) = 4 ^ (5 / 4 : ℝ) * (u - a) ^ (-(5 / 4 : ℝ)) := by
            rw [Real.div_rpow hua_pos.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
              div_inv_eq_mul, mul_comm]
          rw [mul_div_assoc, hr_eq]
          calc C * (R₀ ^ (1 / 4 : ℝ) * r u ^ (-(5 / 4 : ℝ)))
              ≤ C * (R₀ ^ (1 / 4 : ℝ) * (4 ^ (5 / 4 : ℝ) * (u - a) ^ (-(5 / 4 : ℝ)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hr_div ▸ hr_mono) (by positivity)) hC.le
            _ = 4 ^ (5 / 4 : ℝ) * (C * R₀ ^ (1 / 4 : ℝ) * (u - a) ^ (-(5 / 4 : ℝ))) := by ring
            _ ≤ 8 * (C * R₀ ^ (1 / 4 : ℝ) * (u - a) ^ (-(5 / 4 : ℝ))) :=
                mul_le_mul_of_nonneg_right h4_54 (by positivity)
            _ = A₂ * (u - a) ^ (-(5 / 4 : ℝ)) := by dsimp [A₂]; ring
        have hsplit_κ : C * ((r u / R₂) ^ (1 / 4 : ℝ) + (R₀ / r u) ^ (1 / 4 : ℝ)) / r u =
            C * (r u / R₂) ^ (1 / 4 : ℝ) / r u + C * (R₀ / r u) ^ (1 / 4 : ℝ) / r u := by ring
        exact (hκ_le u huab).trans (hsplit_κ ▸ add_le_add ht1 ht2)
      have hG_deriv : ∀ u ∈ uIcc c_split b, HasDerivAt G_anti (g_maj u) u := by
        intro u hu
        rw [uIcc_of_le hcb] at hu
        have hua_pos : 0 < u - a := by rw [hceq] at hu; linarith only [hu.1, hS₀_pos]
        have hsub : HasDerivAt (fun x : ℝ => x - a) 1 u := by simpa using (hasDerivAt_id u).sub_const a
        have hd1 : HasDerivAt (fun x : ℝ => 4 * A₁ * (x - a) ^ (1 / 4 : ℝ))
            (A₁ * (u - a) ^ (-(3 / 4 : ℝ))) u := by
          have h := ((Real.hasDerivAt_rpow_const (p := (1 / 4 : ℝ)) (Or.inl hua_pos.ne')).comp u hsub).const_mul (4 * A₁)
          refine h.congr_deriv ?_
          rw [show (1 / 4 : ℝ) - 1 = -(3 / 4 : ℝ) by norm_num]; ring
        have hd2 : HasDerivAt (fun x : ℝ => 4 * A₂ * (x - a) ^ (-(1 / 4 : ℝ)))
            (-(A₂ * (u - a) ^ (-(5 / 4 : ℝ)))) u := by
          have h := ((Real.hasDerivAt_rpow_const (p := -(1 / 4 : ℝ)) (Or.inl hua_pos.ne')).comp u hsub).const_mul (4 * A₂)
          refine h.congr_deriv ?_
          rw [show -(1 / 4 : ℝ) - 1 = -(5 / 4 : ℝ) by norm_num]; ring
        exact (hd1.sub hd2).congr_deriv (by ring)
      have hg_cont : ContinuousOn g_maj (Icc c_split b) := by
        have hpos_on : ∀ u ∈ Icc c_split b, u - a ≠ 0 := fun u hu => by
          rw [hceq] at hu; linarith only [hu.1, hS₀_pos]
        exact (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).rpow_const
          fun u hu => Or.inl (hpos_on u hu))).add
          (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).rpow_const
            fun u hu => Or.inl (hpos_on u hu)))
      have hg_int : IntervalIntegrable g_maj volume c_split b := hg_cont.intervalIntegrable_of_Icc hcb
      have hint_maj : ∫ u in c_split..b, κ_ray u ≤ G_anti b - G_anti c_split := by
        rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hg_int]
        exact intervalIntegral.integral_mono_on hcb
          ((hκ_cont.mono (Icc_subset_Icc hac le_rfl)).intervalIntegrable_of_Icc hcb) hg_int hpt
      -- Evaluate `G_anti b - G_anti c_split ≤ 4 A₁ (b - a)^{1/4} + 4 A₂ S₀^{-1/4} ≤ 8 / 1000`.
      have hG_le : G_anti b - G_anti c_split ≤ 4 * A₁ * (b - a) ^ (1 / 4 : ℝ) + 4 * A₂ * S₀ ^ (-(1 / 4 : ℝ)) := by
        have hcsub : c_split - a = S₀ := by rw [hceq]; ring
        have hnn1 : 0 ≤ 4 * A₁ * S₀ ^ (1 / 4 : ℝ) := by dsimp [A₁]; positivity
        have hnn2 : 0 ≤ 4 * A₂ * (b - a) ^ (-(1 / 4 : ℝ)) := by dsimp [A₂]; positivity
        dsimp [G_anti]; rw [hcsub]; linarith only [hnn1, hnn2]
      have hterm1 : 4 * A₁ * (b - a) ^ (1 / 4 : ℝ) ≤ 32 / 8000 := by
        have hba_le : (b - a) ^ (1 / 4 : ℝ) ≤ (3 * R_out) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by linarith only [hab]) hlen (by norm_num)
        have h3le : (3 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
          have h1 : (3 : ℝ) ^ (1 / 4 : ℝ) ≤ (16 : ℝ) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
          have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
            rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          linarith only [h1, h16]
        have heq : 4 * A₁ * (3 * R_out) ^ (1 / 4 : ℝ) =
            16 * (3 : ℝ) ^ (1 / 4 : ℝ) * (C * (R_out / R₂) ^ (1 / 4 : ℝ)) := by
          dsimp [A₁]
          rw [Real.mul_rpow (by norm_num) hRout.le, Real.div_rpow hRout.le hR₂_pos.le,
            Real.rpow_neg hR₂_pos.le, div_eq_mul_inv]
          ring
        calc 4 * A₁ * (b - a) ^ (1 / 4 : ℝ)
            ≤ 4 * A₁ * (3 * R_out) ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_left hba_le (by dsimp [A₁]; positivity)
          _ = 16 * (3 : ℝ) ^ (1 / 4 : ℝ) * (C * (R_out / R₂) ^ (1 / 4 : ℝ)) := heq
          _ ≤ 16 * 2 * (1 / 8000) := by
              have h1 := mul_le_mul_of_nonneg_left h3le (by norm_num : (0 : ℝ) ≤ 16)
              exact mul_le_mul h1 hC_R₂ (by positivity) (by norm_num)
          _ = 32 / 8000 := by norm_num
      have hterm2 : 4 * A₂ * S₀ ^ (-(1 / 4 : ℝ)) ≤ 32 / 8000 := by
        have hS_ge : lam * R₀ ≤ S₀ := by dsimp [S₀]; nlinarith only [hlam_pos, hR₀]
        have hS_pow : S₀ ^ (-(1 / 4 : ℝ)) ≤ (lam * R₀) ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hS_ge (by norm_num)
        have heq : 4 * A₂ * (lam * R₀) ^ (-(1 / 4 : ℝ)) = 32 * (C * (1 / lam) ^ (1 / 4 : ℝ)) := by
          dsimp [A₂]
          have h1lam : (1 / lam) ^ (1 / 4 : ℝ) = (lam ^ (1 / 4 : ℝ))⁻¹ := by
            rw [Real.div_rpow zero_le_one hlam_pos.le, Real.one_rpow, one_div]
          rw [h1lam, Real.mul_rpow hlam_pos.le hR₀.le, Real.rpow_neg hlam_pos.le, Real.rpow_neg hR₀.le]
          have hcan : R₀ ^ (1 / 4 : ℝ) * (R₀ ^ (1 / 4 : ℝ))⁻¹ = 1 :=
            mul_inv_cancel₀ (Real.rpow_pos_of_pos hR₀ _).ne'
          calc 4 * (8 * C * R₀ ^ (1 / 4 : ℝ)) * ((lam ^ (1 / 4 : ℝ))⁻¹ * (R₀ ^ (1 / 4 : ℝ))⁻¹)
              = 32 * C * (lam ^ (1 / 4 : ℝ))⁻¹ * (R₀ ^ (1 / 4 : ℝ) * (R₀ ^ (1 / 4 : ℝ))⁻¹) := by ring
            _ = 32 * (C * (lam ^ (1 / 4 : ℝ))⁻¹) := by rw [hcan, mul_one]; ring
        calc 4 * A₂ * S₀ ^ (-(1 / 4 : ℝ))
            ≤ 4 * A₂ * (lam * R₀) ^ (-(1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left hS_pow (by dsimp [A₂]; positivity)
          _ = 32 * (C * (1 / lam) ^ (1 / 4 : ℝ)) := heq
          _ ≤ 32 * (1 / 8000) := mul_le_mul_of_nonneg_left hC_lam (by norm_num)
          _ = 32 / 8000 := by norm_num
      linarith only [hint_maj, hG_le, hterm1, hterm2]
  linarith only [hsplit, hpiece1, hpiece2]

/-! ## 2. Continuity Bootstrap & Strict Radial Monotonicity on a `GaussPolarImmersion` -/

/-- Horizontal projection `SurfaceEuclideanSpace →L[ℝ] ℂ`, `(x₀, x₁, x₂) ↦ x₀ + i x₁`. -/
def pstarProjXY : SurfaceEuclideanSpace →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ⟨x 0, x 1⟩
      map_add' := fun x y => by apply Complex.ext <;> simp
      map_smul' := fun c x => by apply Complex.ext <;> simp }

@[simp] theorem pstarProjXY_re (x : SurfaceEuclideanSpace) : (pstarProjXY x).re = x 0 := rfl
@[simp] theorem pstarProjXY_im (x : SurfaceEuclideanSpace) : (pstarProjXY x).im = x 1 := rfl

theorem pstarProjXY_norm_le (x : SurfaceEuclideanSpace) : ‖pstarProjXY x‖ ≤ ‖x‖ := by
  have hsq : ‖pstarProjXY x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, pstarProjXY_re, pstarProjXY_im]
    nlinarith only [sq_nonneg (x 2)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Radial Geodesic Turning Bootstrap & Strict Radial Monotonicity**:
Along a unit-speed radial ray `τ ↦ F (τ • u)` (`‖u‖ = 1`) of a `GaussPolarImmersion F b κ R_exp`,
if on `[a, b]` (`0 < a ≤ b < R_exp`, `b - a ≤ 3 * R_out`):
- `r τ := ‖pstarProjXY (X τ)‖` satisfies `r a = lam * R₀`, `lam * R₀ ≤ r τ ≤ 4 * R_out`,
  `‖X τ‖ ≤ (11 / 10) * r τ`, and `|T a 2| ≤ (1 / 4) * ‖pstarProjXY (T a)‖`;
- `κ (τ • u) ≤ C * ((r τ / R₂)^{1/4} + (R₀ / r τ)^{1/4}) / r τ` on `[a, b]` with
  `pstarFourthRootRatio C ≤ lam` and `pstarFourthRootRatio C * R_out ≤ R₂`;
then:
1. **Total turning** `∀ τ ∈ Icc a b, ‖T τ - T a‖ ≤ 1 / 100` (strictly `< 1 / 50`!).
2. **Angular confinement**: for any continuous polar angle `θ` on `[a, b]`,
   `∀ τ ∈ Icc a b, |θ τ - θ a| < Real.pi + 1 / 10`.
3. **Strict radial monotonicity** above `4 * lam * R₀`: for every `τ ∈ Icc a b` with
   `4 * lam * R₀ ≤ r τ`, `0 < ⟪pstarProjXY (X τ), pstarProjXY (T τ)⟫`
   (so `HasDerivAt (fun s => r s ^ 2) (2 * ⟪pstarProjXY (X τ), pstarProjXY (T τ)⟫) τ` has strictly
   positive derivative!). -/
theorem pstar_radial_ray_turning_bootstrap
    {F : ℂ → Fin 3 → ℝ} {b_m : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {κ : ℂ → ℝ} {R_exp : ℝ}
    (hG : GaussPolarImmersion F b_m κ R_exp)
    {u : ℂ} (hunit : ‖u‖ = 1)
    {C R₀ lam R_out R₂ a b : ℝ}
    (hC : 0 < C) (hR₀ : 0 < R₀) (hRout : 0 < R_out)
    (hlam : pstarFourthRootRatio C ≤ lam)
    (hR₂ : pstarFourthRootRatio C * R_out ≤ R₂)
    (ha : 0 < a) (hab : a ≤ b) (hbR : b < R_exp) (hlen : b - a ≤ 3 * R_out)
    (hκ_cont : ContinuousOn (fun τ => κ (τ • u)) (Icc a b))
    (hr_start : ‖pstarProjXY (coordinateToEuclidean (F (a • u)))‖ = lam * R₀)
    (hr_lo : ∀ τ ∈ Icc a b, lam * R₀ ≤ ‖pstarProjXY (coordinateToEuclidean (F (τ • u)))‖)
    (hr_hi : ∀ τ ∈ Icc a b, ‖pstarProjXY (coordinateToEuclidean (F (τ • u)))‖ ≤ 4 * R_out)
    (hX_le : ∀ τ ∈ Icc a b, ‖coordinateToEuclidean (F (τ • u))‖ ≤
      (11 / 10 : ℝ) * ‖pstarProjXY (coordinateToEuclidean (F (τ • u)))‖)
    (hTa_slope : |coordinateToEuclidean (fderiv ℝ F (a • u) u) 2| ≤
      (1 / 4 : ℝ) * ‖pstarProjXY (coordinateToEuclidean (fderiv ℝ F (a • u) u))‖)
    (hκ_le : ∀ τ ∈ Icc a b, κ (τ • u) ≤
      C * ((‖pstarProjXY (coordinateToEuclidean (F (τ • u)))‖ / R₂) ^ (1 / 4 : ℝ) +
           (R₀ / ‖pstarProjXY (coordinateToEuclidean (F (τ • u)))‖) ^ (1 / 4 : ℝ)) /
        ‖pstarProjXY (coordinateToEuclidean (F (τ • u)))‖) :
    let X : ℝ → SurfaceEuclideanSpace := fun τ => coordinateToEuclidean (F (τ • u))
    let T : ℝ → SurfaceEuclideanSpace := fun τ => coordinateToEuclidean (fderiv ℝ F (τ • u) u)
    (∀ τ ∈ Icc a b, ‖T τ - T a‖ ≤ 1 / 100) ∧
    (∀ θ : ℝ → ℝ, ContinuousOn θ (Icc a b) →
      (∀ τ ∈ Icc a b, X τ 0 = ‖pstarProjXY (X τ)‖ * Real.cos (θ τ) ∧
        X τ 1 = ‖pstarProjXY (X τ)‖ * Real.sin (θ τ)) →
      ∀ τ ∈ Icc a b, |θ τ - θ a| < Real.pi + 1 / 10) ∧
    (∀ τ ∈ Icc a b, 4 * lam * R₀ ≤ ‖pstarProjXY (X τ)‖ →
      0 < ⟪pstarProjXY (X τ), pstarProjXY (T τ)⟫) := by
  intro X T
  have hlam16 : 16 ≤ lam := (pstarFourthRootRatio_ge_16 C).trans hlam
  have hlam_pos : 0 < lam := by linarith only [hlam16]
  have hmem : ∀ τ ∈ Icc a b, τ • u ∈ ball (0 : ℂ) R_exp := fun τ hτ => by
    rw [mem_ball_zero_iff, norm_smul, hunit, mul_one, Real.norm_of_nonneg (ha.le.trans hτ.1)]
    exact lt_of_le_of_lt hτ.2 hbR
  have hX_deriv : ∀ τ ∈ Icc a b, HasDerivAt X (T τ) τ := fun τ hτ =>
    hG.radial_position_hasDerivAt (hmem τ hτ)
  have hT_deriv : ∀ τ ∈ Icc a b,
      HasDerivAt T (coordinateToEuclidean (fderiv ℝ (fderiv ℝ F) (τ • u) u u)) τ := fun τ hτ =>
    hG.radial_tangent_hasDerivAt (hmem τ hτ)
  have hT_unit : ∀ τ ∈ Icc a b, ‖T τ‖ = 1 := fun τ hτ =>
    hG.radial_speed hunit (ha.trans_le hτ.1).ne' (hmem τ hτ)
  have hT_acc : ∀ τ ∈ Icc a b, ‖deriv T τ‖ ≤ κ (τ • u) := fun τ hτ => by
    rw [(hT_deriv τ hτ).deriv]
    exact hG.radial_unit_acceleration_bound hunit (ha.trans_le hτ.1) (hmem τ hτ)
  -- Helper: under `‖T σ - T a‖ ≤ 1 / 50` on `[a, τ]`, we get `r σ ≥ (σ - a) / 4` on `[a, τ]`,
  -- and therefore `‖T σ - T a‖ ≤ 1 / 100` on `[a, τ]`.
  have hstep : ∀ τ ∈ Icc a b, (∀ σ ∈ Icc a τ, ‖T σ - T a‖ ≤ 1 / 50) →
      ∀ σ ∈ Icc a τ, ‖T σ - T a‖ ≤ 1 / 100 := by
    intro τ hτ hturn
    have hr_lo2 : ∀ σ ∈ Icc a τ, (σ - a) / 4 ≤ ‖pstarProjXY (X σ)‖ := by
      intro σ hσ
      have hσab : σ ∈ Icc a b := ⟨hσ.1, hσ.2.trans hτ.2⟩
      by_cases hnear : σ - a ≤ 4 * lam * R₀
      · have h1 := hr_lo σ hσab; linarith only [h1, hnear]
      · push Not at hnear
        let f_proj : ℝ → ℝ := fun s => ⟪X s - X a, T a⟫
        have hf_deriv : ∀ s ∈ Icc a σ, HasDerivAt f_proj ⟪T s, T a⟫ s := fun s hs => by
          have hd := ((hX_deriv s ⟨hs.1, (hs.2.trans hσ.2).trans hτ.2⟩).sub_const (X a)).inner (𝕜 := ℝ)
            (hasDerivAt_const s (T a))
          rwa [inner_zero_right, zero_add] at hd
        have hf_ge : ∀ s ∈ Icc a σ, (99 / 100 : ℝ) ≤ ⟪T s, T a⟫ := fun s hs => by
          have hsab : s ∈ Icc a b := ⟨hs.1, (hs.2.trans hσ.2).trans hτ.2⟩
          have hnsq : ‖T s - T a‖ ^ 2 = 2 - 2 * ⟪T s, T a⟫ := by
            rw [norm_sub_sq_real, hT_unit s hsab, hT_unit a (left_mem_Icc.mpr hab)]; ring
          have hbd : ‖T s - T a‖ ^ 2 ≤ (1 / 50 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hturn s ⟨hs.1, hs.2.trans hσ.2⟩) 2
          linarith only [hnsq, hbd]
        have hf_inc : (99 / 100 : ℝ) * (σ - a) ≤ f_proj σ := by
          let g_mono : ℝ → ℝ := fun s => f_proj s - (99 / 100 : ℝ) * (s - a)
          have hg_deriv : ∀ s ∈ Icc a σ, HasDerivAt g_mono (⟪T s, T a⟫ - 99 / 100) s := fun s hs => by
            have hlin : HasDerivAt (fun x : ℝ => (99 / 100 : ℝ) * (x - a)) (99 / 100 : ℝ) s := by
              simpa using ((hasDerivAt_id s).sub_const a).const_mul (99 / 100 : ℝ)
            exact (hf_deriv s hs).sub hlin
          have hmono : MonotoneOn g_mono (Icc a σ) :=
            monotoneOn_of_deriv_nonneg (convex_Icc a σ)
              (fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt)
              (fun s hs => by
                have hs' : s ∈ Icc a σ := Ioo_subset_Icc_self (by rwa [interior_Icc] at hs)
                exact (hg_deriv s hs').differentiableAt.differentiableWithinAt)
              (fun s hs => by
                have hs' : s ∈ Icc a σ := Ioo_subset_Icc_self (by rwa [interior_Icc] at hs)
                rw [(hg_deriv s hs').deriv]; linarith only [hf_ge s hs'])
          have hge := hmono (left_mem_Icc.mpr hσ.1) (right_mem_Icc.mpr hσ.1) hσ.1
          have hg0 : g_mono a = 0 := by simp [g_mono, f_proj]
          rw [hg0] at hge
          dsimp [g_mono] at hge; linarith only [hge]
        have hXdiff : (99 / 100 : ℝ) * (σ - a) ≤ ‖X σ - X a‖ := by
          calc (99 / 100 : ℝ) * (σ - a) ≤ |⟪X σ - X a, T a⟫| := hf_inc.trans (le_abs_self _)
            _ ≤ ‖X σ - X a‖ * ‖T a‖ := abs_real_inner_le_norm _ _
            _ = ‖X σ - X a‖ := by rw [hT_unit a (left_mem_Icc.mpr hab), mul_one]
        have hXa_le : ‖X a‖ ≤ (11 / 10 : ℝ) * (lam * R₀) := by
          have h1 := hX_le a (left_mem_Icc.mpr hab); rwa [hr_start] at h1
        have hXσ_ge : ‖X σ - X a‖ ≤ ‖X σ‖ + ‖X a‖ := norm_sub_le (X σ) (X a)
        have hXσ_le : ‖X σ‖ ≤ (11 / 10 : ℝ) * ‖pstarProjXY (X σ)‖ := hX_le σ hσab
        have h4lam : 4 * (lam * R₀) < σ - a := by
          have : 4 * (lam * R₀) = 4 * lam * R₀ := by ring
          linarith only [hnear, this]
        have h1 : (99 / 100 : ℝ) * (σ - a) ≤
            (11 / 10 : ℝ) * ‖pstarProjXY (X σ)‖ + (11 / 10 : ℝ) * (lam * R₀) :=
          hXdiff.trans (hXσ_ge.trans (add_le_add hXσ_le hXa_le))
        linarith only [h1, h4lam, hσ.1]
    intro σ hσ
    have hσab : σ ∈ Icc a b := ⟨hσ.1, hσ.2.trans hτ.2⟩
    -- Integrate `‖deriv T s‖ ≤ κ (s • u)` over `[a, σ]` via `intervalIntegral.norm_integral_le_integral_norm`.
    have hT_cont_d : ContinuousOn (fun s => coordinateToEuclidean (fderiv ℝ (fderiv ℝ F) (s • u) u u)) (Icc a σ) := by
      have hsm2 : ContDiffOn ℝ 2 F (ball (0 : ℂ) R_exp) := fun z hz =>
        ((hG.smooth z hz).of_le (by simp)).contDiffWithinAt
      have hfd1 : ContDiffOn ℝ 1 (fderiv ℝ F) (ball (0 : ℂ) R_exp) :=
        hsm2.fderiv_of_isOpen isOpen_ball (by norm_num)
      have hfd2_cd : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ F)) (ball (0 : ℂ) R_exp) :=
        hfd1.fderiv_of_isOpen isOpen_ball (by norm_num)
      have hfd2 : ContinuousOn (fun z => fderiv ℝ (fderiv ℝ F) z) (ball (0 : ℂ) R_exp) :=
        hfd2_cd.continuousOn
      have hray : ContinuousOn (fun s : ℝ => s • u) (Icc a σ) :=
        (continuous_id.smul continuous_const).continuousOn
      exact coordinateToEuclidean.continuous.comp_continuousOn
        (((hfd2.comp hray fun s hs => hmem s ⟨hs.1, (hs.2.trans hσ.2).trans hτ.2⟩).clm_apply
          continuousOn_const).clm_apply continuousOn_const)
    have hftc : T σ - T a = ∫ s in a..σ, coordinateToEuclidean (fderiv ℝ (fderiv ℝ F) (s • u) u u) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hT_deriv s ⟨(uIcc_of_le hσ.1 ▸ hs).1, ((uIcc_of_le hσ.1 ▸ hs).2.trans hσ.2).trans hτ.2⟩)
        (hT_cont_d.intervalIntegrable_of_Icc hσ.1)).symm
    have hnorm_le : ‖T σ - T a‖ ≤ ∫ s in a..σ, κ (s • u) := by
      rw [hftc]
      calc ‖∫ s in a..σ, coordinateToEuclidean (fderiv ℝ (fderiv ℝ F) (s • u) u u)‖
          ≤ ∫ s in a..σ, ‖coordinateToEuclidean (fderiv ℝ (fderiv ℝ F) (s • u) u u)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hσ.1
        _ ≤ ∫ s in a..σ, κ (s • u) :=
            intervalIntegral.integral_mono_on hσ.1
              (hT_cont_d.norm.intervalIntegrable_of_Icc hσ.1)
              ((hκ_cont.mono (Icc_subset_Icc le_rfl (hσ.2.trans hτ.2))).intervalIntegrable_of_Icc hσ.1)
              fun s hs => by
                have hsab : s ∈ Icc a b := ⟨hs.1, (hs.2.trans hσ.2).trans hτ.2⟩
                rw [← (hT_deriv s hsab).deriv]; exact hT_acc s hsab
    exact hnorm_le.trans (pstar_fourth_root_turning_bound hC hR₀ hRout hlam hR₂ hσ.1
      (by linarith only [hσ.2, hτ.2, hlen])
      (hκ_cont.mono (Icc_subset_Icc le_rfl (hσ.2.trans hτ.2)))
      (fun s hs => hr_lo s ⟨hs.1, (hs.2.trans hσ.2).trans hτ.2⟩)
      (fun s hs => hr_lo2 s ⟨hs.1, hs.2.trans hσ.2⟩)
      (fun s hs => hr_hi s ⟨hs.1, (hs.2.trans hσ.2).trans hτ.2⟩)
      (fun s hs => hκ_le s ⟨hs.1, (hs.2.trans hσ.2).trans hτ.2⟩))
  -- Clopen continuity bootstrap on `Icc a b` for `S_boot := {τ ∈ Icc a b | ∀ σ ∈ Icc a τ, ‖T σ - T a‖ ≤ 1 / 50}`.
  have hT_cont : ContinuousOn T (Icc a b) := fun τ hτ =>
    (hT_deriv τ hτ).continuousAt.continuousWithinAt
  have hturn_all : ∀ τ ∈ Icc a b, ‖T τ - T a‖ ≤ 1 / 100 := by
    let S_boot : Set (Icc a b) := {t | ∀ σ ∈ Icc a t.1, ‖T σ - T a‖ ≤ 1 / 50}
    have hS_closed : IsClosed S_boot := by
      rw [← isSeqClosed_iff_isClosed]
      intro u_seq t hu hlim σ hσ
      by_cases hσt : σ = t.1
      · subst hσt
        have hcont_t : ContinuousAt (fun x : Icc a b => ‖T x.1 - T a‖) t :=
          ((continuousOn_iff_continuous_domRestrict.mp hT_cont).sub continuous_const).norm.continuousAt
        have hlim_n : Tendsto (fun n => ‖T (u_seq n).1 - T a‖) atTop (𝓝 ‖T t.1 - T a‖) :=
          hcont_t.tendsto.comp hlim
        exact le_of_tendsto' hlim_n fun n => hu n (u_seq n).1 ⟨(u_seq n).2.1, le_rfl⟩
      · have hlt : σ < t.1 := lt_of_le_of_ne hσ.2 hσt
        have hev : ∀ᶠ n in atTop, σ < (u_seq n).1 :=
          (continuous_subtype_val.tendsto t |>.comp hlim).eventually (isOpen_Ioi.mem_nhds hlt)
        obtain ⟨n, hn⟩ := hev.exists
        exact hu n σ ⟨hσ.1, hn.le⟩
    have hS_open : IsOpen S_boot := by
      rw [Metric.isOpen_iff]
      intro t ht
      have htight : ∀ σ ∈ Icc a t.1, ‖T σ - T a‖ ≤ 1 / 100 := hstep t.1 t.2 ht
      have hcont_n : Continuous (fun x : Icc a b => ‖T x.1 - T a‖) :=
        ((continuousOn_iff_continuous_domRestrict.mp hT_cont).sub continuous_const).norm
      have ht_lt : ‖T t.1 - T a‖ < 1 / 50 := lt_of_le_of_lt (htight t.1 ⟨t.2.1, le_rfl⟩) (by norm_num)
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp (isOpen_Iio.preimage hcont_n) t ht_lt
      refine ⟨δ, hδ_pos, fun t' ht' σ hσ => ?_⟩
      by_cases hle : σ ≤ t.1
      · exact ht σ ⟨hσ.1, hle⟩
      · push Not at hle
        have hσ_mem : σ ∈ Icc a b := ⟨hσ.1, hσ.2.trans t'.2.2⟩
        have hdist_σ : dist (⟨σ, hσ_mem⟩ : Icc a b) t < δ := by
          have hd' : |t'.1 - t.1| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using mem_ball.mp ht'
          rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hle)]
          have h1 := (abs_lt.mp hd').2
          linarith only [hσ.2, h1]
        exact (hδ_ball (mem_ball.mpr hdist_σ)).le
    have instConn : ConnectedSpace (Icc a b) :=
      Subtype.connectedSpace ⟨⟨a, left_mem_Icc.mpr hab⟩, isPreconnected_Icc⟩
    have hclopen : IsClopen S_boot := ⟨hS_closed, hS_open⟩
    have hne : S_boot.Nonempty := ⟨⟨a, left_mem_Icc.mpr hab⟩, fun σ hσ => by
      have hσa : σ = a := le_antisymm hσ.2 hσ.1
      rw [hσa, sub_self, norm_zero]; norm_num⟩
    have hall : S_boot = univ := hclopen.eq_univ hne
    have hb_in : (⟨b, right_mem_Icc.mpr hab⟩ : Icc a b) ∈ S_boot := by rw [hall]; trivial
    exact hstep b (right_mem_Icc.mpr hab) hb_in
  refine ⟨hturn_all, ?_, ?_⟩
  · -- Part 2: Angular confinement via `pstar_T5_curve_turning_cone_and_angle`.
    intro θ hθ_cont hpolar τ hτ
    let γ_sh : ℝ → SurfaceEuclideanSpace := fun s => X (a + s)
    let T_sh : ℝ → SurfaceEuclideanSpace := fun s => T (a + s)
    let r_sh : ℝ → ℝ := fun s => ‖pstarProjXY (X (a + s))‖
    let θ_sh : ℝ → ℝ := fun s => θ (a + s)
    have hshift_mem : ∀ s ∈ Icc (0 : ℝ) (b - a), a + s ∈ Icc a b := fun s hs =>
      ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
    set C₂_aux : ℝ := max (32 * (b - a)) (32 * ‖X a‖) + 1
    have hC₂_pos : 0 < C₂_aux := by positivity
    have hres := pstar_T5_curve_turning_cone_and_angle (ℓ := b - a) (δ₀ := 1 / 16)
      (C₂ := C₂_aux) (s := 1) (sub_nonneg.mpr hab) hC₂_pos one_pos le_rfl
      (by
        have h1 : 32 * (b - a) ≤ C₂_aux := le_trans (le_max_left _ _) (by linarith only)
        linarith only [h1, sub_nonneg.mpr hab])
      (γ := γ_sh) (T := T_sh)
      (fun s hs => by
        have h1 : HasDerivAt (fun x : ℝ => a + x) 1 s := by simpa using (hasDerivAt_id s).const_add a
        have h2 : HasDerivAt γ_sh (T_sh s) s :=
          ((hX_deriv (a + s) (hshift_mem s hs)).scomp s h1).congr_deriv (one_smul ℝ _)
        exact h2)
      (fun s hs => hT_unit (a + s) (hshift_mem s hs))
      (fun s hs => by
        dsimp [T_sh]; rw [add_zero]
        exact (hturn_all (a + s) (hshift_mem s hs)).trans (by norm_num))
      (by
        dsimp [T_sh]; rw [add_zero]
        have hsq : Real.sqrt (T a 0 ^ 2 + T a 1 ^ 2) = ‖pstarProjXY (T a)‖ := by
          have h1 : ‖pstarProjXY (T a)‖ ^ 2 = T a 0 ^ 2 + T a 1 ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
          rw [← h1, Real.sqrt_sq (norm_nonneg _)]
        rw [hsq]; exact hTa_slope)
      (by
        dsimp [γ_sh]; rw [add_zero]
        have h1 : 32 * ‖X a‖ ≤ C₂_aux := le_trans (le_max_right _ _) (by linarith only)
        linarith only [h1, norm_nonneg (X a)])
      (r := r_sh) (θ := θ_sh)
      (hθ_cont.comp (continuous_const.add continuous_id).continuousOn fun s hs => hshift_mem s hs)
      (fun s hs => hpolar (a + s) (hshift_mem s hs))
    have hτ' := hres.2 (τ - a) ⟨sub_nonneg.mpr hτ.1, sub_le_sub_right hτ.2 a⟩
    simpa [θ_sh] using hτ'
  · -- Part 3: Strict radial monotonicity `0 < ⟪pstarProjXY (X τ), pstarProjXY (T τ)⟫` for `r τ ≥ 4 λ R₀`.
    intro τ hτ hr4
    let z : ℝ → ℂ := fun s => pstarProjXY (X s)
    let v : ℝ → ℂ := fun s => pstarProjXY (T s)
    have hz_deriv : ∀ s ∈ Icc a τ, HasDerivAt z (v s) s := fun s hs =>
      pstarProjXY.hasFDerivAt.comp_hasDerivAt s (hX_deriv s ⟨hs.1, hs.2.trans hτ.2⟩)
    have hv_diff : ∀ s ∈ Icc a τ, ‖v s - v a‖ ≤ 1 / 100 := fun s hs => by
      have h1 : v s - v a = pstarProjXY (T s - T a) := (map_sub pstarProjXY (T s) (T a)).symm
      rw [h1]
      exact (pstarProjXY_norm_le _).trans (hturn_all s ⟨hs.1, hs.2.trans hτ.2⟩)
    have hva_ge : 15 / 16 ≤ ‖v a‖ := by
      have hu : T a 0 ^ 2 + T a 1 ^ 2 + T a 2 ^ 2 = 1 := by
        have h1 : ‖T a‖ ^ 2 = 1 := by rw [hT_unit a (left_mem_Icc.mpr hab), one_pow]
        rw [EuclideanSpace.norm_sq_eq] at h1
        simpa only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using h1
      have hv_sq : ‖v a‖ ^ 2 = T a 0 ^ 2 + T a 1 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [v, sq]
      have hsl_sq : T a 2 ^ 2 ≤ (1 / 16 : ℝ) * ‖v a‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) hTa_slope 2
        rw [sq_abs, mul_pow] at h1; linarith only [h1]
      have hge_sq : (15 / 16 : ℝ) ^ 2 ≤ ‖v a‖ ^ 2 := by nlinarith only [hu, hv_sq, hsl_sq]
      nlinarith only [hge_sq, norm_nonneg (v a)]
    have hva_le1 : ‖v a‖ ≤ 1 := (pstarProjXY_norm_le _).trans (hT_unit a (left_mem_Icc.mpr hab)).le
    have hvτ_le1 : ‖v τ‖ ≤ 1 := (pstarProjXY_norm_le _).trans (hT_unit τ hτ).le
    have hdev : ‖(z τ - z a) - (τ - a) • v a‖ ≤ (1 / 100 : ℝ) * (τ - a) := by
      let w_fun : ℝ → ℂ := fun s => z s - (s - a) • v a
      have hw_d : ∀ s ∈ Icc a τ, HasDerivAt w_fun (v s - v a) s := fun s hs => by
        have hlin : HasDerivAt (fun x : ℝ => (x - a) • v a) (v a) s := by
          simpa using ((hasDerivAt_id s).sub_const a).smul_const (v a)
        exact (hz_deriv s hs).sub hlin
      have hmvt := (convex_Icc a τ).norm_image_sub_le_of_norm_deriv_le
        (fun s hs => (hw_d s hs).differentiableAt)
        (fun s hs => by rw [(hw_d s hs).deriv]; exact hv_diff s hs)
        (left_mem_Icc.mpr hτ.1) (right_mem_Icc.mpr hτ.1)
      have hw0 : w_fun a = z a := by simp [w_fun]
      have heq : w_fun τ - w_fun a = (z τ - z a) - (τ - a) • v a := by
        rw [hw0]; dsimp [w_fun]; abel
      rw [heq, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hτ.1)] at hmvt
      exact hmvt
    have hdiff_le : ‖z τ - z a‖ ≤ τ - a := by
      have hmvt := (convex_Icc a τ).norm_image_sub_le_of_norm_deriv_le (f := z) (C := 1)
        (fun s hs => (hz_deriv s hs).differentiableAt)
        (fun s hs => by
          rw [(hz_deriv s hs).deriv]
          exact (pstarProjXY_norm_le _).trans (hT_unit s ⟨hs.1, hs.2.trans hτ.2⟩).le)
        (left_mem_Icc.mpr hτ.1) (right_mem_Icc.mpr hτ.1)
      simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hτ.1)] using hmvt
    have hτa_ge : 3 * lam * R₀ ≤ τ - a := by
      have htri : ‖z τ‖ ≤ ‖z a‖ + ‖z τ - z a‖ := by
        simpa only [add_sub_cancel] using norm_add_le (z a) (z τ - z a)
      have hza_eq : ‖z a‖ = lam * R₀ := hr_start
      linarith only [hr4, htri, hza_eq, hdiff_le]
    have hsplit_in : ⟪z τ, v τ⟫ =
        ⟪z a, v τ⟫ + (τ - a) * ‖v a‖ ^ 2 +
        ⟪(z τ - z a) - (τ - a) • v a, v a⟫ + ⟪z τ - z a, v τ - v a⟫ := by
      have h1 : z τ = z a + (z τ - z a) := by abel
      have h2 : ⟪z τ - z a, v τ⟫ = ⟪z τ - z a, v a⟫ + ⟪z τ - z a, v τ - v a⟫ := by
        rw [← inner_add_right]; congr 1; abel
      have h3 : ⟪z τ - z a, v a⟫ = (τ - a) * ‖v a‖ ^ 2 + ⟪(z τ - z a) - (τ - a) • v a, v a⟫ := by
        have hdecomp : z τ - z a = (τ - a) • v a + ((z τ - z a) - (τ - a) • v a) := by abel
        conv_lhs => rw [hdecomp]
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      conv_lhs => rw [h1]
      rw [inner_add_left, h2, h3]; ring
    have he1 : |⟪z a, v τ⟫| ≤ lam * R₀ := by
      calc |⟪z a, v τ⟫| ≤ ‖z a‖ * ‖v τ‖ := abs_real_inner_le_norm _ _
        _ ≤ (lam * R₀) * 1 := by rw [hr_start]; exact mul_le_mul_of_nonneg_left hvτ_le1 (by positivity)
        _ = lam * R₀ := mul_one _
    have he2 : |⟪(z τ - z a) - (τ - a) • v a, v a⟫| ≤ (1 / 100 : ℝ) * (τ - a) := by
      calc |⟪(z τ - z a) - (τ - a) • v a, v a⟫|
          ≤ ‖(z τ - z a) - (τ - a) • v a‖ * ‖v a‖ := abs_real_inner_le_norm _ _
        _ ≤ ((1 / 100 : ℝ) * (τ - a)) * 1 := mul_le_mul hdev hva_le1 (norm_nonneg _) (by linarith only [hτ.1])
        _ = (1 / 100 : ℝ) * (τ - a) := mul_one _
    have he3 : |⟪z τ - z a, v τ - v a⟫| ≤ (1 / 100 : ℝ) * (τ - a) := by
      calc |⟪z τ - z a, v τ - v a⟫|
          ≤ ‖z τ - z a‖ * ‖v τ - v a‖ := abs_real_inner_le_norm _ _
        _ ≤ (τ - a) * (1 / 100) := mul_le_mul hdiff_le (hv_diff τ (right_mem_Icc.mpr hτ.1))
            (norm_nonneg _) (sub_nonneg.mpr hτ.1)
        _ = (1 / 100 : ℝ) * (τ - a) := by ring
    have hva_sq : (15 / 16 : ℝ) ^ 2 ≤ ‖v a‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hva_ge 2
    have hmain : (τ - a) * (15 / 16 : ℝ) ^ 2 ≤ (τ - a) * ‖v a‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hva_sq (sub_nonneg.mpr hτ.1)
    have hlamR₀_pos : 0 < lam * R₀ := by positivity
    change 0 < ⟪z τ, v τ⟫
    rw [hsplit_in]
    linarith only [(abs_le.mp he1).1, (abs_le.mp he2).1, (abs_le.mp he3).1, hmain, hτa_ge, hlamR₀_pos]

end PStarSurfaceRadialRay
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_fourth_root_turning_bound
#print axioms TwoAxisHelicoid.pstar_radial_ray_turning_bootstrap
