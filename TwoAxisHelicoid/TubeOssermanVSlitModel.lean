import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.IntermediateValue

/-!
# Osserman's V-slit: the explicit planar model (vslit2)

The symmetric slit model is the disk with the real segment `[-1, 1]` slit and reglued
crosswise: the upper side of `x` is glued to the upper side of `-x`, the lower side of `x` to the
lower side of `-x` (`0 ≤ x ≤ 1`). The result is a flat disk with two cone points of angle `π`
(the two copies of `0`) and one of angle `4π` (the merged endpoints `±1`). Conformally it is
parametrized by `s ↦ √(s² + 1)`. This file builds the *metric* (bi-Lipschitz) analogue:

* `tubeVSlitDouble s = s² / ‖s‖`, the angle doubling, `2`-Lipschitz;
* `tubeVSlitHalf w = ‖w‖ e^{i arg w / 2}`, the angle halving, `1`-Lipschitz on the closed upper
  half-plane, where it inverts `tubeVSlitDouble` on the closed first quadrant;
* `tubeVSlitShift V = V + χ(‖V‖)` with `χ = 1` on `[0, 1]`, `(3 - ρ)/2` on `[1, 3]`, `0` beyond:
  a real shift, so it preserves imaginary parts; `3/2`-Lipschitz with reverse constant `2`;
* `tubeVSlitQuarter = tubeVSlitHalf ∘ tubeVSlitShift ∘ tubeVSlitDouble` on the closed first
  quadrant; it maps the open first quadrant onto itself, is `3`-Lipschitz with reverse constant
  `4`, and is the identity where `‖s‖ ≥ 3`;
* `tubeVSlitModel`: the quarter map transported to the other quadrants by the reflections
  `conj`, `-conj`, `-·`.

On the real axis the four branches agree. On the imaginary axis they agree, except on the fold:
there one side gives a real `x ∈ [0, 1]` and the other side `-x`. So for a map `U` with
`U x = U (-x)` (`0 ≤ x ≤ 1`), `U ∘ tubeVSlitModel` is continuous: it is Osserman's reglued
competitor in the symmetric model. The cone points are `s = ± i`, the `4π` point is `s = 0`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric
open scoped ComplexConjugate

/-! ### Angle doubling -/

/-- Angle doubling `s ↦ s² / ‖s‖` (radius preserved, argument doubled). -/
def tubeVSlitDouble (s : ℂ) : ℂ := s ^ 2 / (‖s‖ : ℂ)

theorem tube_vslit_double_zero : tubeVSlitDouble 0 = 0 := by simp [tubeVSlitDouble]

theorem tube_vslit_double_norm (s : ℂ) : ‖tubeVSlitDouble s‖ = ‖s‖ := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [tubeVSlitDouble]
  · have hn : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs
    rw [tubeVSlitDouble, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      sq, mul_div_assoc, div_self hn, mul_one]

theorem tube_vslit_sq_norm_sub (z z' : ℂ) :
    ‖z - z'‖ ^ 2 = ‖z‖ ^ 2 + ‖z'‖ ^ 2 - 2 * (z * conj z').re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]

theorem tube_vslit_double_mul_conj (s s' : ℂ) :
    tubeVSlitDouble s * conj (tubeVSlitDouble s') =
      (s * conj s') ^ 2 / ((‖s‖ * ‖s'‖ : ℝ) : ℂ) := by
  simp only [tubeVSlitDouble, map_div₀, map_pow, Complex.conj_ofReal]
  push_cast
  ring

/-- The two squared distances in terms of `p = s conj s'`. -/
theorem tube_vslit_double_sq_dist (s s' : ℂ) :
    ‖tubeVSlitDouble s - tubeVSlitDouble s'‖ ^ 2 = ‖s‖ ^ 2 + ‖s'‖ ^ 2 -
      2 * (((s * conj s').re ^ 2 - (s * conj s').im ^ 2) / (‖s‖ * ‖s'‖)) := by
  rw [tube_vslit_sq_norm_sub, tube_vslit_double_norm, tube_vslit_double_norm,
    tube_vslit_double_mul_conj, Complex.div_ofReal_re]
  congr 3
  rw [sq, Complex.mul_re]
  ring

theorem tube_vslit_pair_normSq (s s' : ℂ) :
    (s * conj s').re ^ 2 + (s * conj s').im ^ 2 = (‖s‖ * ‖s'‖) ^ 2 := by
  have h := Complex.normSq_apply (s * conj s')
  have h' : Complex.normSq (s * conj s') = ‖s * conj s'‖ ^ 2 := (Complex.sq_norm _).symm
  rw [norm_mul, Complex.norm_conj] at h'
  nlinarith [h, h']

/-- **Angle doubling is `2`-Lipschitz.** -/
theorem tube_vslit_double_lipschitz (s s' : ℂ) :
    ‖tubeVSlitDouble s - tubeVSlitDouble s'‖ ≤ 2 * ‖s - s'‖ := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [tube_vslit_double_zero, zero_sub, norm_neg, tube_vslit_double_norm, zero_sub, norm_neg]
    linarith [norm_nonneg s']
  rcases eq_or_ne s' 0 with rfl | hs'
  · rw [tube_vslit_double_zero, sub_zero, tube_vslit_double_norm, sub_zero]
    linarith [norm_nonneg s]
  have ha : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hb : 0 < ‖s'‖ := norm_pos_iff.mpr hs'
  have hm : 0 < ‖s‖ * ‖s'‖ := mul_pos ha hb
  set x := (s * conj s').re
  set y := (s * conj s').im
  have hxy : x ^ 2 + y ^ 2 = (‖s‖ * ‖s'‖) ^ 2 := tube_vslit_pair_normSq s s'
  have key : ‖tubeVSlitDouble s - tubeVSlitDouble s'‖ ^ 2 ≤ (2 * ‖s - s'‖) ^ 2 := by
    rw [mul_pow, tube_vslit_sq_norm_sub s s', tube_vslit_double_sq_dist s s']
    have hfrac : (x ^ 2 - y ^ 2) / (‖s‖ * ‖s'‖) =
        (2 * x ^ 2 - (‖s‖ * ‖s'‖) ^ 2) / (‖s‖ * ‖s'‖) := by
      congr 1
      linarith
    rw [hfrac]
    have hmain : 0 ≤ 3 * (‖s‖ * ‖s'‖) * (‖s‖ ^ 2 + ‖s'‖ ^ 2) - 8 * (‖s‖ * ‖s'‖) * x +
        (4 * x ^ 2 - 2 * (‖s‖ * ‖s'‖) ^ 2) := by
      nlinarith [sq_nonneg (‖s‖ - ‖s'‖), sq_nonneg (‖s‖ * ‖s'‖ - x), hm.le]
    have hdiv : (2 * x ^ 2 - (‖s‖ * ‖s'‖) ^ 2) / (‖s‖ * ‖s'‖) =
        2 * x ^ 2 / (‖s‖ * ‖s'‖) - ‖s‖ * ‖s'‖ := by
      field_simp
    rw [hdiv]
    have hge : 4 * x ^ 2 / (‖s‖ * ‖s'‖) ≥ 8 * x - 3 * (‖s‖ ^ 2 + ‖s'‖ ^ 2) + 2 * (‖s‖ * ‖s'‖) := by
      rw [ge_iff_le, le_div_iff₀ hm]
      nlinarith [hmain]
    have h2 : 2 * (2 * x ^ 2 / (‖s‖ * ‖s'‖)) = 4 * x ^ 2 / (‖s‖ * ‖s'‖) := by ring
    nlinarith [hge, h2]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp key

/-- **Reverse bound for angle doubling** when the angle between `s` and `s'` is at most `π/2`. -/
theorem tube_vslit_double_reverse {s s' : ℂ} (acute : 0 ≤ (s * conj s').re) :
    ‖s - s'‖ ≤ ‖tubeVSlitDouble s - tubeVSlitDouble s'‖ := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp only [tube_vslit_double_zero, zero_sub, norm_neg, tube_vslit_double_norm, le_refl]
  rcases eq_or_ne s' 0 with rfl | hs'
  · simp only [tube_vslit_double_zero, sub_zero, tube_vslit_double_norm, le_refl]
  have hm : 0 < ‖s‖ * ‖s'‖ := mul_pos (norm_pos_iff.mpr hs) (norm_pos_iff.mpr hs')
  set x := (s * conj s').re
  set y := (s * conj s').im
  have hxy : x ^ 2 + y ^ 2 = (‖s‖ * ‖s'‖) ^ 2 := tube_vslit_pair_normSq s s'
  have key : ‖s - s'‖ ^ 2 ≤ ‖tubeVSlitDouble s - tubeVSlitDouble s'‖ ^ 2 := by
    rw [tube_vslit_sq_norm_sub s s', tube_vslit_double_sq_dist s s']
    have hxm : x ≤ ‖s‖ * ‖s'‖ := by nlinarith [sq_nonneg y]
    have hq : (x ^ 2 - y ^ 2) / (‖s‖ * ‖s'‖) ≤ x := by
      rw [div_le_iff₀ hm]
      nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * x + ‖s‖ * ‖s'‖) (by linarith : 0 ≤ ‖s‖ * ‖s'‖ - x)]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp key

theorem tube_vslit_double_im (s : ℂ) :
    (tubeVSlitDouble s).im = 2 * s.re * s.im / ‖s‖ := by
  rw [tubeVSlitDouble, Complex.div_ofReal_im, sq, Complex.mul_im]
  ring

theorem tube_vslit_double_conj (s : ℂ) : tubeVSlitDouble (conj s) = conj (tubeVSlitDouble s) := by
  simp only [tubeVSlitDouble, map_div₀, map_pow, Complex.conj_ofReal, Complex.norm_conj]

theorem tube_vslit_double_neg (s : ℂ) : tubeVSlitDouble (-s) = tubeVSlitDouble s := by
  simp only [tubeVSlitDouble, neg_sq, norm_neg]

theorem tube_vslit_double_real {x : ℝ} (hx : 0 ≤ x) : tubeVSlitDouble x = x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [tubeVSlitDouble]
  · rw [tubeVSlitDouble, Complex.norm_real, Real.norm_of_nonneg hx, sq,
      mul_div_assoc, div_self (by exact_mod_cast hpos.ne'), mul_one]

theorem tube_vslit_double_imag {y : ℝ} (hy : 0 ≤ y) : tubeVSlitDouble (y * I) = -(y : ℂ) := by
  rcases eq_or_lt_of_le hy with rfl | hpos
  · simp [tubeVSlitDouble]
  · have hn : ‖(y : ℂ) * I‖ = y := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hy]
    rw [tubeVSlitDouble, hn, mul_pow, Complex.I_sq, sq]
    field_simp

/-! ### Angle halving -/

/-- Angle halving `w ↦ ‖w‖ e^{i arg w / 2}`. -/
def tubeVSlitHalf (w : ℂ) : ℂ := (‖w‖ : ℂ) * exp (((arg w / 2 : ℝ) : ℂ) * I)

theorem tube_vslit_half_norm (w : ℂ) : ‖tubeVSlitHalf w‖ = ‖w‖ := by
  rw [tubeVSlitHalf, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _)]

theorem tube_vslit_half_re (w : ℂ) : (tubeVSlitHalf w).re = ‖w‖ * Real.cos (arg w / 2) := by
  rw [tubeVSlitHalf, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem tube_vslit_half_im (w : ℂ) : (tubeVSlitHalf w).im = ‖w‖ * Real.sin (arg w / 2) := by
  rw [tubeVSlitHalf, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem tube_vslit_half_re_nonneg (w : ℂ) : 0 ≤ (tubeVSlitHalf w).re := by
  rw [tube_vslit_half_re]
  refine mul_nonneg (norm_nonneg _) (Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_)
  · linarith [Complex.neg_pi_lt_arg w]
  · linarith [Complex.arg_le_pi w]

theorem tube_vslit_half_im_nonneg {w : ℂ} (hw : 0 ≤ w.im) : 0 ≤ (tubeVSlitHalf w).im := by
  rw [tube_vslit_half_im]
  refine mul_nonneg (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
  · linarith [Complex.arg_nonneg_iff.mpr hw]
  · linarith [Complex.arg_le_pi w, Real.pi_pos]

theorem tube_vslit_half_pos {w : ℂ} (hw : 0 < w.im) :
    0 < (tubeVSlitHalf w).re ∧ 0 < (tubeVSlitHalf w).im := by
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, Complex.zero_im] at hw
    exact lt_irrefl 0 hw
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have argNonneg : 0 ≤ arg w := Complex.arg_nonneg_iff.mpr hw.le
  have argNe0 : arg w ≠ 0 := by
    intro h
    have := (Complex.arg_eq_zero_iff.mp h).2
    rw [this] at hw
    exact lt_irrefl 0 hw
  have argNePi : arg w ≠ Real.pi := by
    intro h
    have := (Complex.arg_eq_pi_iff.mp h).2
    rw [this] at hw
    exact lt_irrefl 0 hw
  have argPos : 0 < arg w := lt_of_le_of_ne argNonneg (Ne.symm argNe0)
  have argLt : arg w < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi w) argNePi
  constructor
  · rw [tube_vslit_half_re]
    refine mul_pos hn (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩) <;> linarith
  · rw [tube_vslit_half_im]
    refine mul_pos hn (Real.sin_pos_of_pos_of_lt_pi ?_ ?_) <;> linarith

/-- `tubeVSlitDouble ∘ tubeVSlitHalf = id`. -/
theorem tube_vslit_double_half (w : ℂ) : tubeVSlitDouble (tubeVSlitHalf w) = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [tubeVSlitHalf, tubeVSlitDouble]
  have hn : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw
  rw [tubeVSlitDouble, tube_vslit_half_norm, tubeVSlitHalf, mul_pow, ← Complex.exp_nat_mul]
  have e : ((2 : ℕ) : ℂ) * (((arg w / 2 : ℝ) : ℂ) * I) = (arg w : ℂ) * I := by
    push_cast
    ring
  rw [e]
  have hw' := Complex.norm_mul_exp_arg_mul_I w
  calc (‖w‖ : ℂ) ^ 2 * exp ((arg w : ℂ) * I) / (‖w‖ : ℂ)
      = (‖w‖ : ℂ) * exp ((arg w : ℂ) * I) := by field_simp
    _ = w := hw'

/-- Closed first quadrant. -/
def tubeVSlitQuadrant : Set ℂ := {s | 0 ≤ s.re ∧ 0 ≤ s.im}

theorem tube_vslit_quadrant_acute {s s' : ℂ} (hs : s ∈ tubeVSlitQuadrant)
    (hs' : s' ∈ tubeVSlitQuadrant) : 0 ≤ (s * conj s').re := by
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [mul_nonneg hs.1 hs'.1, mul_nonneg hs.2 hs'.2]

theorem tube_vslit_double_injOn : InjOn tubeVSlitDouble tubeVSlitQuadrant := by
  intro s hs s' hs' h
  have := tube_vslit_double_reverse (tube_vslit_quadrant_acute hs hs')
  rw [h, sub_self, norm_zero] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

theorem tube_vslit_half_mem {w : ℂ} (hw : 0 ≤ w.im) : tubeVSlitHalf w ∈ tubeVSlitQuadrant :=
  ⟨tube_vslit_half_re_nonneg w, tube_vslit_half_im_nonneg hw⟩

theorem tube_vslit_double_im_nonneg {s : ℂ} (hs : s ∈ tubeVSlitQuadrant) :
    0 ≤ (tubeVSlitDouble s).im := by
  rw [tube_vslit_double_im]
  exact div_nonneg (by nlinarith [mul_nonneg hs.1 hs.2]) (norm_nonneg _)

theorem tube_vslit_double_im_pos {s : ℂ} (hre : 0 < s.re) (him : 0 < s.im) :
    0 < (tubeVSlitDouble s).im := by
  have hs : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hre
    exact lt_irrefl 0 hre
  rw [tube_vslit_double_im]
  exact div_pos (by nlinarith [mul_pos hre him]) (norm_pos_iff.mpr hs)

/-- `tubeVSlitHalf ∘ tubeVSlitDouble = id` on the closed first quadrant. -/
theorem tube_vslit_half_double {s : ℂ} (hs : s ∈ tubeVSlitQuadrant) :
    tubeVSlitHalf (tubeVSlitDouble s) = s :=
  tube_vslit_double_injOn (tube_vslit_half_mem (tube_vslit_double_im_nonneg hs)) hs
    (tube_vslit_double_half _)

/-- **Angle halving is `1`-Lipschitz on the closed upper half-plane.** -/
theorem tube_vslit_half_lipschitz {w w' : ℂ} (hw : 0 ≤ w.im) (hw' : 0 ≤ w'.im) :
    ‖tubeVSlitHalf w - tubeVSlitHalf w'‖ ≤ ‖w - w'‖ := by
  have := tube_vslit_double_reverse
    (tube_vslit_quadrant_acute (tube_vslit_half_mem hw) (tube_vslit_half_mem hw'))
  rwa [tube_vslit_double_half, tube_vslit_double_half] at this

theorem tube_vslit_half_real {x : ℝ} (hx : 0 ≤ x) : tubeVSlitHalf x = x := by
  have := tube_vslit_half_double (s := (x : ℂ)) ⟨by simpa using hx, by simp⟩
  rwa [tube_vslit_double_real hx] at this

theorem tube_vslit_half_neg_real {x : ℝ} (hx : 0 ≤ x) : tubeVSlitHalf (-(x : ℂ)) = (x : ℂ) * I := by
  have hq : ((x : ℂ) * I) ∈ tubeVSlitQuadrant := ⟨by simp, by simpa using hx⟩
  have := tube_vslit_half_double hq
  rwa [tube_vslit_double_imag hx] at this


/-! ### The radial shift -/

/-- The bump `χ`: `1` on `[0, 1]`, `(3 - ρ)/2` on `[1, 3]`, `0` beyond. -/
def tubeVSlitBump (ρ : ℝ) : ℝ := min 1 (max 0 ((3 - ρ) / 2))

theorem tube_vslit_bump_nonneg (ρ : ℝ) : 0 ≤ tubeVSlitBump ρ :=
  le_min zero_le_one (le_max_left _ _)

theorem tube_vslit_bump_le_one (ρ : ℝ) : tubeVSlitBump ρ ≤ 1 := min_le_left _ _

theorem tube_vslit_bump_of_three_le {ρ : ℝ} (h : 3 ≤ ρ) : tubeVSlitBump ρ = 0 := by
  unfold tubeVSlitBump
  rw [max_eq_left (by linarith), min_eq_right zero_le_one]

theorem tube_vslit_bump_continuous : Continuous tubeVSlitBump :=
  continuous_const.min (continuous_const.max ((continuous_const.sub continuous_id).div_const 2))

theorem tube_vslit_bump_sub (ρ ρ' : ℝ) :
    |tubeVSlitBump ρ - tubeVSlitBump ρ'| ≤ |ρ - ρ'| / 2 := by
  unfold tubeVSlitBump
  rcases abs_cases (ρ - ρ') with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, abs_le] <;>
    simp only [min_def, max_def] <;> split_ifs <;> constructor <;> linarith

/-- The radial shift `V ↦ V + χ(‖V‖)` (a real translation depending on `‖V‖`). -/
def tubeVSlitShift (V : ℂ) : ℂ := V + (tubeVSlitBump ‖V‖ : ℂ)

theorem tube_vslit_shift_im (V : ℂ) : (tubeVSlitShift V).im = V.im := by
  simp [tubeVSlitShift]

theorem tube_vslit_shift_re (V : ℂ) : (tubeVSlitShift V).re = V.re + tubeVSlitBump ‖V‖ := by
  simp [tubeVSlitShift]

theorem tube_vslit_shift_of_three_le {V : ℂ} (h : 3 ≤ ‖V‖) : tubeVSlitShift V = V := by
  rw [tubeVSlitShift, tube_vslit_bump_of_three_le h, Complex.ofReal_zero, add_zero]

theorem tube_vslit_shift_sub (V V' : ℂ) : tubeVSlitShift V - tubeVSlitShift V' =
    (V - V') + ((tubeVSlitBump ‖V‖ - tubeVSlitBump ‖V'‖ : ℝ) : ℂ) := by
  simp only [tubeVSlitShift]
  push_cast
  ring

theorem tube_vslit_shift_lipschitz (V V' : ℂ) :
    ‖tubeVSlitShift V - tubeVSlitShift V'‖ ≤ 3 / 2 * ‖V - V'‖ := by
  have hb := tube_vslit_bump_sub ‖V‖ ‖V'‖
  have hn := abs_norm_sub_norm_le V V'
  rw [tube_vslit_shift_sub]
  have h := norm_add_le (V - V') ((tubeVSlitBump ‖V‖ - tubeVSlitBump ‖V'‖ : ℝ) : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  linarith

theorem tube_vslit_shift_reverse (V V' : ℂ) :
    ‖V - V'‖ ≤ 2 * ‖tubeVSlitShift V - tubeVSlitShift V'‖ := by
  have hb := tube_vslit_bump_sub ‖V‖ ‖V'‖
  have hn := abs_norm_sub_norm_le V V'
  have e : V - V' = (tubeVSlitShift V - tubeVSlitShift V') -
      ((tubeVSlitBump ‖V‖ - tubeVSlitBump ‖V'‖ : ℝ) : ℂ) := by
    rw [tube_vslit_shift_sub]
    ring
  have h := norm_sub_le (tubeVSlitShift V - tubeVSlitShift V')
    ((tubeVSlitBump ‖V‖ - tubeVSlitBump ‖V'‖ : ℝ) : ℂ)
  rw [← e, Complex.norm_real, Real.norm_eq_abs] at h
  linarith

/-- **The shift is onto**, along each horizontal line (intermediate value theorem). -/
theorem tube_vslit_shift_surj (W : ℂ) : ∃ V : ℂ, V.im = W.im ∧ tubeVSlitShift V = W := by
  set g : ℝ → ℝ := fun x => x + tubeVSlitBump ‖(x : ℂ) + (W.im : ℂ) * I‖ with hg
  have gcont : Continuous g :=
    continuous_id.add (tube_vslit_bump_continuous.comp
      (continuous_norm.comp (Complex.continuous_ofReal.add continuous_const)))
  have ga : g (W.re - 1) ≤ W.re := by
    have := tube_vslit_bump_le_one ‖((W.re - 1 : ℝ) : ℂ) + (W.im : ℂ) * I‖
    simp only [hg]
    linarith
  have gb : W.re ≤ g W.re := by
    have := tube_vslit_bump_nonneg ‖(W.re : ℂ) + (W.im : ℂ) * I‖
    simp only [hg]
    linarith
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith : W.re - 1 ≤ W.re) gcont.continuousOn
    ⟨ga, gb⟩
  refine ⟨(x : ℂ) + (W.im : ℂ) * I, by simp, ?_⟩
  apply Complex.ext
  · rw [tube_vslit_shift_re]
    have hre : ((x : ℂ) + (W.im : ℂ) * I).re = x := by simp
    rw [hre]
    exact hx
  · rw [tube_vslit_shift_im]
    simp

/-! ### The quarter map `P ∘ Tr ∘ M₂` on the closed first quadrant -/

/-- The re-uniformization on the closed first quadrant. -/
def tubeVSlitQuarter (s : ℂ) : ℂ := tubeVSlitHalf (tubeVSlitShift (tubeVSlitDouble s))

theorem tube_vslit_shift_double_im_nonneg {s : ℂ} (hs : s ∈ tubeVSlitQuadrant) :
    0 ≤ (tubeVSlitShift (tubeVSlitDouble s)).im := by
  rw [tube_vslit_shift_im]
  exact tube_vslit_double_im_nonneg hs

theorem tube_vslit_quarter_mem {s : ℂ} (hs : s ∈ tubeVSlitQuadrant) :
    tubeVSlitQuarter s ∈ tubeVSlitQuadrant :=
  tube_vslit_half_mem (tube_vslit_shift_double_im_nonneg hs)

theorem tube_vslit_quarter_double (s : ℂ) :
    tubeVSlitDouble (tubeVSlitQuarter s) = tubeVSlitShift (tubeVSlitDouble s) :=
  tube_vslit_double_half _

/-- **The quarter map is `3`-Lipschitz** on the closed first quadrant. -/
theorem tube_vslit_quarter_lipschitz {s s' : ℂ} (hs : s ∈ tubeVSlitQuadrant)
    (hs' : s' ∈ tubeVSlitQuadrant) :
    ‖tubeVSlitQuarter s - tubeVSlitQuarter s'‖ ≤ 3 * ‖s - s'‖ := by
  have h1 := tube_vslit_half_lipschitz (tube_vslit_shift_double_im_nonneg hs)
    (tube_vslit_shift_double_im_nonneg hs')
  have h2 := tube_vslit_shift_lipschitz (tubeVSlitDouble s) (tubeVSlitDouble s')
  have h3 := tube_vslit_double_lipschitz s s'
  change ‖tubeVSlitHalf (tubeVSlitShift (tubeVSlitDouble s)) -
    tubeVSlitHalf (tubeVSlitShift (tubeVSlitDouble s'))‖ ≤ 3 * ‖s - s'‖
  linarith

/-- **Reverse bound with constant `4`** on the closed first quadrant. -/
theorem tube_vslit_quarter_reverse {s s' : ℂ} (hs : s ∈ tubeVSlitQuadrant)
    (hs' : s' ∈ tubeVSlitQuadrant) :
    ‖s - s'‖ ≤ 4 * ‖tubeVSlitQuarter s - tubeVSlitQuarter s'‖ := by
  have h1 := tube_vslit_double_reverse (tube_vslit_quadrant_acute hs hs')
  have h2 := tube_vslit_shift_reverse (tubeVSlitDouble s) (tubeVSlitDouble s')
  have h3 := tube_vslit_double_lipschitz (tubeVSlitQuarter s) (tubeVSlitQuarter s')
  rw [tube_vslit_quarter_double, tube_vslit_quarter_double] at h3
  linarith

theorem tube_vslit_quarter_of_three_le {s : ℂ} (hs : s ∈ tubeVSlitQuadrant) (h : 3 ≤ ‖s‖) :
    tubeVSlitQuarter s = s := by
  rw [tubeVSlitQuarter, tube_vslit_shift_of_three_le (by rwa [tube_vslit_double_norm]),
    tube_vslit_half_double hs]

theorem tube_vslit_quarter_norm_lt {s : ℂ} (hs : s ∈ tubeVSlitQuadrant) (h : ‖s‖ < 3) :
    ‖tubeVSlitQuarter s‖ < 3 := by
  by_contra hge
  have hge' : 3 ≤ ‖tubeVSlitQuarter s‖ := not_lt.mp hge
  have fix := tube_vslit_quarter_of_three_le (tube_vslit_quarter_mem hs) hge'
  have rev := tube_vslit_quarter_reverse hs (tube_vslit_quarter_mem hs)
  rw [fix, sub_self, norm_zero, mul_zero] at rev
  have hEq : s = tubeVSlitQuarter s := sub_eq_zero.mp (norm_le_zero_iff.mp rev)
  rw [← hEq] at hge'
  linarith

theorem tube_vslit_quarter_norm_le {s : ℂ} (hs : s ∈ tubeVSlitQuadrant) {R : ℝ} (hR : 3 ≤ R)
    (h : ‖s‖ ≤ R) : ‖tubeVSlitQuarter s‖ ≤ R := by
  rcases lt_or_ge ‖s‖ 3 with h3 | h3
  · exact (tube_vslit_quarter_norm_lt hs h3).le.trans hR
  · rw [tube_vslit_quarter_of_three_le hs h3]
    exact h

theorem tube_vslit_quarter_norm_lt_of_lt {s : ℂ} (hs : s ∈ tubeVSlitQuadrant) {R : ℝ}
    (hR : 3 ≤ R) (h : ‖s‖ < R) : ‖tubeVSlitQuarter s‖ < R := by
  rcases lt_or_ge ‖s‖ 3 with h3 | h3
  · exact (tube_vslit_quarter_norm_lt hs h3).trans_le hR
  · rw [tube_vslit_quarter_of_three_le hs h3]
    exact h

theorem tube_vslit_quarter_pos {s : ℂ} (hre : 0 < s.re) (him : 0 < s.im) :
    0 < (tubeVSlitQuarter s).re ∧ 0 < (tubeVSlitQuarter s).im :=
  tube_vslit_half_pos (by rw [tube_vslit_shift_im]; exact tube_vslit_double_im_pos hre him)

/-- **The quarter map is onto the open first quadrant.** -/
theorem tube_vslit_quarter_surj {t : ℂ} (hre : 0 < t.re) (him : 0 < t.im) :
    ∃ s, 0 < s.re ∧ 0 < s.im ∧ tubeVSlitQuarter s = t := by
  obtain ⟨V, hVim, hV⟩ := tube_vslit_shift_surj (tubeVSlitDouble t)
  have hVpos : 0 < V.im := by
    rw [hVim]
    exact tube_vslit_double_im_pos hre him
  obtain ⟨h1, h2⟩ := tube_vslit_half_pos hVpos
  refine ⟨tubeVSlitHalf V, h1, h2, ?_⟩
  rw [tubeVSlitQuarter, tube_vslit_double_half, hV, tube_vslit_half_double ⟨hre.le, him.le⟩]

/-- On the positive real axis the quarter map is real. -/
theorem tube_vslit_quarter_real {x : ℝ} (hx : 0 ≤ x) :
    tubeVSlitQuarter x = ((x + tubeVSlitBump x : ℝ) : ℂ) := by
  rw [tubeVSlitQuarter, tube_vslit_double_real hx, tubeVSlitShift, Complex.norm_real,
    Real.norm_of_nonneg hx, ← Complex.ofReal_add]
  exact tube_vslit_half_real (by linarith [tube_vslit_bump_nonneg x])

/-- On the positive imaginary axis: either the fold value, a real number in `[0, 1]`, or a
purely imaginary value. -/
theorem tube_vslit_quarter_imag {y : ℝ} (hy : 0 ≤ y) :
    (tubeVSlitQuarter (y * I) = ((tubeVSlitBump y - y : ℝ) : ℂ) ∧ 0 ≤ tubeVSlitBump y - y) ∨
    (tubeVSlitQuarter (y * I)).re = 0 := by
  have hd : tubeVSlitShift (tubeVSlitDouble (y * I)) = ((tubeVSlitBump y - y : ℝ) : ℂ) := by
    rw [tube_vslit_double_imag hy, tubeVSlitShift, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hy]
    push_cast
    ring
  rw [tubeVSlitQuarter, hd]
  rcases le_or_gt 0 (tubeVSlitBump y - y) with h | h
  · exact Or.inl ⟨tube_vslit_half_real h, h⟩
  · right
    have e : ((tubeVSlitBump y - y : ℝ) : ℂ) = -((y - tubeVSlitBump y : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e, tube_vslit_half_neg_real (by linarith)]
    simp

/-- **The fold.** If `U x = U (-x)` for `0 ≤ x ≤ 1`, the two branches meeting on the positive
imaginary axis have the same `U`-value. -/
theorem tube_vslit_quarter_imag_fold {M : Type*} {U : ℂ → M}
    (double : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → U x = U (-(x : ℂ))) {y : ℝ} (hy : 0 ≤ y) :
    U (tubeVSlitQuarter (y * I)) = U (-conj (tubeVSlitQuarter (y * I))) ∧
    U (conj (tubeVSlitQuarter (y * I))) = U (-tubeVSlitQuarter (y * I)) := by
  rcases tube_vslit_quarter_imag hy with ⟨h, hx⟩ | h
  · have hx1 : tubeVSlitBump y - y ≤ 1 := by linarith [tube_vslit_bump_le_one y]
    rw [h, Complex.conj_ofReal]
    exact ⟨double _ hx hx1, double _ hx hx1⟩
  · have e1 : -conj (tubeVSlitQuarter (y * I)) = tubeVSlitQuarter (y * I) := by
      apply Complex.ext <;> simp [h]
    have e2 : conj (tubeVSlitQuarter (y * I)) = -tubeVSlitQuarter (y * I) := by
      apply Complex.ext <;> simp [h]
    rw [e1, e2]
    exact ⟨rfl, rfl⟩

/-! ### Branches: the quarter map transported by a reflection -/

/-- Projection onto the closed first quadrant (`1`-Lipschitz). -/
def tubeVSlitProj (s : ℂ) : ℂ := ⟨max s.re 0, max s.im 0⟩

theorem tube_vslit_proj_mem (s : ℂ) : tubeVSlitProj s ∈ tubeVSlitQuadrant :=
  ⟨le_max_right _ _, le_max_right _ _⟩

theorem tube_vslit_proj_of_mem {s : ℂ} (hs : s ∈ tubeVSlitQuadrant) : tubeVSlitProj s = s :=
  Complex.ext (max_eq_left hs.1) (max_eq_left hs.2)

theorem tube_vslit_proj_lipschitz (s s' : ℂ) : ‖tubeVSlitProj s - tubeVSlitProj s'‖ ≤ ‖s - s'‖ := by
  have h1 := abs_max_sub_max_le_abs s.re s'.re 0
  have h2 := abs_max_sub_max_le_abs s.im s'.im 0
  have e1 := sq_le_sq.mpr h1
  have e2 := sq_le_sq.mpr h2
  have key : ‖tubeVSlitProj s - tubeVSlitProj s'‖ ^ 2 ≤ ‖s - s'‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [tubeVSlitProj, Complex.sub_re, Complex.sub_im]
    nlinarith [e1, e2]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp key

/-- The branch of the model map on the quadrant `q⁻¹(Q)`, for a reflection `q`. -/
def tubeVSlitBranch (q : ℂ → ℂ) (s : ℂ) : ℂ := q (tubeVSlitQuarter (q s))

/-- Its globally `3`-Lipschitz extension. -/
def tubeVSlitBranchExt (q : ℂ → ℂ) (s : ℂ) : ℂ := q (tubeVSlitQuarter (tubeVSlitProj (q s)))

theorem tube_vslit_branchExt_eq {q : ℂ → ℂ} {s : ℂ} (hs : q s ∈ tubeVSlitQuadrant) :
    tubeVSlitBranchExt q s = tubeVSlitBranch q s := by
  rw [tubeVSlitBranchExt, tubeVSlitBranch, tube_vslit_proj_of_mem hs]

section Reflection

variable {q : ℂ → ℂ} (iso : ∀ a b, ‖q a - q b‖ = ‖a - b‖)
include iso

theorem tube_vslit_branchExt_lipschitz (s s' : ℂ) :
    ‖tubeVSlitBranchExt q s - tubeVSlitBranchExt q s'‖ ≤ 3 * ‖s - s'‖ := by
  rw [tubeVSlitBranchExt, tubeVSlitBranchExt, iso, ← iso s s']
  exact (tube_vslit_quarter_lipschitz (tube_vslit_proj_mem _) (tube_vslit_proj_mem _)).trans
    (mul_le_mul_of_nonneg_left (tube_vslit_proj_lipschitz _ _) (by norm_num))

theorem tube_vslit_branch_lipschitz {s s' : ℂ} (hs : q s ∈ tubeVSlitQuadrant)
    (hs' : q s' ∈ tubeVSlitQuadrant) :
    ‖tubeVSlitBranch q s - tubeVSlitBranch q s'‖ ≤ 3 * ‖s - s'‖ := by
  rw [tubeVSlitBranch, tubeVSlitBranch, iso, ← iso s s']
  exact tube_vslit_quarter_lipschitz hs hs'

theorem tube_vslit_branch_reverse {s s' : ℂ} (hs : q s ∈ tubeVSlitQuadrant)
    (hs' : q s' ∈ tubeVSlitQuadrant) :
    ‖s - s'‖ ≤ 4 * ‖tubeVSlitBranch q s - tubeVSlitBranch q s'‖ := by
  rw [tubeVSlitBranch, tubeVSlitBranch, iso, ← iso s s']
  exact tube_vslit_quarter_reverse hs hs'

end Reflection

theorem tube_vslit_iso_id : ∀ a b : ℂ, ‖id a - id b‖ = ‖a - b‖ := fun _ _ => rfl

theorem tube_vslit_iso_conj : ∀ a b : ℂ, ‖conj a - conj b‖ = ‖a - b‖ := by
  intro a b
  rw [← map_sub, Complex.norm_conj]

theorem tube_vslit_iso_negConj : ∀ a b : ℂ, ‖-conj a - -conj b‖ = ‖a - b‖ := by
  intro a b
  rw [neg_sub_neg, ← map_sub, Complex.norm_conj, norm_sub_rev]

theorem tube_vslit_iso_neg : ∀ a b : ℂ, ‖-a - -b‖ = ‖a - b‖ := by
  intro a b
  rw [neg_sub_neg, norm_sub_rev]

/-! ### The model map -/

/-- **Osserman's re-uniformization in the symmetric model.** -/
def tubeVSlitModel (s : ℂ) : ℂ :=
  if 0 ≤ s.re then (if 0 ≤ s.im then tubeVSlitQuarter s else conj (tubeVSlitQuarter (conj s)))
  else (if 0 ≤ s.im then -conj (tubeVSlitQuarter (-conj s)) else -tubeVSlitQuarter (-s))

theorem tube_vslit_model_one {s : ℂ} (hre : 0 ≤ s.re) (him : 0 ≤ s.im) :
    tubeVSlitModel s = tubeVSlitBranch id s := by
  simp [tubeVSlitModel, tubeVSlitBranch, hre, him]

theorem tube_vslit_model_four {s : ℂ} (hre : 0 ≤ s.re) (him : s.im ≤ 0) :
    tubeVSlitModel s = tubeVSlitBranch (fun z => conj z) s := by
  rcases lt_or_eq_of_le him with hlt | heq
  · simp [tubeVSlitModel, tubeVSlitBranch, hre, not_le.mpr hlt]
  · have hs : s = (s.re : ℂ) := Complex.ext (by simp) (by simp [heq])
    have hreal := tube_vslit_quarter_real hre
    rw [← hs] at hreal
    simp only [tubeVSlitModel, tubeVSlitBranch, hre, heq, le_refl, ↓reduceIte]
    rw [show conj s = s by rw [hs, Complex.conj_ofReal, ← hs], hreal, Complex.conj_ofReal]

theorem tube_vslit_model_two {M : Type*} {U : ℂ → M}
    (double : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → U x = U (-(x : ℂ))) {s : ℂ} (hre : s.re ≤ 0)
    (him : 0 ≤ s.im) :
    U (tubeVSlitModel s) = U (tubeVSlitBranch (fun z => -conj z) s) := by
  rcases lt_or_eq_of_le hre with hlt | heq
  · simp [tubeVSlitModel, tubeVSlitBranch, not_le.mpr hlt, him]
  · have hs : s = (s.im : ℂ) * I := Complex.ext (by simp [heq]) (by simp)
    have hq : -conj s = s := by
      rw [hs]
      simp
    simp only [tubeVSlitModel, tubeVSlitBranch, heq, le_refl, him, ↓reduceIte]
    rw [hq, hs]
    exact (tube_vslit_quarter_imag_fold double him).1

theorem tube_vslit_model_three {M : Type*} {U : ℂ → M}
    (double : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → U x = U (-(x : ℂ))) {s : ℂ} (hre : s.re ≤ 0)
    (him : s.im ≤ 0) :
    U (tubeVSlitModel s) = U (tubeVSlitBranch (fun z => -z) s) := by
  show U (tubeVSlitModel s) = U (-(tubeVSlitQuarter (-s)))
  rcases lt_or_eq_of_le hre with hlt | heq
  · rcases lt_or_eq_of_le him with himlt | himeq
    · simp [tubeVSlitModel, not_le.mpr hlt, not_le.mpr himlt]
    · have hpos : 0 ≤ -s.re := by linarith
      have hreal := tube_vslit_quarter_real hpos
      have hneg : -s = ((-s.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [himeq])
      have hnc : -conj s = -s := Complex.ext (by simp) (by simp [himeq])
      have hmodel : tubeVSlitModel s = -conj (tubeVSlitQuarter (-conj s)) := by
        simp only [tubeVSlitModel, not_le.mpr hlt, himeq, le_refl, ↓reduceIte]
      rw [hmodel, hnc, hneg, hreal, Complex.conj_ofReal]
  · -- on the negative imaginary axis: the fold, seen from the lower half-plane
    have hy : 0 ≤ -s.im := by linarith
    have hn : -s = ((-s.im : ℝ) : ℂ) * I := Complex.ext (by simp [heq]) (by simp)
    have hmodel : tubeVSlitModel s = conj (tubeVSlitQuarter (((-s.im : ℝ) : ℂ) * I)) := by
      rcases lt_or_eq_of_le him with himlt | himeq
      · have hc : conj s = ((-s.im : ℝ) : ℂ) * I := Complex.ext (by simp [heq]) (by simp)
        simp only [tubeVSlitModel, heq, le_refl, not_le.mpr himlt, ↓reduceIte]
        rw [hc]
      · have s0 : s = 0 := Complex.ext (by simp [heq]) (by simp [himeq])
        have hreal := tube_vslit_quarter_real (le_refl (0 : ℝ))
        have e0 : ((-s.im : ℝ) : ℂ) * I = 0 := by
          rw [himeq]
          simp
        rw [e0, s0]
        simp only [Complex.ofReal_zero, zero_add] at hreal
        simp only [tubeVSlitModel, Complex.zero_re, Complex.zero_im, le_refl, ↓reduceIte]
        rw [hreal, Complex.conj_ofReal]
    rw [hmodel, hn]
    exact (tube_vslit_quarter_imag_fold double hy).2

theorem tube_vslit_model_of_three_le {s : ℂ} (h : 3 ≤ ‖s‖) : tubeVSlitModel s = s := by
  by_cases hre : 0 ≤ s.re
  · by_cases him : 0 ≤ s.im
    · simp only [tubeVSlitModel, hre, him, ↓reduceIte]
      exact tube_vslit_quarter_of_three_le ⟨hre, him⟩ h
    · have hq : conj s ∈ tubeVSlitQuadrant := ⟨by simpa using hre, by simp; linarith⟩
      simp only [tubeVSlitModel, hre, him, ↓reduceIte]
      rw [tube_vslit_quarter_of_three_le hq (by rwa [Complex.norm_conj]), Complex.conj_conj]
  · by_cases him : 0 ≤ s.im
    · have hq : -conj s ∈ tubeVSlitQuadrant := ⟨by simp; linarith, by simpa using him⟩
      simp only [tubeVSlitModel, hre, him, ↓reduceIte]
      rw [tube_vslit_quarter_of_three_le hq (by rwa [norm_neg, Complex.norm_conj]), map_neg,
        Complex.conj_conj, neg_neg]
    · have hq : -s ∈ tubeVSlitQuadrant := ⟨by simp; linarith, by simp; linarith⟩
      simp only [tubeVSlitModel, hre, him, ↓reduceIte]
      rw [tube_vslit_quarter_of_three_le hq (by rwa [norm_neg]), neg_neg]

theorem tube_vslit_model_norm_le {s : ℂ} {R : ℝ} (hR : 3 ≤ R) (h : ‖s‖ ≤ R) :
    ‖tubeVSlitModel s‖ ≤ R := by
  by_cases hre : 0 ≤ s.re
  · by_cases him : 0 ≤ s.im
    · simp only [tubeVSlitModel, hre, him, ↓reduceIte]
      exact tube_vslit_quarter_norm_le ⟨hre, him⟩ hR h
    · have hq : conj s ∈ tubeVSlitQuadrant := ⟨by simpa using hre, by simp; linarith⟩
      simp only [tubeVSlitModel, hre, him, ↓reduceIte, Complex.norm_conj]
      exact tube_vslit_quarter_norm_le hq hR (by rwa [Complex.norm_conj])
  · by_cases him : 0 ≤ s.im
    · have hq : -conj s ∈ tubeVSlitQuadrant := ⟨by simp; linarith, by simpa using him⟩
      simp only [tubeVSlitModel, hre, him, ↓reduceIte, norm_neg, Complex.norm_conj]
      exact tube_vslit_quarter_norm_le hq hR (by rwa [norm_neg, Complex.norm_conj])
    · have hq : -s ∈ tubeVSlitQuadrant := ⟨by simp; linarith, by simp; linarith⟩
      simp only [tubeVSlitModel, hre, him, ↓reduceIte, norm_neg]
      exact tube_vslit_quarter_norm_le hq hR (by rwa [norm_neg])

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_vslit_double_lipschitz
#print axioms TwoAxisHelicoid.tube_vslit_double_reverse
#print axioms TwoAxisHelicoid.tube_vslit_half_lipschitz
#print axioms TwoAxisHelicoid.tube_vslit_half_double
#print axioms TwoAxisHelicoid.tube_vslit_quarter_reverse
#print axioms TwoAxisHelicoid.tube_vslit_quarter_surj
#print axioms TwoAxisHelicoid.tube_vslit_quarter_imag_fold
#print axioms TwoAxisHelicoid.tube_vslit_shift_surj
#print axioms TwoAxisHelicoid.tube_vslit_model_two
#print axioms TwoAxisHelicoid.tube_vslit_model_three
#print axioms TwoAxisHelicoid.tube_vslit_model_four
#print axioms TwoAxisHelicoid.tube_vslit_model_of_three_le
#print axioms TwoAxisHelicoid.tube_vslit_branchExt_lipschitz
