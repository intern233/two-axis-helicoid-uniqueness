import TwoAxisHelicoid.UTSMinimalGraphCircle
import TwoAxisHelicoid.UTSMinimalGraphAbsorb

/-!
# Theorem UTS-M: uniform tilt stability of multivalued minimal graphs

Study: `audit/independent-annals-20261127/cm7-replacement-uts.md`, §2.1 and §3.6.

`uts_mg_uniform`. Let `u` be smooth with minimal log-graph on the box
`utsMgBox t₁ t₂ θc = [t₁-1, t₂+1] × [θc-π-2, θc+π+2]` (log-polar coordinates `t + iθ`), with
Cartesian slope `‖v‖ ≤ ε₀ ≤ 1/3` there, `0 < a, b ≤ 1/2`, `t₁ + 4 ≤ t₂`,
`ε₀² · utsMgTinyConstant ≤ κ = min a b`, and a jump across one turn
`‖v(z + 2πi) - v(z)‖ ≤ 2Λε₀ e^{-a(Re z - t₁)}` on the strip `|Im z - (θc - π)| ≤ 1`.
Then there is `V` with `‖V‖ ≤ ε₀` such that, with `Φ(t) = e^{-b(t₂-t)} + e^{-a(t-t₁)}`,
* (a) `H(z) ≤ C (1 + Λ/κ) ε₀ Φ(Re z)` on the window `[t₁, t₂] × [θc-π, θc+π]`;
* (b) `‖v(z) - V‖ + H(z) ≤ C (1 + Λ/κ) ε₀ Φ(Re z)` on `[t₁+1, t₂-1] × [θc-π, θc+π]`;
`C = utsMgConstant`. The bound does not depend on `t₂ - t₁`.

Proof (one-shot absorption, no continuity argument): `𝔥 = sup H/Φ` over the window is finite
by the crude log Heinz bound; the circle bound (`uts_mg_circle_bound`: Fourier modes with the
minimal-surface source, Parseval, Agmon), the jump (to leave the window by one turn), and
the log Heinz bound at the centre of each unit disk give
`𝔥² ≤ K₀ε₀² + K₁(β² + 4πβ𝔥 + 4Λ²ε₀²)`, which `uts_mg_absorb` solves.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter MeasureTheory Metric Complex
open scoped Topology ContDiff

/-- On a unit `t`-interval the weight changes by at most `e^{1/2}`. -/
theorem uts_mg_weight_ratio {a b t₁ t₂ t t₀ : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (hb : 0 ≤ b)
    (hb' : b ≤ 1 / 2) (h : |t - t₀| ≤ 1) :
    utsMgWeight a b t₁ t₂ t ≤ Real.exp (1 / 2) * utsMgWeight a b t₁ t₂ t₀ := by
  have h1 := abs_le.mp h
  have k1 : -b * (t₂ - t) ≤ -b * (t₂ - t₀) + 1 / 2 := by
    have := mul_le_mul_of_nonneg_left (show t - t₀ ≤ 1 by linarith) hb
    nlinarith
  have k2 : -a * (t - t₁) ≤ -a * (t₀ - t₁) + 1 / 2 := by
    have := mul_le_mul_of_nonneg_left (show -(t - t₀) ≤ 1 by linarith) ha
    nlinarith
  have e1 := Real.exp_le_exp.mpr k1
  have e2 := Real.exp_le_exp.mpr k2
  rw [Real.exp_add] at e1 e2
  unfold utsMgWeight
  linarith

theorem uts_mg_weight_sq_ratio {a b t₁ t₂ t t₀ : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (hb : 0 ≤ b)
    (hb' : b ≤ 1 / 2) (h : |t - t₀| ≤ 1) :
    utsMgWeight a b t₁ t₂ t ^ 2 ≤ Real.exp 1 * utsMgWeight a b t₁ t₂ t₀ ^ 2 := by
  have r := uts_mg_weight_ratio (t₁ := t₁) (t₂ := t₂) ha ha' hb hb' h
  have p := uts_mg_weight_pos a b t₁ t₂ t
  have e : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  have s := pow_le_pow_left₀ p.le r 2
  rw [e]
  nlinarith

/-- Near either end of `[t₁, t₂]` the weight is at least `e^{-1}`. -/
theorem uts_mg_weight_boundary {a b t₁ t₂ t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (hb : 0 ≤ b)
    (hb' : b ≤ 1 / 2) (near : t < t₁ + 2 ∨ t₂ - 2 < t) :
    Real.exp (-1) ≤ utsMgWeight a b t₁ t₂ t := by
  unfold utsMgWeight
  rcases near with h | h
  · have k : -1 ≤ -a * (t - t₁) := by
      have := mul_le_mul_of_nonneg_left (show t - t₁ ≤ 2 by linarith) ha
      nlinarith
    have := Real.exp_le_exp.mpr k
    linarith [Real.exp_pos (-b * (t₂ - t))]
  · have k : -1 ≤ -b * (t₂ - t) := by
      have := mul_le_mul_of_nonneg_left (show t₂ - t ≤ 2 by linarith) hb
      nlinarith
    have := Real.exp_le_exp.mpr k
    linarith [Real.exp_pos (-a * (t - t₁))]

theorem uts_mg_exp_le_weight (a b t₁ t₂ t : ℝ) :
    Real.exp (-a * (t - t₁)) ≤ utsMgWeight a b t₁ t₂ t := by
  unfold utsMgWeight; linarith [Real.exp_pos (-b * (t₂ - t))]

/-- **Step 4, the disk.** On the unit disk around an interior window point the slope stays
within `√(2e) Φ √(S_β + 4Λ²ε₀²)` of `V`, leaving the window by one turn where needed. -/
theorem uts_mg_disk_bound {u : ℂ → ℝ} {t₁ t₂ θc ε₀ Λ a b Sβ : ℝ} {V z : ℂ}
    (ha : 0 < a) (ha' : a ≤ 1 / 2) (hb : 0 < b) (hb' : b ≤ 1 / 2) (hSβ : 0 ≤ Sβ)
    (jump : ∀ z : ℂ, t₁ ≤ z.re → z.re ≤ t₂ → |z.im - (θc - Real.pi)| ≤ 1 →
      ‖utsMgSlope u (z + logarithmicGraphStep) - utsMgSlope u z‖ ≤
        2 * Λ * ε₀ * Real.exp (-a * (z.re - t₁)))
    (circle : ∀ t ∈ Icc (t₁ + 1) (t₂ - 1),
      ∀ θ ∈ Icc (θc - Real.pi) (θc - Real.pi + 2 * Real.pi),
        ‖utsMgSlope u ((t : ℂ) + θ * I) - V‖ ^ 2 ≤ utsMgWeight a b t₁ t₂ t ^ 2 * Sβ)
    (z1 : t₁ + 2 ≤ z.re) (z2 : z.re ≤ t₂ - 2) (z3 : |z.im - θc| ≤ Real.pi) :
    ∀ w ∈ ball z 1, ‖utsMgSlope u w - V‖ ^ 2 ≤
      2 * Real.exp 1 * utsMgWeight a b t₁ t₂ z.re ^ 2 * (Sβ + 4 * Λ ^ 2 * ε₀ ^ 2) := by
  intro w hw
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  rw [mem_ball, dist_eq_norm] at hw
  have hre := abs_re_le_norm (w - z)
  have him := abs_im_le_norm (w - z)
  rw [sub_re] at hre
  rw [sub_im] at him
  have a1 := abs_lt.mp (lt_of_le_of_lt hre hw)
  have a2 := abs_lt.mp (lt_of_le_of_lt him hw)
  have a3 := abs_le.mp z3
  have tw : w.re ∈ Icc (t₁ + 1) (t₂ - 1) := ⟨by linarith, by linarith⟩
  have tw' : t₁ ≤ w.re ∧ w.re ≤ t₂ := ⟨by linarith, by linarith⟩
  set Φw := utsMgWeight a b t₁ t₂ w.re with hΦw
  have Φw0 : 0 < Φw := uts_mg_weight_pos _ _ _ _ _
  have ratio : Φw ^ 2 ≤ Real.exp 1 * utsMgWeight a b t₁ t₂ z.re ^ 2 :=
    uts_mg_weight_sq_ratio ha.le ha' hb.le hb' (abs_le.mpr ⟨by linarith, by linarith⟩)
  have ew : Real.exp (-a * (w.re - t₁)) ≤ Φw := uts_mg_exp_le_weight a b t₁ t₂ w.re
  have wform : w = (w.re : ℂ) + (w.im : ℂ) * I := (re_add_im w).symm
  have step : logarithmicGraphStep = (2 * Real.pi : ℝ) * I := by
    rw [logarithmicGraphStep]; push_cast; ring
  -- in all cases: `‖v w - V‖² ≤ 2 Φw² (Sβ + 4Λ²ε₀²)`
  have key : ‖utsMgSlope u w - V‖ ^ 2 ≤ 2 * (Φw ^ 2 * (Sβ + 4 * Λ ^ 2 * ε₀ ^ 2)) := by
    have comb (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (x : ℝ) (hx : x ≤ p + q)
        (hx0 : 0 ≤ x) (hp2 : p ^ 2 ≤ Φw ^ 2 * Sβ) (hq2 : q ≤ 2 * Λ * ε₀ * Φw) :
        x ^ 2 ≤ 2 * (Φw ^ 2 * (Sβ + 4 * Λ ^ 2 * ε₀ ^ 2)) := by
      have s1 : x ^ 2 ≤ (p + q) ^ 2 := pow_le_pow_left₀ hx0 hx 2
      have s2 : q ^ 2 ≤ (2 * Λ * ε₀ * Φw) ^ 2 := pow_le_pow_left₀ hq hq2 2
      nlinarith [sq_nonneg (p - q)]
    by_cases hA : w.im ∈ Icc (θc - Real.pi) (θc - Real.pi + 2 * Real.pi)
    · have c := circle w.re tw w.im hA
      rw [← wform] at c
      have : 0 ≤ Φw ^ 2 * (4 * Λ ^ 2 * ε₀ ^ 2) := by positivity
      nlinarith
    · rcases not_and_or.mp hA with hlow | hhigh
      · -- below the window: go up one turn
        have hlow' : w.im < θc - Real.pi := not_le.mp hlow
        set w₂ := w + logarithmicGraphStep with hw₂
        have im₂ : w₂.im = w.im + 2 * Real.pi := by
          rw [hw₂, add_im, sublinear_sep_step_im]
        have re₂ : w₂.re = w.re := by rw [hw₂, add_re, sublinear_sep_step_re, add_zero]
        have form₂ : w₂ = (w.re : ℂ) + ((w.im + 2 * Real.pi : ℝ) : ℂ) * I := by
          rw [← re₂, ← im₂]; exact (re_add_im w₂).symm
        have c := circle w.re tw (w.im + 2 * Real.pi) ⟨by linarith, by linarith⟩
        rw [← form₂] at c
        have j := jump w tw'.1 tw'.2 (abs_le.mpr ⟨by linarith, by linarith⟩)
        have tri : ‖utsMgSlope u w - V‖ ≤ ‖utsMgSlope u w₂ - V‖ +
            ‖utsMgSlope u w₂ - utsMgSlope u w‖ := by
          have := norm_sub_le_norm_sub_add_norm_sub (utsMgSlope u w) (utsMgSlope u w₂) V
          rw [norm_sub_rev (utsMgSlope u w) (utsMgSlope u w₂)] at this
          linarith
        have jq : ‖utsMgSlope u w₂ - utsMgSlope u w‖ ≤ 2 * Λ * ε₀ * Φw := by
          have hΛε : 0 ≤ 2 * Λ * ε₀ := by
            have := (norm_nonneg _).trans j
            by_contra hneg
            have : 2 * Λ * ε₀ * Real.exp (-a * (w.re - t₁)) < 0 :=
              mul_neg_of_neg_of_pos (not_le.mp hneg) (Real.exp_pos _)
            linarith
          exact j.trans (mul_le_mul_of_nonneg_left ew hΛε)
        exact comb _ _ (norm_nonneg _) (norm_nonneg _) _ tri (norm_nonneg _) c jq
      · -- above the window: go down one turn
        have hhigh' : θc - Real.pi + 2 * Real.pi < w.im := not_le.mp hhigh
        set w₀ := (w.re : ℂ) + ((w.im - 2 * Real.pi : ℝ) : ℂ) * I with hw₀
        have re₀ : w₀.re = w.re := by rw [hw₀]; simp
        have im₀ : w₀.im = w.im - 2 * Real.pi := by rw [hw₀]; simp
        have back : w₀ + logarithmicGraphStep = w := by
          rw [step, hw₀]
          conv_rhs => rw [wform]
          push_cast; ring
        have c := circle w.re tw (w.im - 2 * Real.pi) ⟨by linarith, by linarith⟩
        rw [← hw₀] at c
        have j := jump w₀ (by rw [re₀]; exact tw'.1) (by rw [re₀]; exact tw'.2)
          (by rw [im₀]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
        rw [back, re₀] at j
        have tri : ‖utsMgSlope u w - V‖ ≤ ‖utsMgSlope u w₀ - V‖ +
            ‖utsMgSlope u w - utsMgSlope u w₀‖ := by
          have := norm_sub_le_norm_sub_add_norm_sub (utsMgSlope u w) (utsMgSlope u w₀) V
          linarith
        have jq : ‖utsMgSlope u w - utsMgSlope u w₀‖ ≤ 2 * Λ * ε₀ * Φw := by
          have hΛε : 0 ≤ 2 * Λ * ε₀ := by
            have := (norm_nonneg _).trans j
            by_contra hneg
            have : 2 * Λ * ε₀ * Real.exp (-a * (w.re - t₁)) < 0 :=
              mul_neg_of_neg_of_pos (not_le.mp hneg) (Real.exp_pos _)
            linarith
          exact j.trans (mul_le_mul_of_nonneg_left ew hΛε)
        exact comb _ _ (norm_nonneg _) (norm_nonneg _) _ tri (norm_nonneg _) c jq
  have hS : 0 ≤ Sβ + 4 * Λ ^ 2 * ε₀ ^ 2 := by positivity
  calc ‖utsMgSlope u w - V‖ ^ 2 ≤ 2 * (Φw ^ 2 * (Sβ + 4 * Λ ^ 2 * ε₀ ^ 2)) := key
    _ ≤ 2 * (Real.exp 1 * utsMgWeight a b t₁ t₂ z.re ^ 2 * (Sβ + 4 * Λ ^ 2 * ε₀ ^ 2)) := by
        have := mul_le_mul_of_nonneg_right ratio hS
        linarith
    _ = _ := by ring

/-- **Step 4, the Hessian.** At an interior window point, P_log on the unit disk gives
`(H/Φ)² ≤ K₁ (S_β + 4Λ²ε₀²)`. -/
theorem uts_mg_step_four {u : ℂ → ℝ} {t₁ t₂ θc ε₀ Λ a b Sβ : ℝ} {V z : ℂ}
    (ha : 0 < a) (ha' : a ≤ 1 / 2) (hb : 0 < b) (hb' : b ≤ 1 / 2) (hSβ : 0 ≤ Sβ)
    (small : ε₀ ≤ 1 / 3)
    (smooth : ∀ w ∈ utsMgBox t₁ t₂ θc, ContDiffAt ℝ ∞ u w)
    (minimal : ∀ w ∈ utsMgBox t₁ t₂ θc, coordinateMeanCurvature (logarithmicGraph u) w = 0)
    (slope : ∀ w ∈ utsMgBox t₁ t₂ θc, ‖utsMgSlope u w‖ ≤ ε₀)
    (jump : ∀ z : ℂ, t₁ ≤ z.re → z.re ≤ t₂ → |z.im - (θc - Real.pi)| ≤ 1 →
      ‖utsMgSlope u (z + logarithmicGraphStep) - utsMgSlope u z‖ ≤
        2 * Λ * ε₀ * Real.exp (-a * (z.re - t₁)))
    (circle : ∀ t ∈ Icc (t₁ + 1) (t₂ - 1),
      ∀ θ ∈ Icc (θc - Real.pi) (θc - Real.pi + 2 * Real.pi),
        ‖utsMgSlope u ((t : ℂ) + θ * I) - V‖ ^ 2 ≤ utsMgWeight a b t₁ t₂ t ^ 2 * Sβ)
    (z1 : t₁ + 2 ≤ z.re) (z2 : z.re ≤ t₂ - 2) (z3 : |z.im - θc| ≤ Real.pi) :
    (utsMgHess u z / utsMgWeight a b t₁ t₂ z.re) ^ 2 ≤ utsMgK₁ * (Sβ + 4 * Λ ^ 2 * ε₀ ^ 2) := by
  have sub := uts_mg_ball_sub_box (by linarith : t₁ ≤ z.re) (by linarith : z.re ≤ t₂) z3
  have disk := uts_mg_disk_bound ha ha' hb hb' hSβ jump circle z1 z2 z3
  have hΦ : 0 < utsMgWeight a b t₁ t₂ z.re := uts_mg_weight_pos _ _ _ _ _
  have hS : 0 ≤ 2 * Real.exp 1 * utsMgWeight a b t₁ t₂ z.re ^ 2 * (Sβ + 4 * Λ ^ 2 * ε₀ ^ 2) := by
    positivity
  have osc : ∀ w ∈ ball z 1, ‖utsMgSlope u w - V‖ ≤
      Real.sqrt (2 * Real.exp 1 * utsMgWeight a b t₁ t₂ z.re ^ 2 * (Sβ + 4 * Λ ^ 2 * ε₀ ^ 2)) :=
    fun w hw => Real.le_sqrt_of_sq_le (disk w hw)
  have plog := uts_mg_hess_le_osc (fun w hw => smooth w (sub hw)) (fun w hw => minimal w (sub hw))
    (fun w hw => (slope w (sub hw)).trans small) osc
  have hH0 : 0 ≤ utsMgHess u z := norm_nonneg _
  have sq := pow_le_pow_left₀ hH0 plog 2
  rw [mul_pow, Real.sq_sqrt hS] at sq
  rw [div_pow, div_le_iff₀ (by positivity)]
  unfold utsMgK₁
  linarith

/-- **Theorem UTS-M.** -/
theorem uts_mg_uniform {u : ℂ → ℝ} {t₁ t₂ θc ε₀ Λ a b : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1 / 2) (hb : 0 < b) (hb' : b ≤ 1 / 2) (hΛ : 0 ≤ Λ)
    (long : t₁ + 4 ≤ t₂) (hε : 0 < ε₀) (small : ε₀ ≤ 1 / 3)
    (tiny : ε₀ ^ 2 * utsMgTinyConstant ≤ min a b)
    (smooth : ∀ z ∈ utsMgBox t₁ t₂ θc, ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z ∈ utsMgBox t₁ t₂ θc, coordinateMeanCurvature (logarithmicGraph u) z = 0)
    (slope : ∀ z ∈ utsMgBox t₁ t₂ θc, ‖utsMgSlope u z‖ ≤ ε₀)
    (jump : ∀ z : ℂ, t₁ ≤ z.re → z.re ≤ t₂ → |z.im - (θc - Real.pi)| ≤ 1 →
      ‖utsMgSlope u (z + logarithmicGraphStep) - utsMgSlope u z‖ ≤
        2 * Λ * ε₀ * Real.exp (-a * (z.re - t₁))) :
    ∃ V : ℂ, ‖V‖ ≤ ε₀ ∧
      (∀ z : ℂ, t₁ ≤ z.re → z.re ≤ t₂ → |z.im - θc| ≤ Real.pi →
        utsMgHess u z ≤ utsMgConstant * (1 + Λ / min a b) * ε₀ * utsMgWeight a b t₁ t₂ z.re) ∧
      (∀ z : ℂ, t₁ + 1 ≤ z.re → z.re ≤ t₂ - 1 → |z.im - θc| ≤ Real.pi →
        ‖utsMgSlope u z - V‖ + utsMgHess u z ≤
          utsMgConstant * (1 + Λ / min a b) * ε₀ * utsMgWeight a b t₁ t₂ z.re) := by
  have hpi := Real.pi_pos
  have hκ : 0 < min a b := lt_min ha hb
  have hκ2 : min a b ≤ 1 / 2 := (min_le_left _ _).trans ha'
  have hK0 := uts_mg_K₀_pos
  have hK1 := uts_mg_K₁_pos
  -- the window
  obtain ⟨W, hW⟩ : ∃ W : Set ℂ, W = {z | t₁ ≤ z.re ∧ z.re ≤ t₂ ∧ |z.im - θc| ≤ Real.pi} :=
    ⟨_, rfl⟩
  have memW {z : ℂ} : z ∈ W ↔ t₁ ≤ z.re ∧ z.re ≤ t₂ ∧ |z.im - θc| ≤ Real.pi := by
    rw [hW]; rfl
  have ballBox : ∀ z ∈ W, ball z 1 ⊆ utsMgBox t₁ t₂ θc := fun z hz => by
    obtain ⟨h1, h2, h3⟩ := memW.mp hz
    exact uts_mg_ball_sub_box h1 h2 h3
  -- the a priori bound
  have apriori : ∀ z ∈ W, utsMgHess u z ≤ 21504 * ε₀ := by
    intro z hz
    have sub := ballBox z hz
    exact uts_mg_hess_le_osc (c := 0) (fun w hw => smooth w (sub hw))
      (fun w hw => minimal w (sub hw)) (fun w hw => (slope w (sub hw)).trans small)
      (fun w hw => by rw [sub_zero]; exact slope w (sub hw))
  have Φlow : ∀ z ∈ W, Real.exp (-a * (t₂ - t₁)) ≤ utsMgWeight a b t₁ t₂ z.re := by
    intro z hz
    have h2 := (memW.mp hz).2.1
    have k : -a * (t₂ - t₁) ≤ -a * (z.re - t₁) := by
      have := mul_le_mul_of_nonneg_left (show z.re - t₁ ≤ t₂ - t₁ by linarith) ha.le
      linarith
    exact (Real.exp_le_exp.mpr k).trans (uts_mg_exp_le_weight a b t₁ t₂ z.re)
  -- the bootstrap quantity `𝔥 = sup H/Φ`
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = (fun z => utsMgHess u z / utsMgWeight a b t₁ t₂ z.re) '' W :=
    ⟨_, rfl⟩
  have Sbdd : BddAbove S := by
    refine ⟨21504 * ε₀ / Real.exp (-a * (t₂ - t₁)), ?_⟩
    rw [hS]
    rintro _ ⟨z, hz, rfl⟩
    exact div_le_div₀ (by positivity) (apriori z hz) (Real.exp_pos _) (Φlow z hz)
  have mem0 : ((t₁ : ℂ) + θc * I) ∈ W := by
    rw [memW, uts_mg_rect_re, uts_mg_rect_im, sub_self, abs_zero]
    exact ⟨le_rfl, by linarith, hpi.le⟩
  have Sne : S.Nonempty := ⟨_, by rw [hS]; exact ⟨_, mem0, rfl⟩⟩
  obtain ⟨𝔥, h𝔥def⟩ : ∃ 𝔥 : ℝ, 𝔥 = sSup S := ⟨_, rfl⟩
  have elem : ∀ z ∈ W, utsMgHess u z / utsMgWeight a b t₁ t₂ z.re ≤ 𝔥 := fun z hz => by
    rw [h𝔥def]; exact le_csSup Sbdd (by rw [hS]; exact ⟨z, hz, rfl⟩)
  have h𝔥 : 0 ≤ 𝔥 :=
    (div_nonneg (norm_nonneg _) (uts_mg_weight_pos _ _ _ _ _).le).trans (elem _ mem0)
  have hess : ∀ z ∈ W, utsMgHess u z ≤ 𝔥 * utsMgWeight a b t₁ t₂ z.re := fun z hz => by
    have := elem z hz
    rwa [div_le_iff₀ (uts_mg_weight_pos _ _ _ _ _)] at this
  -- the circle bound
  obtain ⟨tm, htm, hmin⟩ := uts_mg_weight_min a b (by linarith : t₁ ≤ t₂)
  obtain ⟨V, hV, circle⟩ := uts_mg_circle_bound (𝔥 := 𝔥) ha ha' hb hb' hε hΛ h𝔥 smooth minimal
    slope
    (fun t ht => by
      have j := jump ((t : ℂ) + ((θc - Real.pi : ℝ) : ℂ) * I) (by rw [uts_mg_rect_re]; exact ht.1)
        (by rw [uts_mg_rect_re]; exact ht.2) (by rw [uts_mg_rect_im, sub_self, abs_zero]; norm_num)
      rw [uts_mg_rect_re] at j
      exact j)
    (fun t ht θ hθ => by
      have h := hess ((t : ℂ) + θ * I) (by
        rw [memW, uts_mg_rect_re, uts_mg_rect_im]
        exact ⟨ht.1, ht.2, abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩⟩)
      rwa [uts_mg_rect_re] at h)
    htm hmin
  obtain ⟨Sβ, hSβ⟩ : ∃ Sβ : ℝ,
      Sβ = (4 * ε₀ + 3 * (Λ * ε₀ / Real.pi + 2 * (ε₀ ^ 2 * 𝔥)) / min a b) ^ 2 +
        4 * Real.pi * (4 * ε₀ + 3 * (Λ * ε₀ / Real.pi + 2 * (ε₀ ^ 2 * 𝔥)) / min a b) * 𝔥 :=
    ⟨_, rfl⟩
  rw [← hSβ] at circle
  have hSβ0 : 0 ≤ Sβ := by rw [hSβ]; positivity
  -- Steps 1 and 4 for every window point
  have each : ∀ z ∈ W, (utsMgHess u z / utsMgWeight a b t₁ t₂ z.re) ^ 2 ≤
      utsMgK₀ * ε₀ ^ 2 + utsMgK₁ * (Sβ + 4 * Λ ^ 2 * ε₀ ^ 2) := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := memW.mp hz
    have hR1 : 0 ≤ utsMgK₁ * (Sβ + 4 * Λ ^ 2 * ε₀ ^ 2) := by positivity
    have hR0 : 0 ≤ utsMgK₀ * ε₀ ^ 2 := by positivity
    by_cases hin : t₁ + 2 ≤ z.re ∧ z.re ≤ t₂ - 2
    · have s4 := uts_mg_step_four ha ha' hb hb' hSβ0 small smooth minimal slope jump circle
        hin.1 hin.2 h3
      linarith
    · have near : z.re < t₁ + 2 ∨ t₂ - 2 < z.re := by
        rcases not_and_or.mp hin with h | h
        · exact Or.inl (not_le.mp h)
        · exact Or.inr (not_le.mp h)
      have hΦ := uts_mg_weight_pos a b t₁ t₂ z.re
      have lowΦ := uts_mg_weight_boundary (t₁ := t₁) (t₂ := t₂) ha.le ha' hb.le hb' near
      have eΦ : 1 ≤ Real.exp 1 * utsMgWeight a b t₁ t₂ z.re := by
        have := mul_le_mul_of_nonneg_left lowΦ (Real.exp_pos 1).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      have q : utsMgHess u z / utsMgWeight a b t₁ t₂ z.re ≤ Real.exp 1 * 21504 * ε₀ := by
        rw [div_le_iff₀ hΦ]
        have hA := apriori z hz
        have : 21504 * ε₀ * 1 ≤ 21504 * ε₀ * (Real.exp 1 * utsMgWeight a b t₁ t₂ z.re) :=
          mul_le_mul_of_nonneg_left eΦ (by positivity)
        linarith
      have q2 : (utsMgHess u z / utsMgWeight a b t₁ t₂ z.re) ^ 2 ≤ (Real.exp 1 * 21504 * ε₀) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hΦ.le) q 2
      have e : (Real.exp 1 * 21504 * ε₀) ^ 2 = utsMgK₀ * ε₀ ^ 2 := by unfold utsMgK₀; ring
      linarith
  -- the squared sup bound
  have hR : 0 ≤ utsMgK₀ * ε₀ ^ 2 + utsMgK₁ * (Sβ + 4 * Λ ^ 2 * ε₀ ^ 2) := by positivity
  have sup : 𝔥 ≤ Real.sqrt (utsMgK₀ * ε₀ ^ 2 + utsMgK₁ * (Sβ + 4 * Λ ^ 2 * ε₀ ^ 2)) := by
    rw [h𝔥def]
    apply csSup_le Sne
    rw [hS]
    rintro _ ⟨z, hz, rfl⟩
    exact Real.le_sqrt_of_sq_le (each z hz)
  have sq𝔥 := pow_le_pow_left₀ h𝔥 sup 2
  rw [Real.sq_sqrt hR, hSβ] at sq𝔥
  -- absorption
  have hb𝔥 := uts_mg_absorb h𝔥 hε hΛ hκ hκ2 tiny sq𝔥
  have hsl := uts_mg_slope_absorb h𝔥 hε hΛ hκ tiny hb𝔥
  rw [← hSβ] at hsl
  have hX : 0 ≤ 1 + Λ / min a b := by have := div_nonneg hΛ hκ.le; linarith
  have hCs := uts_mg_slope_constant_ge
  have hCh := uts_mg_hess_constant_pos
  refine ⟨V, hV, ?_, ?_⟩
  · intro z h1 h2 h3
    have hΦ := uts_mg_weight_pos a b t₁ t₂ z.re
    calc utsMgHess u z ≤ 𝔥 * utsMgWeight a b t₁ t₂ z.re := hess z (memW.mpr ⟨h1, h2, h3⟩)
      _ ≤ utsMgHessConstant * (1 + Λ / min a b) * ε₀ * utsMgWeight a b t₁ t₂ z.re :=
          mul_le_mul_of_nonneg_right hb𝔥 hΦ.le
      _ ≤ utsMgConstant * (1 + Λ / min a b) * ε₀ * utsMgWeight a b t₁ t₂ z.re := by
          apply mul_le_mul_of_nonneg_right _ hΦ.le
          apply mul_le_mul_of_nonneg_right _ hε.le
          apply mul_le_mul_of_nonneg_right _ hX
          unfold utsMgConstant; linarith
  · intro z h1 h2 h3
    have hΦ := uts_mg_weight_pos a b t₁ t₂ z.re
    have c := circle z.re ⟨h1, h2⟩ z.im ⟨by linarith [(abs_le.mp h3).1],
      by linarith [(abs_le.mp h3).2]⟩
    rw [re_add_im] at c
    have c2 : ‖utsMgSlope u z - V‖ ^ 2 ≤
        (utsMgWeight a b t₁ t₂ z.re * (utsMgSlopeConstant * (1 + Λ / min a b) * ε₀)) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsl (sq_nonneg (utsMgWeight a b t₁ t₂ z.re))
      rw [mul_pow]
      linarith
    have c3 : ‖utsMgSlope u z - V‖ ≤
        utsMgWeight a b t₁ t₂ z.re * (utsMgSlopeConstant * (1 + Λ / min a b) * ε₀) :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp c2
    have c4 : utsMgHess u z ≤
        utsMgHessConstant * (1 + Λ / min a b) * ε₀ * utsMgWeight a b t₁ t₂ z.re :=
      (hess z (memW.mpr ⟨by linarith, by linarith, h3⟩)).trans
        (mul_le_mul_of_nonneg_right hb𝔥 hΦ.le)
    have e : utsMgConstant * (1 + Λ / min a b) * ε₀ * utsMgWeight a b t₁ t₂ z.re =
        utsMgWeight a b t₁ t₂ z.re * (utsMgSlopeConstant * (1 + Λ / min a b) * ε₀) +
          utsMgHessConstant * (1 + Λ / min a b) * ε₀ * utsMgWeight a b t₁ t₂ z.re := by
      unfold utsMgConstant; ring
    rw [e]
    linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.uts_mg_weight_ratio
#print axioms TwoAxisHelicoid.uts_mg_weight_sq_ratio
#print axioms TwoAxisHelicoid.uts_mg_weight_boundary
#print axioms TwoAxisHelicoid.uts_mg_disk_bound
#print axioms TwoAxisHelicoid.uts_mg_step_four
#print axioms TwoAxisHelicoid.uts_mg_uniform
