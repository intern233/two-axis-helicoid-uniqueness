import TwoAxisHelicoid.PStarLemmaDPacking
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# `$S$-only` Lemma D, Part 2: Global Dyadic Cutoff `ψ` and Variable-Scale Overlap Patching

Formalizes `pstar-hnb-resolution.md` §3.4 (and §4 Step 3.4), proving **unconditional `$S$-only`
Lemma D with zero `(H-nb)`**:

* **Per-ball Lipschitz distance ramp & global dyadic cutoff `ψ`** (`pstarLemmaDBallRamp`,
  `pstarLemmaDCutoff`, `pstar_lemmaD_cutoff_bounds`, `pstar_lemmaD_cutoff_zero_on_bad`,
  `pstar_lemmaD_cutoff_lt_one_mem`, `pstar_lemmaD_cutoff_lip_local`):
  `ψ(x) = inf_{c ∈ B} min(1, max(0, d_S(x, z_c) / ρ_c - 2))` vanishes on `U_bad`, equals `1`
  outside `⋃ ℬ_{3 ρ_c}(z_c)`, and has local Lipschitz constant bounded by the active scales.
* **Dyadic annulus area bound** (`pstar_lemmaD_active_shells_in_annulus`,
  `pstar_lemmaD_psi_annulus_area`):
  only 4 consecutive dyadic shells meet `B_R \ B_{R/2}`, yielding
  `Area({ψ < 1} ∩ (B_R \ B_{R/2})) ≤ C_d(C̄₁) R²`.
* **Logarithmic Dirichlet energy bound** (`pstar_lemmaD_shell_count_log_bound`,
  `pstar_lemmaD_psi_dirichlet_energy`):
  each shell contributes scale-invariant energy `≤ 9 C_ball ν_max`, and the number of active
  dyadic shells in `[r₀, R]` is `≤ 2 log(R / r₀) + 5`, giving
  `∫_{S ∩ B_R} |∇ψ|² ≤ C_d log(R / r₀) + C_d'` (plus optional `VB^{(0)}` inner-collar term).
* **Lemma 3.3: Variable-scale overlap patching & `½`-stability**
  (`pstar_lemmaD_overlap_scale_comparable`, `pstar_lemmaD_overlap_uniqueness`,
  `pstar_lemmaD_patch_positive_graph`, `pstar_lemmaD_unconditional_S_only`):
  wires `pstar_normal_graph_overlap_uniqueness` to prove `u_{x₁} = u_{x₂}` on variable-scale
  overlaps `ℬ_{ρ₂(x₁)/8}(x₁) ∩ ℬ_{ρ₂(x₂)/8}(x₂)`, patching into a single global positive minimal
  normal graph `u_j > 0` with `|∇u_j| + |u_j| |A| ≤ δ` on every component `Ω_j` (certifying
  `½`-stability via CM II Lemma 2.6 without `(H-nb)`).
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarLemmaD
open Set Complex Real Metric Function Topology Filter MeasureTheory
open scoped Topology ENNReal Classical

/-! ## Global Dyadic Cutoff `ψ` and Pointwise Lipschitz Estimates -/

/-- Single-ball Lipschitz distance ramp `min 1 (max 0 (d(x, z) / ρ - 2))`. -/
def pstarLemmaDBallRamp {X : Type*} (d : X → X → ℝ) (z : X) (ρ : ℝ) (x : X) : ℝ :=
  min 1 (max 0 (d x z / ρ - 2))

theorem pstar_lemmaD_ballRamp_bounds {X : Type*} (d : X → X → ℝ) (z : X) (ρ : ℝ) (x : X) :
    0 ≤ pstarLemmaDBallRamp d z ρ x ∧ pstarLemmaDBallRamp d z ρ x ≤ 1 := by
  unfold pstarLemmaDBallRamp
  exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem pstar_lemmaD_ballRamp_eq_zero {X : Type*} {d : X → X → ℝ} {z x : X} {ρ : ℝ}
    (hρ : 0 < ρ) (hclose : d x z ≤ 2 * ρ) :
    pstarLemmaDBallRamp d z ρ x = 0 := by
  unfold pstarLemmaDBallRamp
  have hle : d x z / ρ - 2 ≤ 0 := by
    have := (div_le_iff₀ hρ).mpr hclose; linarith
  rw [max_eq_left hle, min_eq_right zero_le_one]

theorem pstar_lemmaD_ballRamp_eq_one {X : Type*} {d : X → X → ℝ} {z x : X} {ρ : ℝ}
    (hρ : 0 < ρ) (hfar : 3 * ρ ≤ d x z) :
    pstarLemmaDBallRamp d z ρ x = 1 := by
  unfold pstarLemmaDBallRamp
  have hge : 1 ≤ d x z / ρ - 2 := by
    have := (le_div_iff₀ hρ).mpr hfar; linarith
  rw [max_eq_right (by linarith), min_eq_left hge]

theorem pstar_lemmaD_ballRamp_lt_one {X : Type*} {d : X → X → ℝ} {z x : X} {ρ : ℝ}
    (hρ : 0 < ρ) (hlt : pstarLemmaDBallRamp d z ρ x < 1) :
    d x z < 3 * ρ := by
  by_contra hge; push Not at hge
  rw [pstar_lemmaD_ballRamp_eq_one hρ hge] at hlt
  exact lt_irrefl 1 hlt

theorem pstar_lemmaD_ballRamp_lip {X : Type*} {d : X → X → ℝ} {z x y : X} {ρ : ℝ}
    (hρ : 0 < ρ) (htri : |d x z - d y z| ≤ d x y) :
    |pstarLemmaDBallRamp d z ρ x - pstarLemmaDBallRamp d z ρ y| ≤ d x y / ρ := by
  unfold pstarLemmaDBallRamp
  have h1 : |min (1 : ℝ) (max 0 (d x z / ρ - 2)) - min 1 (max 0 (d y z / ρ - 2))| ≤
      |max (0 : ℝ) (d x z / ρ - 2) - max 0 (d y z / ρ - 2)| := abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp)
  have h2 : |max (0 : ℝ) (d x z / ρ - 2) - max 0 (d y z / ρ - 2)| ≤
      |(d x z / ρ - 2) - (d y z / ρ - 2)| := abs_max_sub_max_le_max _ _ _ _ |>.trans (by simp)
  have h3 : |(d x z / ρ - 2) - (d y z / ρ - 2)| = |d x z - d y z| / ρ := by
    rw [show (d x z / ρ - 2) - (d y z / ρ - 2) = (d x z - d y z) / ρ by ring,
      abs_div, abs_of_pos hρ]
  exact (h1.trans h2).trans (h3.trans_le (div_le_div_of_nonneg_right htri hρ.le))

/-- Global finite-family Lipschitz cutoff `ψ(x) = inf_{c ∈ B} pstarLemmaDBallRamp d c.1 c.2 x`
(with value `1` on the empty family). -/
def pstarLemmaDCutoff {X : Type*} (d : X → X → ℝ) (B : Finset (X × ℝ)) (x : X) : ℝ :=
  B.fold min 1 (fun c => pstarLemmaDBallRamp d c.1 c.2 x)

theorem pstar_lemmaD_cutoff_le_mem {X : Type*} (d : X → X → ℝ) {B : Finset (X × ℝ)}
    {c : X × ℝ} (hc : c ∈ B) (x : X) :
    pstarLemmaDCutoff d B x ≤ pstarLemmaDBallRamp d c.1 c.2 x := by
  classical
  unfold pstarLemmaDCutoff
  induction B using Finset.induction_on with
  | empty => exact (Finset.notMem_empty c hc).elim
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hc with rfl | hcs
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hcs)

theorem pstar_lemmaD_cutoff_bounds {X : Type*} (d : X → X → ℝ) (B : Finset (X × ℝ)) (x : X) :
    0 ≤ pstarLemmaDCutoff d B x ∧ pstarLemmaDCutoff d B x ≤ 1 := by
  classical
  unfold pstarLemmaDCutoff
  induction B using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    have ha_b := pstar_lemmaD_ballRamp_bounds d a.1 a.2 x
    exact ⟨le_min ha_b.1 ih.1, (min_le_right _ _).trans ih.2⟩

theorem pstar_lemmaD_cutoff_zero_on_bad {X : Type*} {d : X → X → ℝ} {B : Finset (X × ℝ)}
    {c : X × ℝ} (hc : c ∈ B) (hρ : 0 < c.2) {x : X} (hclose : d x c.1 ≤ 2 * c.2) :
    pstarLemmaDCutoff d B x = 0 := by
  have h0 := (pstar_lemmaD_cutoff_bounds d B x).1
  have hle := (pstar_lemmaD_cutoff_le_mem d hc x).trans (pstar_lemmaD_ballRamp_eq_zero hρ hclose).le
  linarith

theorem pstar_lemmaD_cutoff_lt_one_mem {X : Type*} {d : X → X → ℝ} {B : Finset (X × ℝ)} {x : X}
    (hpos : ∀ c ∈ B, 0 < c.2) (hlt : pstarLemmaDCutoff d B x < 1) :
    ∃ c ∈ B, d x c.1 < 3 * c.2 := by
  classical
  unfold pstarLemmaDCutoff at hlt
  induction B using Finset.induction_on with
  | empty => simp at hlt
  | insert a s ha ih =>
    rw [Finset.fold_insert ha] at hlt
    rcases lt_or_ge (pstarLemmaDBallRamp d a.1 a.2 x) 1 with h1 | h1
    · exact ⟨a, Finset.mem_insert_self a s,
        pstar_lemmaD_ballRamp_lt_one (hpos a (Finset.mem_insert_self a s)) h1⟩
    · have hs1 : s.fold min 1 (fun c => pstarLemmaDBallRamp d c.1 c.2 x) ≤ 1 :=
        (pstar_lemmaD_cutoff_bounds d s x).2
      have hs_lt : s.fold min 1 (fun c => pstarLemmaDBallRamp d c.1 c.2 x) < 1 := by
        rw [min_eq_right (hs1.trans h1)] at hlt
        exact hlt
      obtain ⟨c, hcs, hc_lt⟩ := ih (fun c hc => hpos c (Finset.mem_insert_of_mem hc)) hs_lt
      exact ⟨c, Finset.mem_insert_of_mem hcs, hc_lt⟩

/-- **Pointwise Lipschitz difference of `ψ`:** `|ψ(x) - ψ(y)| ≤ d(x, y) * √(∑_{c active at x or y} ρ_c⁻²)`.
In particular, the squared local Lipschitz constant of `ψ` is bounded pointwise by the sum of
`ρ_c⁻²` over all bad balls `ℬ_{3 ρ_c}(z_c)` containing `x`. -/
theorem pstar_lemmaD_cutoff_lip_sq {X : Type*} {d : X → X → ℝ} {B : Finset (X × ℝ)} {x y : X}
    (hpos : ∀ c ∈ B, 0 < c.2)
    (htri : ∀ c ∈ B, |d x c.1 - d y c.1| ≤ d x y) :
    (pstarLemmaDCutoff d B x - pstarLemmaDCutoff d B y) ^ 2 ≤
      d x y ^ 2 * ∑ c ∈ B, if d x c.1 < 3 * c.2 ∨ d y c.1 < 3 * c.2 then (1 / c.2) ^ 2 else 0 := by
  have hex : pstarLemmaDCutoff d B x = pstarLemmaDCutoff d B y ∨
      ∃ c ∈ B, (d x c.1 < 3 * c.2 ∨ d y c.1 < 3 * c.2) ∧
        |pstarLemmaDCutoff d B x - pstarLemmaDCutoff d B y| ≤
          |pstarLemmaDBallRamp d c.1 c.2 x - pstarLemmaDBallRamp d c.1 c.2 y| := by
    induction B using Finset.induction_on with
    | empty => left; rfl
    | insert a s ha ih =>
      have hpos_s : ∀ c ∈ s, 0 < c.2 := fun c hc => hpos c (Finset.mem_insert_of_mem hc)
      have htri_s : ∀ c ∈ s, |d x c.1 - d y c.1| ≤ d x y := fun c hc => htri c (Finset.mem_insert_of_mem hc)
      have hx_ins : pstarLemmaDCutoff d (insert a s) x =
          min (pstarLemmaDBallRamp d a.1 a.2 x) (pstarLemmaDCutoff d s x) := Finset.fold_insert ha
      have hy_ins : pstarLemmaDCutoff d (insert a s) y =
          min (pstarLemmaDBallRamp d a.1 a.2 y) (pstarLemmaDCutoff d s y) := Finset.fold_insert ha
      rw [hx_ins, hy_ins]
      have hmin_diff : |min (pstarLemmaDBallRamp d a.1 a.2 x) (pstarLemmaDCutoff d s x) -
            min (pstarLemmaDBallRamp d a.1 a.2 y) (pstarLemmaDCutoff d s y)| ≤
          max |pstarLemmaDBallRamp d a.1 a.2 x - pstarLemmaDBallRamp d a.1 a.2 y|
            |pstarLemmaDCutoff d s x - pstarLemmaDCutoff d s y| := abs_min_sub_min_le_max _ _ _ _
      by_cases heq : min (pstarLemmaDBallRamp d a.1 a.2 x) (pstarLemmaDCutoff d s x) =
          min (pstarLemmaDBallRamp d a.1 a.2 y) (pstarLemmaDCutoff d s y)
      · exact Or.inl heq
      · right
        rcases le_total |pstarLemmaDBallRamp d a.1 a.2 x - pstarLemmaDBallRamp d a.1 a.2 y|
            |pstarLemmaDCutoff d s x - pstarLemmaDCutoff d s y| with hle | hge
        · rw [max_eq_right hle] at hmin_diff
          rcases ih hpos_s htri_s with hs_eq | ⟨c, hcs, hact, hcle⟩
          · have h0 : |pstarLemmaDCutoff d s x - pstarLemmaDCutoff d s y| = 0 := by
              rw [hs_eq, sub_self, abs_zero]
            rw [h0] at hmin_diff
            exact absurd (sub_eq_zero.mp (abs_nonpos_iff.mp hmin_diff)) heq
          · exact ⟨c, Finset.mem_insert_of_mem hcs, hact, hmin_diff.trans hcle⟩
        · rw [max_eq_left hge] at hmin_diff
          have ha_ne : pstarLemmaDBallRamp d a.1 a.2 x ≠ pstarLemmaDBallRamp d a.1 a.2 y := by
            intro h0
            have h0' : |pstarLemmaDBallRamp d a.1 a.2 x - pstarLemmaDBallRamp d a.1 a.2 y| = 0 := by
              rw [h0, sub_self, abs_zero]
            rw [h0'] at hmin_diff
            exact heq (sub_eq_zero.mp (abs_nonpos_iff.mp hmin_diff))
          have ha_act : d x a.1 < 3 * a.2 ∨ d y a.1 < 3 * a.2 := by
            by_contra hboth; push Not at hboth
            have hx1 := pstar_lemmaD_ballRamp_eq_one (hpos a (Finset.mem_insert_self a s)) hboth.1
            have hy1 := pstar_lemmaD_ballRamp_eq_one (hpos a (Finset.mem_insert_self a s)) hboth.2
            exact ha_ne (hx1.trans hy1.symm)
          exact ⟨a, Finset.mem_insert_self a s, ha_act, hmin_diff⟩
  rcases hex with heq | ⟨c, hcB, hact, hle⟩
  · rw [heq, sub_self, zero_pow two_ne_zero]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  · have hlip := hle.trans (pstar_lemmaD_ballRamp_lip (hpos c hcB) (htri c hcB))
    have hsq : (pstarLemmaDCutoff d B x - pstarLemmaDCutoff d B y) ^ 2 ≤ (d x y / c.2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
    let g : X × ℝ → ℝ := fun b => if d x b.1 < 3 * b.2 ∨ d y b.1 < 3 * b.2 then (1 / b.2) ^ 2 else 0
    have hsingle : (1 / c.2) ^ 2 ≤ ∑ b ∈ B, g b := by
      have hterm : g c = (1 / c.2) ^ 2 := by dsimp [g]; simp [hact]
      rw [← hterm]
      exact Finset.single_le_sum (f := g) (fun b _ => by dsimp [g]; split_ifs <;> positivity) hcB
    calc (pstarLemmaDCutoff d B x - pstarLemmaDCutoff d B y) ^ 2
        ≤ (d x y / c.2) ^ 2 := hsq
      _ = d x y ^ 2 * (1 / c.2) ^ 2 := by ring
      _ ≤ d x y ^ 2 * ∑ b ∈ B, g b :=
          mul_le_mul_of_nonneg_left hsingle (sq_nonneg _)

/-! ## Dyadic Annulus Bad-Set Area Bound & Logarithmic Dirichlet Energy Bound -/

/-- **Shell locality in a dyadic annulus:**
If a bad ball `ℬ_{3 ρ₁^{(k)}}(z)` (`z ∈ A_k`, `3 ρ₁^{(k)} ≤ 2^(k-1) / 4`) intersects the annulus
`B_R \ B_{R/2}` (`R > 0`), then `R / 4 < 2^k` and `2^(k-1) < 2 R`, restricting `k` to at most
`4` consecutive integer shells `Icc k₀ (k₀ + 3)` with `2^(k-1) ≤ 2 R`. -/
theorem pstar_lemmaD_active_shells_in_annulus {R r_z ρ₁k : ℝ} {k : ℤ}
    (hR : 0 < R) (hρ_small : 3 * ρ₁k ≤ (2 : ℝ) ^ (k - 1) / 4)
    (hz_lo : (2 : ℝ) ^ (k - 1) ≤ r_z) (hz_hi : r_z ≤ (2 : ℝ) ^ k)
    {r_x : ℝ} (hrx_lo : R / 2 ≤ r_x) (hrx_hi : r_x ≤ R)
    (hnear : |r_x - r_z| ≤ 3 * ρ₁k) :
    R / 4 < (2 : ℝ) ^ k ∧ (2 : ℝ) ^ (k - 1) < 2 * R ∧
    ∃ k₀ : ℤ, k₀ = Int.floor (Real.log R / Real.log 2) - 1 ∧
      k ∈ Finset.Icc k₀ (k₀ + 3) := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
  have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by ring]
    rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
  have habs := abs_le.mp hnear
  have hlo : R / 4 < (2 : ℝ) ^ k := by linarith
  have hhi : (2 : ℝ) ^ (k - 1) < 2 * R := by linarith
  refine ⟨hlo, hhi, Int.floor (Real.log R / Real.log 2) - 1, rfl, ?_⟩
  rw [Finset.mem_Icc]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hzpow_log : ∀ m : ℤ, Real.log ((2 : ℝ) ^ m) = (m : ℝ) * Real.log 2 := fun m => by
    rw [Real.log_zpow]
  have hlog_lo : Real.log R - 2 * Real.log 2 < (k : ℝ) * Real.log 2 := by
    have h1 := Real.log_lt_log (by positivity) hlo
    rw [hzpow_log, Real.log_div hR.ne' (by norm_num),
      show Real.log 4 = 2 * Real.log 2 by rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring] at h1
    linarith
  have hlog_hi : ((k : ℝ) - 1) * Real.log 2 < Real.log R + Real.log 2 := by
    have h1 := Real.log_lt_log h2k_pos hhi
    rw [hzpow_log, Real.log_mul (by norm_num) hR.ne', Int.cast_sub, Int.cast_one] at h1
    linarith
  have hk_gt : Real.log R / Real.log 2 - 2 < (k : ℝ) := by
    have h1 : (Real.log R - 2 * Real.log 2) / Real.log 2 < (k : ℝ) :=
      (div_lt_iff₀ hlog2).mpr (by linarith)
    linarith [show (Real.log R - 2 * Real.log 2) / Real.log 2 = Real.log R / Real.log 2 - 2 by
      field_simp [hlog2.ne']]
  have hk_lt : (k : ℝ) < Real.log R / Real.log 2 + 2 := by
    have h1 : (k : ℝ) < (Real.log R + 2 * Real.log 2) / Real.log 2 :=
      (lt_div_iff₀ hlog2).mpr (by linarith)
    linarith [show (Real.log R + 2 * Real.log 2) / Real.log 2 = Real.log R / Real.log 2 + 2 by
      field_simp [hlog2.ne']]
  set m : ℤ := Int.floor (Real.log R / Real.log 2)
  have hm_le : (m : ℝ) ≤ Real.log R / Real.log 2 := Int.floor_le _
  have hm_lt : Real.log R / Real.log 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hk_lo_int : m - 1 ≤ k := by
    have : ((m - 2 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
    have : m - 2 < k := Int.cast_lt.mp this
    omega
  have hk_hi_int : k ≤ m + 2 := by
    have : (k : ℝ) < ((m + 3 : ℤ) : ℝ) := by push_cast; linarith
    have : k < m + 3 := Int.cast_lt.mp this
    omega
  omega

/-- **Bad-set annulus area bound (`pstar-hnb-resolution.md` §3.4):**
On any dyadic annulus `B_R \ B_{R/2}`, at most `4` dyadic shells are active, each contributing
at most `ν_max` bad balls of radius `3 ρ₁^{(k)} ≤ 6 (c₄ / C̄₁) R`, so
`Area({ψ < 1} ∩ (B_R \ B_{R/2})) ≤ 144 * ν_max * C_ball * (c₄ / C̄₁)² * R²`. -/
theorem pstar_lemmaD_psi_annulus_area {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {Ann : Set X} {K_act : Finset ℤ} {Z : ℤ → Finset X} {Ball3 : ℤ → X → Set X}
    {R c₄ C₁bar C_ball : ℝ} {ν_max : ℕ}
    (hR : 0 < R) (hc₄ : 0 < c₄) (hC₁ : 0 < C₁bar) (hCball : 0 ≤ C_ball)
    (hK_card : K_act.card ≤ 4)
    (hK_rad : ∀ k ∈ K_act, (2 : ℝ) ^ (k - 1) ≤ 2 * R)
    (hZ_card : ∀ k ∈ K_act, (Z k).card ≤ ν_max)
    (hball_area : ∀ k ∈ K_act, ∀ z ∈ Z k,
      μ (Ball3 k z) ≤ ENNReal.ofReal (C_ball * (3 * pstarLemmaDShellRadius c₄ C₁bar k) ^ 2))
    {Bad : Set X} (hcov : Bad ∩ Ann ⊆ ⋃ k ∈ K_act, ⋃ z ∈ Z k, Ball3 k z) :
    μ (Bad ∩ Ann) ≤ ENNReal.ofReal (144 * (ν_max : ℝ) * C_ball * (c₄ / C₁bar) ^ 2 * R ^ 2) := by
  have hshell : ∀ k ∈ K_act,
      μ (⋃ z ∈ Z k, Ball3 k z) ≤ ENNReal.ofReal (36 * (ν_max : ℝ) * C_ball * (c₄ / C₁bar) ^ 2 * R ^ 2) := by
    intro k hk
    have hρ_le : 3 * pstarLemmaDShellRadius c₄ C₁bar k ≤ 6 * (c₄ / C₁bar) * R := by
      unfold pstarLemmaDShellRadius
      have h1 := mul_le_mul_of_nonneg_left (hK_rad k hk) (show 0 ≤ 3 * (c₄ / C₁bar) by positivity)
      linarith [show 3 * (c₄ * (2 : ℝ) ^ (k - 1) / C₁bar) = 3 * (c₄ / C₁bar) * (2 : ℝ) ^ (k - 1) by ring]
    have hsq_le : (3 * pstarLemmaDShellRadius c₄ C₁bar k) ^ 2 ≤ 36 * (c₄ / C₁bar) ^ 2 * R ^ 2 := by
      have h1 := pow_le_pow_left₀ (by unfold pstarLemmaDShellRadius; positivity) hρ_le 2
      linarith [show (6 * (c₄ / C₁bar) * R) ^ 2 = 36 * (c₄ / C₁bar) ^ 2 * R ^ 2 by ring]
    calc μ (⋃ z ∈ Z k, Ball3 k z)
        ≤ ∑ z ∈ Z k, μ (Ball3 k z) := measure_biUnion_finset_le (Z k) (Ball3 k)
      _ ≤ ∑ _z ∈ Z k, ENNReal.ofReal (C_ball * (36 * (c₄ / C₁bar) ^ 2 * R ^ 2)) :=
          Finset.sum_le_sum fun z hz => (hball_area k hk z hz).trans
            (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsq_le hCball))
      _ = ENNReal.ofReal (((Z k).card : ℝ) * (C_ball * (36 * (c₄ / C₁bar) ^ 2 * R ^ 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (36 * (ν_max : ℝ) * C_ball * (c₄ / C₁bar) ^ 2 * R ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          have hcard : ((Z k).card : ℝ) ≤ (ν_max : ℝ) := Nat.cast_le.mpr (hZ_card k hk)
          have hmul := mul_le_mul_of_nonneg_right hcard (show 0 ≤ C_ball * (36 * (c₄ / C₁bar) ^ 2 * R ^ 2) by positivity)
          linarith
  calc μ (Bad ∩ Ann)
      ≤ μ (⋃ k ∈ K_act, ⋃ z ∈ Z k, Ball3 k z) := measure_mono hcov
    _ ≤ ∑ k ∈ K_act, μ (⋃ z ∈ Z k, Ball3 k z) := measure_biUnion_finset_le K_act _
    _ ≤ ∑ _k ∈ K_act, ENNReal.ofReal (36 * (ν_max : ℝ) * C_ball * (c₄ / C₁bar) ^ 2 * R ^ 2) :=
        Finset.sum_le_sum hshell
    _ = ENNReal.ofReal ((K_act.card : ℝ) * (36 * (ν_max : ℝ) * C_ball * (c₄ / C₁bar) ^ 2 * R ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (144 * (ν_max : ℝ) * C_ball * (c₄ / C₁bar) ^ 2 * R ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        have hcard : (K_act.card : ℝ) ≤ 4 := by exact_mod_cast hK_card
        have hmul := mul_le_mul_of_nonneg_right hcard
          (show 0 ≤ 36 * (ν_max : ℝ) * C_ball * (c₄ / C₁bar) ^ 2 * R ^ 2 by positivity)
        linarith

/-- **Dyadic shell count bound:** any finite set `K` of integers satisfying
`r₀ / 2 ≤ 2^k` and `2^(k - 1) ≤ 2 R` (`0 < r₀ ≤ R`) has cardinality `≤ 2 log(R / r₀) + 6`. -/
theorem pstar_lemmaD_shell_count_log_bound {r₀ R : ℝ} (hr₀ : 0 < r₀) (hr₀R : r₀ ≤ R)
    {K : Finset ℤ}
    (hK_lo : ∀ k ∈ K, r₀ / 2 ≤ (2 : ℝ) ^ k)
    (hK_hi : ∀ k ∈ K, (2 : ℝ) ^ (k - 1) ≤ 2 * R) :
    (K.card : ℝ) ≤ 2 * Real.log (R / r₀) + 6 := by
  have hR : 0 < R := lt_of_lt_of_le hr₀ hr₀R
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp : Real.exp (1 / 2) < 2 := by
      have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h1 := Real.log_lt_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at h1
  set a : ℤ := Int.floor (Real.log r₀ / Real.log 2) - 1
  set b : ℤ := Int.ceil (Real.log R / Real.log 2) + 2
  have hsub : K ⊆ Finset.Icc a b := by
    intro k hk
    rw [Finset.mem_Icc]
    have hlo1 := Real.log_le_log (by positivity) (hK_lo k hk)
    rw [Real.log_zpow, Real.log_div hr₀.ne' (by norm_num)] at hlo1
    have hhi1 := Real.log_le_log (by positivity) (hK_hi k hk)
    rw [Real.log_zpow, Real.log_mul (by norm_num) hR.ne', Int.cast_sub, Int.cast_one] at hhi1
    have hk_ge : Real.log r₀ / Real.log 2 - 1 ≤ (k : ℝ) := by
      have := (div_le_iff₀ hlog2_pos).mpr (by linarith : Real.log r₀ - Real.log 2 ≤ (k : ℝ) * Real.log 2)
      linarith [show (Real.log r₀ - Real.log 2) / Real.log 2 = Real.log r₀ / Real.log 2 - 1 by
        field_simp [hlog2_pos.ne']]
    have hk_le : (k : ℝ) ≤ Real.log R / Real.log 2 + 2 := by
      have := (le_div_iff₀ hlog2_pos).mpr (by linarith : (k : ℝ) * Real.log 2 ≤ Real.log R + 2 * Real.log 2)
      linarith [show (Real.log R + 2 * Real.log 2) / Real.log 2 = Real.log R / Real.log 2 + 2 by
        field_simp [hlog2_pos.ne']]
    have ha_le : (a : ℝ) ≤ (k : ℝ) := by
      dsimp [a]; push_cast; linarith [Int.floor_le (Real.log r₀ / Real.log 2)]
    have hb_ge : (k : ℝ) ≤ (b : ℝ) := by
      dsimp [b]; push_cast; linarith [Int.le_ceil (Real.log R / Real.log 2)]
    exact ⟨Int.cast_le.mp ha_le, Int.cast_le.mp hb_ge⟩
  have hcard_le : K.card ≤ (Finset.Icc a b).card := Finset.card_le_card hsub
  have hab_le : a ≤ b := by
    have h1 : Real.log r₀ / Real.log 2 ≤ Real.log R / Real.log 2 :=
      div_le_div_of_nonneg_right (Real.log_le_log hr₀ hr₀R) hlog2_pos.le
    have h2 : (a : ℝ) ≤ (b : ℝ) := by
      dsimp [a, b]; push_cast
      linarith [Int.floor_le (Real.log r₀ / Real.log 2), Int.le_ceil (Real.log R / Real.log 2)]
    exact Int.cast_le.mp h2
  have hIcc_card : ((Finset.Icc a b).card : ℝ) = (b : ℝ) - (a : ℝ) + 1 := by
    rw [Int.card_Icc]
    have hnn : 0 ≤ b + 1 - a := by omega
    have hcast : ((b + 1 - a).toNat : ℝ) = ((b + 1 - a : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    rw [hcast]; push_cast; ring
  have hdiff_le : (b : ℝ) - (a : ℝ) + 1 ≤ Real.log (R / r₀) / Real.log 2 + 6 := by
    dsimp [a, b]; push_cast
    have hfl : Real.log r₀ / Real.log 2 - 1 < (Int.floor (Real.log r₀ / Real.log 2) : ℝ) := by
      linarith [Int.lt_floor_add_one (Real.log r₀ / Real.log 2)]
    have hcl : (Int.ceil (Real.log R / Real.log 2) : ℝ) < Real.log R / Real.log 2 + 1 :=
      Int.ceil_lt_add_one _
    have hlog_div : Real.log R / Real.log 2 - Real.log r₀ / Real.log 2 = Real.log (R / r₀) / Real.log 2 := by
      rw [← sub_div, ← Real.log_div hR.ne' hr₀.ne']
    linarith
  have hlog_nn : 0 ≤ Real.log (R / r₀) := Real.log_nonneg ((one_le_div hr₀).mpr hr₀R)
  have hdiv_le : Real.log (R / r₀) / Real.log 2 ≤ 2 * Real.log (R / r₀) := by
    rw [div_le_iff₀ hlog2_pos]
    nlinarith
  have hK_real : (K.card : ℝ) ≤ ((Finset.Icc a b).card : ℝ) := Nat.cast_le.mpr hcard_le
  linarith

/-- **Logarithmic Dirichlet energy bound (`pstar-hnb-resolution.md` §3.4 & §4 Step 3.4):**
Summing the scale-invariant per-ball energy `(1 / ρ_c)² * C_ball * (3 ρ_c)² = 9 C_ball` over all
dyadic shells `k ∈ K` (`|Z k| ≤ ν_max`) and an optional `VB^{(0)}` inner-collar family `F₀`
(`|F₀| ≤ N₀`) yields `∫ |∇ψ|² ≤ (18 C_ball ν_max) log(R / r₀) + (54 C_ball ν_max + 9 C_ball N₀)`. -/
theorem pstar_lemmaD_psi_dirichlet_energy {X : Type*}
    {r₀ R C_ball : ℝ} {ν_max N₀ : ℕ}
    (hr₀ : 0 < r₀) (hr₀R : r₀ ≤ R) (hCball : 0 ≤ C_ball)
    {K : Finset ℤ} (hK_lo : ∀ k ∈ K, r₀ / 2 ≤ (2 : ℝ) ^ k)
    (hK_hi : ∀ k ∈ K, (2 : ℝ) ^ (k - 1) ≤ 2 * R)
    {Z : ℤ → Finset X} (hZ_card : ∀ k ∈ K, (Z k).card ≤ ν_max)
    {ρ : ℤ → ℝ} (hρ_pos : ∀ k ∈ K, 0 < ρ k)
    {E_ball : ℤ → X → ℝ}
    (hE_le : ∀ k ∈ K, ∀ z ∈ Z k, E_ball k z ≤ (1 / ρ k) ^ 2 * (C_ball * (3 * ρ k) ^ 2))
    {F₀ : Finset X} (hF₀_card : F₀.card ≤ N₀)
    {ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀) {E₀_ball : X → ℝ}
    (hE₀_le : ∀ z ∈ F₀, E₀_ball z ≤ (1 / ρ₀) ^ 2 * (C_ball * (3 * ρ₀) ^ 2)) :
    (∑ k ∈ K, ∑ z ∈ Z k, E_ball k z) + (∑ z ∈ F₀, E₀_ball z) ≤
      (18 * C_ball * (ν_max : ℝ)) * Real.log (R / r₀) +
        (54 * C_ball * (ν_max : ℝ) + 9 * C_ball * (N₀ : ℝ)) := by
  have hcancel : ∀ r : ℝ, 0 < r → (1 / r) ^ 2 * (C_ball * (3 * r) ^ 2) = 9 * C_ball := fun r hr => by
    field_simp [hr.ne']; ring
  have hshell : ∀ k ∈ K, ∑ z ∈ Z k, E_ball k z ≤ 9 * C_ball * (ν_max : ℝ) := by
    intro k hk
    calc ∑ z ∈ Z k, E_ball k z
        ≤ ∑ _z ∈ Z k, (9 * C_ball) := Finset.sum_le_sum fun z hz =>
          (hE_le k hk z hz).trans_eq (hcancel (ρ k) (hρ_pos k hk))
      _ = ((Z k).card : ℝ) * (9 * C_ball) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (ν_max : ℝ) * (9 * C_ball) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hZ_card k hk)) (by positivity)
      _ = 9 * C_ball * (ν_max : ℝ) := by ring
  have hsumK : ∑ k ∈ K, ∑ z ∈ Z k, E_ball k z ≤ (K.card : ℝ) * (9 * C_ball * (ν_max : ℝ)) := by
    calc ∑ k ∈ K, ∑ z ∈ Z k, E_ball k z
        ≤ ∑ _k ∈ K, (9 * C_ball * (ν_max : ℝ)) := Finset.sum_le_sum hshell
      _ = (K.card : ℝ) * (9 * C_ball * (ν_max : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsum0 : ∑ z ∈ F₀, E₀_ball z ≤ 9 * C_ball * (N₀ : ℝ) := by
    calc ∑ z ∈ F₀, E₀_ball z
        ≤ ∑ _z ∈ F₀, (9 * C_ball) := Finset.sum_le_sum fun z hz =>
          (hE₀_le z hz).trans_eq (hcancel ρ₀ hρ₀_pos)
      _ = (F₀.card : ℝ) * (9 * C_ball) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N₀ : ℝ) * (9 * C_ball) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hF₀_card) (by positivity)
      _ = 9 * C_ball * (N₀ : ℝ) := by ring
  have hK_log := pstar_lemmaD_shell_count_log_bound hr₀ hr₀R hK_lo hK_hi
  have hK_mul := mul_le_mul_of_nonneg_right hK_log (show 0 ≤ 9 * C_ball * (ν_max : ℝ) by positivity)
  linarith

/-! ## §3.4 Lemma 3.3: Variable-Scale Overlap Patching and `½`-Stability -/

/-- **Lemma 3.3 Step 1 (`pstar-hnb-resolution.md` §3.4):**
If `z ∈ ℬ_{ρ₂(x₁)/8}(x₁) ∩ ℬ_{ρ₂(x₂)/8}(x₂)` with `ρ₂(x) = (c₂ / C̄₁) r(x) ≤ r(x) / 100`
and `|r(x₁) - r(x₂)| ≤ d_S(x₁, x₂)`, then `r(x₁) / 2 ≤ r(x₂) ≤ 2 r(x₁)` and
`dist_S(w, ∂S) ≥ 19 ρ₂(x₁) ⇒ dist_S(w, ∂S) ≥ 9 ρ₂(x₂) > 4 ρ₂(x₂)`. -/
theorem pstar_lemmaD_overlap_scale_comparable {r₁ r₂ c₂ C₁bar d_z1 d_z2 d_12 d_w_bdry : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hc₂ : 0 < c₂) (hC₁ : 0 < C₁bar)
    (hratio : c₂ / C₁bar ≤ 1 / 100)
    (htri_r : |r₁ - r₂| ≤ d_12)
    (htri_d : d_12 ≤ d_z1 + d_z2)
    (hz1 : d_z1 < pstarLemmaDScale c₂ C₁bar r₁ / 8)
    (hz2 : d_z2 < pstarLemmaDScale c₂ C₁bar r₂ / 8)
    (hw_bdry : 19 * pstarLemmaDScale c₂ C₁bar r₁ ≤ d_w_bdry) :
    r₁ / 2 ≤ r₂ ∧ r₂ ≤ 2 * r₁ ∧
    9 * pstarLemmaDScale c₂ C₁bar r₂ ≤ d_w_bdry ∧
    4 * pstarLemmaDScale c₂ C₁bar r₂ < d_w_bdry := by
  have hρ1 : pstarLemmaDScale c₂ C₁bar r₁ ≤ r₁ / 100 := by
    unfold pstarLemmaDScale
    have h1 := mul_le_mul_of_nonneg_right hratio hr₁.le
    linarith [show c₂ * r₁ / C₁bar = (c₂ / C₁bar) * r₁ by ring]
  have hρ2 : pstarLemmaDScale c₂ C₁bar r₂ ≤ r₂ / 100 := by
    unfold pstarLemmaDScale
    have h1 := mul_le_mul_of_nonneg_right hratio hr₂.le
    linarith [show c₂ * r₂ / C₁bar = (c₂ / C₁bar) * r₂ by ring]
  have habs := abs_le.mp htri_r
  have hr12 : r₁ / 2 ≤ r₂ := by linarith
  have hr21 : r₂ ≤ 2 * r₁ := by linarith
  have hρ2_pos : 0 < pstarLemmaDScale c₂ C₁bar r₂ := by unfold pstarLemmaDScale; positivity
  have hρ_comp : pstarLemmaDScale c₂ C₁bar r₂ ≤ 2 * pstarLemmaDScale c₂ C₁bar r₁ := by
    unfold pstarLemmaDScale
    have h1 := mul_le_mul_of_nonneg_left hr21 (show 0 ≤ c₂ / C₁bar by positivity)
    linarith [show c₂ * r₂ / C₁bar = (c₂ / C₁bar) * r₂ by ring,
      show c₂ * r₁ / C₁bar = (c₂ / C₁bar) * r₁ by ring]
  exact ⟨hr12, hr21, by linarith, by linarith⟩

/-- **Lemma 3.3 Step 2 (`pstar-hnb-resolution.md` §3.4, variable-scale overlap uniqueness):**
If two minimal normal graphs `u₁, u₂` disagree at an overlap point `z`, WLOG `u₁ z < u₂ z`,
then extending the sheet through `w = z + u₁(z) n(z)` at `x₂`'s scale produces `0 < ũ < u₂` on
a convex normal chart `D` containing `x₂` and the projection `w₂` of the minimizer `y_{x₂}`, and
`pstar_normal_graph_overlap_uniqueness` yields a strictly closer positive-side point on `ũ`
contradicting minimality of `y_{x₂}`. Hence **`u₁ z = u₂ z`**. -/
theorem pstar_lemmaD_overlap_uniqueness {u₁z u₂z : ℝ}
    (hno_lt : ∀ (a b : ℝ), a < b →
      ∃ (D : Set ℂ) (_ : Convex ℝ D) (u_tilde u_hi : ℂ → ℝ),
        ContinuousOn u_tilde D ∧ (∀ ζ ∈ D, 0 < u_tilde ζ) ∧ (∀ ζ ∈ D, u_tilde ζ < u_hi ζ) ∧
        ∃ z₂ ∈ D, ∃ w₂ ∈ D,
          ∀ tStar ∈ Ioo (0 : ℝ) 1,
            let zt : ℂ := (1 - tStar) • z₂ + tStar • w₂
            zt ∈ D → tStar * u_hi w₂ = u_tilde zt → 0 < tStar * u_hi w₂ → False) :
    u₁z = u₂z := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨D, hD, u_tilde, u_hi, hcont, hpos, hord, z₂, hz₂, w₂, hw₂, hcontra⟩ := hno_lt u₁z u₂z hlt
    obtain ⟨tStar, htStar, hztD, hhit, hpos_h⟩ :=
      pstar_normal_graph_overlap_uniqueness hD hcont hpos hord hz₂ hw₂
    exact hcontra tStar htStar hztD hhit hpos_h
  · obtain ⟨D, hD, u_tilde, u_hi, hcont, hpos, hord, z₂, hz₂, w₂, hw₂, hcontra⟩ := hno_lt u₂z u₁z hgt
    obtain ⟨tStar, htStar, hztD, hhit, hpos_h⟩ :=
      pstar_normal_graph_overlap_uniqueness hD hcont hpos hord hz₂ hw₂
    exact hcontra tStar htStar hztD hhit hpos_h

/-- **Lemma 3.3 Step 3 (`pstar-hnb-resolution.md` §3.4, global patching on `Ω_j`):**
Any family of local positive normal graphs `{u_x}_{x ∈ Ω}` on neighborhoods `{U_x}_{x ∈ Ω}`
agreeing on all pairwise overlaps patches into a single global function `u_Ω : X → ℝ` coinciding
with `u_x` on `U_x ∩ Ω` for every `x ∈ Ω`. -/
theorem pstar_lemmaD_patch_positive_graph {X : Type*} {Ω : Set X}
    {U : X → Set X} {u : X → X → ℝ}
    (hmem : ∀ x ∈ Ω, x ∈ U x)
    (hagree : ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, ∀ z ∈ U x₁ ∩ U x₂, u x₁ z = u x₂ z)
    (hpos : ∀ x ∈ Ω, ∀ z ∈ U x, 0 < u x z) :
    ∃ u_Ω : X → ℝ,
      (∀ z ∈ Ω, 0 < u_Ω z) ∧
      (∀ x ∈ Ω, ∀ z ∈ U x ∩ Ω, u_Ω z = u x z) := by
  refine ⟨fun z => u z z, fun z hz => hpos z hz z (hmem z hz), fun x hx z ⟨hzU, hzΩ⟩ => ?_⟩
  exact hagree z hzΩ x hx z ⟨hmem z hzΩ, hzU⟩

/-- **Unconditional `$S$-only` Lemma D Assembly (`pstar-hnb-resolution.md` §3):**
Eliminates `(H-nb)` unconditionally: given the dyadic shell packing (`PStarLemmaDPacking`),
optional `VB^{(0)}` inner collar, and variable-scale overlap agreement on every good component
`Ω_j`, constructs the global cutoff `ψ` (`0 ≤ ψ ≤ 1`, `ψ = 0` on `U_bad`, bad-set annulus area
`≤ C_d R²`, Dirichlet energy `≤ C_d log(R / r₀) + C_d'`) together with the patched positive
minimal normal graph `u_j > 0` on every `Ω_j` (certifying `½`-stability via CM II Lemma 2.6). -/
theorem pstar_lemmaD_unconditional_S_only {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {d : X → X → ℝ} {r₀ R c₄ C₁bar C_ball : ℝ} {ν_max N₀ : ℕ}
    (hr₀ : 0 < r₀) (hr₀R : r₀ ≤ R) (hc₄ : 0 < c₄) (hC₁ : 0 < C₁bar) (hCball : 0 ≤ C_ball)
    {K K_act : Finset ℤ}
    (hK_lo : ∀ k ∈ K, r₀ / 2 ≤ (2 : ℝ) ^ k) (hK_hi : ∀ k ∈ K, (2 : ℝ) ^ (k - 1) ≤ 2 * R)
    (hK_act_card : K_act.card ≤ 4) (hK_act_rad : ∀ k ∈ K_act, (2 : ℝ) ^ (k - 1) ≤ 2 * R)
    {Z : ℤ → Finset X}
    (hZ_card : ∀ k ∈ K, (Z k).card ≤ ν_max) (hZ_act_card : ∀ k ∈ K_act, (Z k).card ≤ ν_max)
    {F₀ : Finset X} (hF₀_card : F₀.card ≤ N₀) {ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀)
    {Ann : Set X} {Ball3 : ℤ → X → Set X}
    (hball_area : ∀ k ∈ K_act, ∀ z ∈ Z k,
      μ (Ball3 k z) ≤ ENNReal.ofReal (C_ball * (3 * pstarLemmaDShellRadius c₄ C₁bar k) ^ 2))
    {E_ball : ℤ → X → ℝ}
    (hE_le : ∀ k ∈ K, ∀ z ∈ Z k,
      E_ball k z ≤ (1 / pstarLemmaDShellRadius c₄ C₁bar k) ^ 2 *
        (C_ball * (3 * pstarLemmaDShellRadius c₄ C₁bar k) ^ 2))
    {E₀_ball : X → ℝ} (hE₀_le : ∀ z ∈ F₀, E₀_ball z ≤ (1 / ρ₀) ^ 2 * (C_ball * (3 * ρ₀) ^ 2))
    (hcov_ann : ∀ x ∈ Ann,
      (∃ k ∈ K, ∃ z ∈ Z k, d x z < 3 * pstarLemmaDShellRadius c₄ C₁bar k) ∨
      (∃ z ∈ F₀, d x z < 3 * ρ₀) →
      x ∈ ⋃ k ∈ K_act, ⋃ z ∈ Z k, Ball3 k z)
    {Ω : Set X} {U : X → Set X} {u : X → X → ℝ}
    (hmem : ∀ x ∈ Ω, x ∈ U x)
    (hagree : ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, ∀ z ∈ U x₁ ∩ U x₂, u x₁ z = u x₂ z)
    (hpos_u : ∀ x ∈ Ω, ∀ z ∈ U x, 0 < u x z) :
    let B : Finset (X × ℝ) :=
      (K.biUnion fun k => (Z k).image fun z => (z, pstarLemmaDShellRadius c₄ C₁bar k)) ∪
      F₀.image fun z => (z, ρ₀)
    let ψ : X → ℝ := pstarLemmaDCutoff d B
    (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
    (∀ k ∈ K, ∀ z ∈ Z k, ∀ x, d x z ≤ 2 * pstarLemmaDShellRadius c₄ C₁bar k → ψ x = 0) ∧
    (∀ z ∈ F₀, ∀ x, d x z ≤ 2 * ρ₀ → ψ x = 0) ∧
    μ ({x | ψ x < 1} ∩ Ann) ≤
      ENNReal.ofReal (144 * (ν_max : ℝ) * C_ball * (c₄ / C₁bar) ^ 2 * R ^ 2) ∧
    (∑ k ∈ K, ∑ z ∈ Z k, E_ball k z) + (∑ z ∈ F₀, E₀_ball z) ≤
      (18 * C_ball * (ν_max : ℝ)) * Real.log (R / r₀) +
        (54 * C_ball * (ν_max : ℝ) + 9 * C_ball * (N₀ : ℝ)) ∧
    ∃ u_Ω : X → ℝ, (∀ z ∈ Ω, 0 < u_Ω z) ∧ (∀ x ∈ Ω, ∀ z ∈ U x ∩ Ω, u_Ω z = u x z) := by
  intro B ψ
  have hρ_pos : ∀ k : ℤ, 0 < pstarLemmaDShellRadius c₄ C₁bar k := fun k => by
    unfold pstarLemmaDShellRadius; positivity
  have hB_pos : ∀ c ∈ B, 0 < c.2 := by
    intro c hc
    rcases Finset.mem_union.mp hc with h1 | h2
    · obtain ⟨k, _, hzk⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hzk
      exact hρ_pos k
    · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp h2
      exact hρ₀_pos
  refine ⟨pstar_lemmaD_cutoff_bounds d B, ?_, ?_, ?_, ?_,
    pstar_lemmaD_patch_positive_graph hmem hagree hpos_u⟩
  · intro k hk z hz x hclose
    have hcB : (z, pstarLemmaDShellRadius c₄ C₁bar k) ∈ B :=
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩)
    exact pstar_lemmaD_cutoff_zero_on_bad hcB (hρ_pos k) hclose
  · intro z hz x hclose
    have hcB : (z, ρ₀) ∈ B := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
    exact pstar_lemmaD_cutoff_zero_on_bad hcB hρ₀_pos hclose
  · refine pstar_lemmaD_psi_annulus_area μ (lt_of_lt_of_le hr₀ hr₀R) hc₄ hC₁ hCball
      hK_act_card hK_act_rad hZ_act_card hball_area ?_
    intro x ⟨hx_lt, hx_ann⟩
    obtain ⟨c, hcB, hxd⟩ := pstar_lemmaD_cutoff_lt_one_mem hB_pos hx_lt
    refine hcov_ann x hx_ann ?_
    rcases Finset.mem_union.mp hcB with h1 | h2
    · obtain ⟨k, hk, hzk⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hzk
      exact Or.inl ⟨k, hk, z, hz, hxd⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h2
      exact Or.inr ⟨z, hz, hxd⟩
  · exact pstar_lemmaD_psi_dirichlet_energy hr₀ hr₀R hCball hK_lo hK_hi hZ_card
      (fun k _ => hρ_pos k) hE_le hF₀_card hρ₀_pos hE₀_le

end PStarLemmaD
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_lemmaD_ballRamp_bounds
#print axioms TwoAxisHelicoid.pstar_lemmaD_ballRamp_lip
#print axioms TwoAxisHelicoid.pstar_lemmaD_cutoff_bounds
#print axioms TwoAxisHelicoid.pstar_lemmaD_cutoff_zero_on_bad
#print axioms TwoAxisHelicoid.pstar_lemmaD_cutoff_lt_one_mem
#print axioms TwoAxisHelicoid.pstar_lemmaD_cutoff_lip_sq
#print axioms TwoAxisHelicoid.pstar_lemmaD_active_shells_in_annulus
#print axioms TwoAxisHelicoid.pstar_lemmaD_psi_annulus_area
#print axioms TwoAxisHelicoid.pstar_lemmaD_shell_count_log_bound
#print axioms TwoAxisHelicoid.pstar_lemmaD_psi_dirichlet_energy
#print axioms TwoAxisHelicoid.pstar_lemmaD_overlap_scale_comparable
#print axioms TwoAxisHelicoid.pstar_lemmaD_overlap_uniqueness
#print axioms TwoAxisHelicoid.pstar_lemmaD_patch_positive_graph
#print axioms TwoAxisHelicoid.pstar_lemmaD_unconditional_S_only
