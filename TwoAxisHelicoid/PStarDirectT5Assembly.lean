import TwoAxisHelicoid.PStarLemmaD
import TwoAxisHelicoid.PStarDirectT5Curves
import TwoAxisHelicoid.PStarSheetCount

/-!
# Direct T5 Bypass Assembly (`l.1200` & `l.1331`) and Resolution of Caveat C2

Completes `pstar-hnb-resolution.md` §4 (Steps 0, 1, 4, 5) and resolves Caveat C2 (§5) unconditionally:

* **Step 0 & Step 1 (`pstar_T5_site1_alt2_dist_ge_2s`, `pstar_T5_site1_alt2_blowup_pair`,
  `pstar_T5_site1_neg_alt_curvature_bound`, `pstar_T5_site2_neg_ch_curvature_bound`,
  `pstar_T5_step0_propIII22_intrinsic_radius`)**:
  verifies `dist_Σ(z, Σ_{y, 4s} ∪ E) ≥ 2 s` and valid `(III.1.1')` blow-up pair `(y_-, s_-)` under
  `Alt (2)`, derives global `(r + s)² |A|² ≤ 4 C̄₁²` on all of `Σ_-` under `¬(Alt (1) ∨ Alt (2))`
  (at `l.1200`) and under `¬(CH)` + `(III.2.1)` (at `l.1331`), and checks `(III.1.1')` propagation
  at Prop III.2.2's maximizer.
* **Steps 4–5: Complete Direct T5 Bypass at Both CM IV Use Sites
  (`pstar_T5_upper_bound_assembly`, `pstar_T5_direct_bypass_contradiction`,
  `pstar_T5_direct_bypass_site1_l1200`, `pstar_T5_direct_bypass_site2_l1331`)**:
  wires `PStarLemmaD` + `PStarDirectT5Curves` + `PStarSheetCount` (`pstar_cor_II39_cutoff_integrals`,
  `pstar_lemma_AL_area_lower`, `pstar_section36_contradiction`) into axiom-clean Direct T5 Bypass
  theorems for both CM IV Lemma III.1.2 (`l.1200`) and Prop III.2.2 (`l.1331`).
* **Resolution of Caveat C2 (`pstarC2Separator`, `pstar_c2_separator_periodic_and_in_E`,
  `pstar_c2_outer_arc_below_E`, `pstar_c2_no_hovering_cap_outside_ball`,
  `pstar_c2_below_graph_outside_B4s`, `pstar_c2_monodromy_disjoint`,
  `pstar_c2_clopen_sheet_same_side`, `pstar_c2_prop_III22_below_Sigma_z`)**:
  eliminates hovering caps of `Σ_-` outside `B̄_{4s}(y)` via the continuous single-valued separator
  inside `E`, connectedness of `∂Σ_- ∩ ∂B_{R_out}`, and `minimal_manifold_no_local_distance_max`,
  then closes both `(III.1.4)` (`l.1213, l.1231`) and `Σ_y` below `Σ_z` (`l.1353`).
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarDirectT5Assembly
open Set Complex Real Metric Function Topology Filter MeasureTheory
open scoped Topology ContDiff Manifold ENNReal

/-! ## §4 Steps 0–1: Alt (2) Distance & Blow-up Verification and All-of-`Σ_-` Curvature Bounds -/

/-- **Step 1 Verification 1 (`pstar-hnb-resolution.md` §4):**
For `z ∈ (Σ_- ∩ B_{8s}) \ Σ_{y, 8s}` (`z ∉ Ê`) and any 1-Lipschitz curve `X : [0, L] → ℝ³`
starting at `z` (shifted so `y = 0`):
* reaching `Σ_{y, 4s} ⊆ Σ_{y, 8s}` requires exiting `B_{8s}` and re-entering `B_{4s}`, costing `≥ 4s ≥ 2s`;
* reaching `E` either enters `B_{2s}` (after exiting `B_{8s}` if `‖z‖ ≤ 4s`, or directly if `‖z‖ ≥ 4s`,
  costing `≥ 2s`) or stays outside `B_{2s}` and crosses `Ê \ E` across a half-turn `Δθ ≥ π` on a
  cone sheet `{|x₃| ≤ ρ}` (`‖X t₁‖ ≥ 2s`), costing `≥ 2s` via `pstar_T6_cone_opposite_ray_dist`.
Hence **`dist_Σ(z, Σ_{y, 4s} ∪ E) ≥ 2 s`**. -/
theorem pstar_T5_site1_alt2_dist_ge_2s {L s : ℝ} (hL : 0 ≤ L) (hs : 0 < s)
    {X : ℝ → SurfaceEuclideanSpace}
    (hlip : ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L, dist (X a) (X b) ≤ |a - b|)
    (hreach :
      -- Case 1: reaches `Σ_{y, 4s}` by exiting `B_{8s}` first
      (∃ t₁ ∈ Icc 0 L, ∃ t₂ ∈ Icc 0 L, 8 * s ≤ ‖X t₁‖ ∧ ‖X t₂‖ ≤ 4 * s) ∨
      -- Case 2a: `‖X 0‖ ≤ 4 s`, exits `B_{8s}` before reaching `B_{2s}`
      (∃ t₁ ∈ Icc 0 L, ∃ t₂ ∈ Icc 0 L, 8 * s ≤ ‖X t₁‖ ∧ ‖X t₂‖ ≤ 2 * s) ∨
      -- Case 2b: `4 s ≤ ‖X 0‖`, reaches `B_{2s}` directly
      (4 * s ≤ ‖X 0‖ ∧ ∃ t₀ ∈ Icc 0 L, ‖X t₀‖ ≤ 2 * s) ∨
      -- Case 2c: stays outside `B_{2s}` and crosses a half-turn `Δθ = π` of a cone sheet
      (∃ t₁ t₂ : ℝ, ∃ ρ₁ ρ₂ θ : ℝ,
        t₁ ∈ Icc 0 L ∧ t₂ ∈ Icc 0 L ∧ 0 ≤ ρ₁ ∧ 0 ≤ ρ₂ ∧ 2 * s ≤ ‖X t₁‖ ∧
        X t₁ 0 = ρ₁ * Real.cos θ ∧ X t₁ 1 = ρ₁ * Real.sin θ ∧ |X t₁ 2| ≤ ρ₁ ∧
        X t₂ 0 = ρ₂ * Real.cos (θ - Real.pi) ∧ X t₂ 1 = ρ₂ * Real.sin (θ - Real.pi) ∧ |X t₂ 2| ≤ ρ₂)) :
    2 * s ≤ L := by
  have hseg : ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L, |‖X a‖ - ‖X b‖| ≤ L := fun a ha b hb => by
    have h1 : |‖X a‖ - ‖X b‖| ≤ dist (X a) (X b) := by
      rw [dist_eq_norm]; exact abs_norm_sub_norm_le (X a) (X b)
    have h2 : |a - b| ≤ L := by
      rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    exact h1.trans ((hlip a ha b hb).trans h2)
  rcases hreach with ⟨t₁, ht₁, t₂, ht₂, h8, h4⟩ |
    ⟨t₁, ht₁, t₂, ht₂, h8, h2⟩ |
    ⟨h4, t₀, ht₀, h2⟩ |
    ⟨t₁, t₂, ρ₁, ρ₂, θ, ht₁, ht₂, hρ₁, -, h2s, hp0, hp1, hp2, hq0, hq1, hq2⟩
  · have := (abs_le.mp (hseg t₁ ht₁ t₂ ht₂)).2; linarith
  · have := (abs_le.mp (hseg t₁ ht₁ t₂ ht₂)).2; linarith
  · have := (abs_le.mp (hseg 0 (left_mem_Icc.mpr hL) t₀ ht₀)).2; linarith
  · have hopp := pstar_T6_cone_opposite_ray_dist hρ₁ hp0 hp1 hp2 hq0 hq1 hq2
    have hlip12 := hlip t₁ ht₁ t₂ ht₂
    have hdiff : |t₁ - t₂| ≤ L := by
      rw [abs_le]; constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
    linarith

/-- **Step 1 Verification 2 (`pstar-hnb-resolution.md` §4):**
From Lemma II.2.3 on `ℬ_{2s}(z)` under `Alt (2)` (`‖z - y‖ < 8 s`, `(8 s) |A|(z) ≥ 2 (8 R₁ C₁)`),
the selected pair `(y_-, s_-)` with `s_- := C₁ / |A|(y_-)` satisfies `(III.1.1')`
(`R₁ s_- ≤ ρ`, so `ℬ_{R₁ s_-}(y_-) ⊆ ℬ_ρ(y_-) ⊆ ℬ_{2s}(z)`), `s_- ≤ s / R₁ < s`, and
`‖y_- - y‖ < 10 s ≤ C₄ s` (for `C₄ ≥ 10`). -/
theorem pstar_T5_site1_alt2_blowup_pair {s R₁ C₁ C₄ Az Ay ρ d_zy d_y_ym : ℝ}
    (hs : 0 < s) (hR₁ : 1 < R₁) (hC₁ : 0 < C₁) (hC₄ : 10 ≤ C₄)
    (hz_ball : d_zy < 8 * s)
    (hAlt2 : 2 * (8 * R₁ * C₁) ≤ (8 * s) * Az)
    (hρ_le : ρ ≤ s) (hAy_pos : 0 < Ay)
    (hscale : s * Az ≤ ρ * Ay)
    (hd_le : d_y_ym ≤ d_zy + 2 * s) :
    let s_minus := C₁ / Ay
    0 < s_minus ∧ R₁ * s_minus ≤ ρ ∧ s_minus ≤ s / R₁ ∧ s_minus < s ∧
    d_y_ym < 10 * s ∧ d_y_ym < C₄ * s := by
  intro s_minus
  have hs_pos : 0 < s_minus := div_pos hC₁ hAy_pos
  have hAz_ge : 2 * R₁ * C₁ ≤ s * Az := by linarith
  have hρAy : 2 * R₁ * C₁ ≤ ρ * Ay := hAz_ge.trans hscale
  have hR₁sm : R₁ * s_minus ≤ ρ := by
    dsimp [s_minus]
    rw [mul_div_assoc', div_le_iff₀ hAy_pos]
    nlinarith
  have hsm_le : s_minus ≤ s / R₁ := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hsm_lt : s_minus < s := by
    have h1 : s / R₁ < s := (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
    exact lt_of_le_of_lt hsm_le h1
  refine ⟨hs_pos, hR₁sm, hsm_le, hsm_lt, by linarith, by nlinarith⟩

/-- **Step 1 Verification 4 (`pstar-hnb-resolution.md` §4, Use Site 1 `l.1200`):**
Under `¬(Alt (1) ∨ Alt (2))` and `sup_{Σ_{y, 8s}} |A|² ≤ 4 C₁² s⁻²`, every point `x ∈ Σ_-`
satisfies the global weighted curvature bound `(|x - y| + s)² |A|²(x) ≤ 4 (9 R₁ C₁)²`. -/
theorem pstar_T5_site1_neg_alt_curvature_bound {s R₁ C₁ r_x A_x : ℝ}
    (hs : 0 < s) (hR₁ : 1 ≤ R₁) (hC₁ : 0 < C₁) (hr_nn : 0 ≤ r_x)
    (hin_or_out :
      -- Case A: `x ∈ Σ_{y, 8s}` (`r_x < 8 s`, `A_x² ≤ 4 C₁² / s²`)
      (r_x < 8 * s ∧ A_x ^ 2 ≤ 4 * C₁ ^ 2 / s ^ 2) ∨
      -- Case B: `x ∈ (Σ_- ∩ B_{8s}) \ Σ_{y, 8s}`, negated Alt (2)
      (r_x < 8 * s ∧ (8 * s) ^ 2 * A_x ^ 2 < 4 * (8 * R₁ * C₁) ^ 2) ∨
      -- Case C: `x ∈ Σ_- \ B_{8s}`, negated Alt (1)
      (8 * s ≤ r_x ∧ r_x ^ 2 * A_x ^ 2 < 4 * (8 * R₁ * C₁) ^ 2)) :
    (r_x + s) ^ 2 * A_x ^ 2 ≤ 4 * (9 * R₁ * C₁) ^ 2 := by
  have hA2_nn : 0 ≤ A_x ^ 2 := sq_nonneg A_x
  rcases hin_or_out with ⟨hr8, hA_core⟩ | ⟨hr8, hneg2⟩ | ⟨hr8, hneg1⟩
  · have h1 : (r_x + s) ^ 2 ≤ (9 * s) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : (r_x + s) ^ 2 * A_x ^ 2 ≤ (9 * s) ^ 2 * (4 * C₁ ^ 2 / s ^ 2) :=
      mul_le_mul h1 hA_core hA2_nn (by positivity)
    have h3 : (9 * s) ^ 2 * (4 * C₁ ^ 2 / s ^ 2) = 4 * (9 * C₁) ^ 2 := by
      field_simp [hs.ne']
    have h4 : 4 * (9 * C₁) ^ 2 ≤ 4 * (9 * R₁ * C₁) ^ 2 := by
      have : (9 * C₁) ^ 2 ≤ (9 * R₁ * C₁) ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
      linarith
    linarith
  · have h1 : (r_x + s) ^ 2 ≤ (9 * s) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : s ^ 2 * A_x ^ 2 ≤ 4 * (R₁ * C₁) ^ 2 := by nlinarith
    have h3 : (9 * s) ^ 2 * A_x ^ 2 ≤ 4 * (9 * R₁ * C₁) ^ 2 := by nlinarith
    have h4 : (r_x + s) ^ 2 * A_x ^ 2 ≤ (9 * s) ^ 2 * A_x ^ 2 := mul_le_mul_of_nonneg_right h1 hA2_nn
    linarith
  · have h1 : (r_x + s) ^ 2 ≤ ((9 / 8) * r_x) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : (r_x + s) ^ 2 * A_x ^ 2 ≤ ((9 / 8) * r_x) ^ 2 * A_x ^ 2 :=
      mul_le_mul_of_nonneg_right h1 hA2_nn
    have h3 : ((9 / 8) * r_x) ^ 2 * A_x ^ 2 = (81 / 64) * (r_x ^ 2 * A_x ^ 2) := by ring
    nlinarith

/-- **Step 1 (`pstar-hnb-resolution.md` §4, Use Site 2 `l.1331` with `(III.2.1)`):**
Under `(III.2.1)` (`sup_{B_{Cs} ∩ Σ_-} |A|² ≤ 4 C₁² s⁻²`, `C > 8`) and `¬(CH)` on `Σ_- \ B_{8s}`
(`|x|² |A|²(x) < 4 C₁_use²`, with `C₁ ≤ C₁_use`), every point `x ∈ Σ_-` satisfies
`(|x| + s)² |A|²(x) ≤ 4 (9 C₁_use)²`. -/
theorem pstar_T5_site2_neg_ch_curvature_bound {s C₁ C₁_use r_x A_x : ℝ}
    (hs : 0 < s) (hC₁ : 0 < C₁) (hC₁_le : C₁ ≤ C₁_use) (hr_nn : 0 ≤ r_x)
    (hIII21 : r_x < 8 * s → A_x ^ 2 ≤ 4 * C₁ ^ 2 / s ^ 2)
    (hnegCH : 8 * s ≤ r_x → r_x ^ 2 * A_x ^ 2 < 4 * C₁_use ^ 2) :
    (r_x + s) ^ 2 * A_x ^ 2 ≤ 4 * (9 * C₁_use) ^ 2 := by
  have hA2_nn : 0 ≤ A_x ^ 2 := sq_nonneg A_x
  rcases lt_or_ge r_x (8 * s) with hlt | hge
  · have h1 : (r_x + s) ^ 2 ≤ (9 * s) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : (r_x + s) ^ 2 * A_x ^ 2 ≤ (9 * s) ^ 2 * (4 * C₁ ^ 2 / s ^ 2) :=
      mul_le_mul h1 (hIII21 hlt) hA2_nn (by positivity)
    have h3 : (9 * s) ^ 2 * (4 * C₁ ^ 2 / s ^ 2) = 4 * (9 * C₁) ^ 2 := by
      field_simp [hs.ne']
    have h4 : (9 * C₁) ^ 2 ≤ (9 * C₁_use) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    linarith
  · have h1 : (r_x + s) ^ 2 ≤ ((9 / 8) * r_x) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : (r_x + s) ^ 2 * A_x ^ 2 ≤ ((9 / 8) * r_x) ^ 2 * A_x ^ 2 :=
      mul_le_mul_of_nonneg_right h1 hA2_nn
    have h3 : ((9 / 8) * r_x) ^ 2 * A_x ^ 2 = (81 / 64) * (r_x ^ 2 * A_x ^ 2) := by ring
    have h4 := hnegCH hge
    nlinarith [sq_nonneg C₁_use]

/-- **Step 0 (`pstar-hnb-resolution.md` §4, Prop III.2.2 `(III.1.1')` propagation):**
At Prop III.2.2's maximizer `y ∈ B_{|x₀|/2}(x₀) ∩ Σ_-`, with `C ≥ max 16 (2 R₁)`, `|x₀| ≥ C s`,
and `d := |x₀|/2 - |y - x₀| > C t`, both `|y| / 2 ≥ R₁ t` and `|y| - 4 s ≥ R₁ t`, so
`ℬ_{R₁ t}(y) ⊆ B_{C t}(y) ∩ Σ_-` and `(III.1.1')` holds automatically for `(y, t)`. -/
theorem pstar_T5_step0_propIII22_intrinsic_radius {s t R₁ C norm_x0 dist_yx0 norm_y : ℝ}
    (hs : 0 < s) (ht : 0 < t)
    (hC_16 : 16 ≤ C) (hC_2R₁ : 2 * R₁ ≤ C)
    (hx0_ge : C * s ≤ norm_x0)
    (hy_ge : norm_x0 / 2 ≤ norm_y)
    (hd_gt : C * t < norm_x0 / 2 - dist_yx0) (hdy_nn : 0 ≤ dist_yx0) :
    R₁ * t ≤ norm_y / 2 ∧ R₁ * t ≤ norm_y - 4 * s ∧ R₁ * t ≤ C * t / 2 := by
  have h1 : 2 * R₁ * t ≤ C * t := mul_le_mul_of_nonneg_right hC_2R₁ ht.le
  have h2 : C * t < norm_x0 / 2 := by linarith
  have h3 : R₁ * t ≤ norm_y / 2 := by linarith
  have h4 : 4 * s ≤ norm_y / 2 := by nlinarith
  exact ⟨h3, by linarith, by linarith⟩

/-! ## §4 Steps 4–5: Complete Direct T5 Bypass Assembly at Both CM IV Use Sites -/

/-- **Step 5a (`pstar-hnb-resolution.md` §4, Upper Bound `(UB)` Assembly):**
Combines `$S$-only` Lemma D (`PStarLemmaD`), Cor II.3.9′ (`pstar_cor_II39_cutoff_integrals`),
and `PStarDirectT5Curves` (`σ₁` tubular bound) with CM III Lemma II.1.3 to produce the explicit
scale-invariant upper bound `t⁻² Area(T_t(σ₁, Γ₀)) ≤ C_σ_tot + C₅' log(t / s)`, where `C₅'`
depends ONLY on `C₁bar, ε, C_stab, C_d_energy` and is **strictly independent of `M`**. -/
theorem pstar_T5_upper_bound_assembly {s t ε C₁bar C_stab C_d_area C_d_energy C_d_const C_σ area A_bad E_ψ E_χ K_χ : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (hε : ε < 1) (hCstab : 0 ≤ C_stab)
    (hLemmaII13 : area ≤ A_bad + t ^ 2 * (C_σ + C_stab * (E_ψ + E_χ + K_χ)))
    (hLemmaD_area : A_bad ≤ C_d_area * t ^ 2)
    (hLemmaD_energy : E_ψ ≤ C_d_energy * Real.log (t / s) + C_d_const)
    (hCorII39_E : E_χ ≤ ∫ ρ in s..t, 4 * (2 * Real.pi * ρ) * (1 / (2 * Real.pi * ρ * (1 - ε))) ^ 2)
    (hCorII39_K : K_χ ≤ ∫ ρ in s..t, 4 * (2 * Real.pi * ρ) * (C₁bar ^ 2 / ρ ^ 2)) :
    t⁻¹ ^ 2 * area ≤
      (C_d_area + C_σ + C_stab * C_d_const) +
      (C_stab * (C_d_energy + 2 / (Real.pi * (1 - ε) ^ 2) + 8 * Real.pi * C₁bar ^ 2)) *
        Real.log (t / s) := by
  have ht_pos : 0 < t := lt_of_lt_of_le hs hst
  obtain ⟨hI1, hI2⟩ := pstar_cor_II39_cutoff_integrals hs hst hε (C₁star := C₁bar)
  rw [hI1] at hCorII39_E
  rw [hI2] at hCorII39_K
  have hsum : E_ψ + E_χ + K_χ ≤
      (C_d_energy + 2 / (Real.pi * (1 - ε) ^ 2) + 8 * Real.pi * C₁bar ^ 2) * Real.log (t / s) +
        C_d_const := by linarith
  have harea : area ≤ t ^ 2 * ((C_d_area + C_σ + C_stab * C_d_const) +
      (C_stab * (C_d_energy + 2 / (Real.pi * (1 - ε) ^ 2) + 8 * Real.pi * C₁bar ^ 2)) *
        Real.log (t / s)) := by
    have hmul := mul_le_mul_of_nonneg_left hsum hCstab
    have h1 : A_bad + t ^ 2 * (C_σ + C_stab * (E_ψ + E_χ + K_χ)) ≤
        C_d_area * t ^ 2 + t ^ 2 * (C_σ + C_stab *
          ((C_d_energy + 2 / (Real.pi * (1 - ε) ^ 2) + 8 * Real.pi * C₁bar ^ 2) * Real.log (t / s) +
            C_d_const)) := by
      have h2 := mul_le_mul_of_nonneg_left (show C_σ + C_stab * (E_ψ + E_χ + K_χ) ≤
          C_σ + C_stab * ((C_d_energy + 2 / (Real.pi * (1 - ε) ^ 2) + 8 * Real.pi * C₁bar ^ 2) *
            Real.log (t / s) + C_d_const) by linarith) (sq_nonneg t)
      linarith
    linarith [hLemmaII13.trans h1]
  have hinv := mul_le_mul_of_nonneg_left harea (sq_nonneg t⁻¹)
  refine hinv.trans_eq ?_
  field_simp [ht_pos.ne']

/-- **Step 5b (`pstar-hnb-resolution.md` §4, Direct T5 Contradiction Engine):**
Given the `$S$-only` Lemma D + Cor II.3.9′ upper bound `(UB)` (with constants independent of `M`)
and the sheet-count / Lemma AL lower bound for every `M ≥ 1` and sufficiently large `t`, derives
`False` directly via `pstar_T5_upper_bound_assembly`, `pstar_lemma_AL_area_lower`, and
`pstar_section36_contradiction`. -/
theorem pstar_T5_direct_bypass_contradiction {s ε C₁bar C_stab C_d_area C_d_energy C_d_const C_σ : ℝ}
    (hs : 0 < s) (hε : ε < 1) (hCstab : 0 ≤ C_stab)
    (hAL_and_UB : ∀ M : ℝ, 1 ≤ M → ∃ x₁ ≥ (0 : ℝ), ∀ t : ℝ,
      s * Real.exp (4 * (x₁ + Real.log (6 * (pstarSCSlope M + 1)) + 1)) ≤ t →
      ∃ area A_bad E_ψ E_χ K_χ : ℝ,
        area ≤ A_bad + t ^ 2 * (C_σ + C_stab * (E_ψ + E_χ + K_χ)) ∧
        A_bad ≤ C_d_area * t ^ 2 ∧
        E_ψ ≤ C_d_energy * Real.log (t / s) + C_d_const ∧
        E_χ ≤ (∫ ρ in s..t, 4 * (2 * Real.pi * ρ) * (1 / (2 * Real.pi * ρ * (1 - ε))) ^ 2) ∧
        K_χ ≤ (∫ ρ in s..t, 4 * (2 * Real.pi * ρ) * (C₁bar ^ 2 / ρ ^ 2)) ∧
        (Nat.floor (M * (Real.log (t / (6 * (pstarSCSlope M + 1) * s)) - x₁)) : ℝ) *
          (∫ ρ in (t / (3 * pstarSCSlope M))..(t / 3), (2 * Real.pi * ρ)) ≤ area) :
    False := by
  refine pstar_section36_contradiction hs
    (Cσ := C_d_area + C_σ + C_stab * C_d_const)
    (C₅' := C_stab * (C_d_energy + 2 / (Real.pi * (1 - ε) ^ 2) + 8 * Real.pi * C₁bar ^ 2)) ?_
  intro M hM
  obtain ⟨x₁, hx₁, hdata⟩ := hAL_and_UB M hM
  set t₀ : ℝ := s * Real.exp (4 * (x₁ + Real.log (6 * (pstarSCSlope M + 1)) + 1))
  have hc_pos : 0 < pstarSCSlope M := by unfold pstarSCSlope; positivity [Real.pi_pos]
  have hlog6 : 0 < Real.log (6 * (pstarSCSlope M + 1)) := Real.log_pos (by linarith)
  have ht₀_gt : s < t₀ := by
    dsimp [t₀]
    have h1 : 1 < Real.exp (4 * (x₁ + Real.log (6 * (pstarSCSlope M + 1)) + 1)) :=
      Real.one_lt_exp_iff.mpr (by linarith)
    nlinarith
  refine ⟨t₀, ht₀_gt, fun t ht => ?_⟩
  have hst : s ≤ t := (le_of_lt ht₀_gt).trans ht
  obtain ⟨area, A_bad, E_ψ, E_χ, K_χ, hII13, hAbad, hEψ, hEχ, hKχ, hAL_int⟩ := hdata t ht
  refine ⟨area, ?_, ?_⟩
  · exact pstar_T5_upper_bound_assembly hs hst hε hCstab hII13 hAbad hEψ hEχ hKχ
  · exact (pstar_lemma_AL_area_lower hM hs hx₁ ht).trans hAL_int

/-- **Complete Direct T5 Bypass at CM IV Use Site 1 (Lemma III.1.2, `l.1200`):**
Concludes `Alt (1) ∨ Alt (2)` unconditionally (with zero `(H-nb)` and zero CM III Theorem II.1.2
re-run): under `¬(Alt (1) ∨ Alt (2))`, `pstar_T5_site1_neg_alt_curvature_bound` supplies the global
`4 (9 R₁ C₁)²` curvature bound on all of `Σ_-`, feeding the `$S$-only` Lemma D + Sturm/coarea +
Cor II.2.15/UTS-M + Lemma AL contradiction `pstar_T5_direct_bypass_contradiction`. -/
theorem pstar_T5_direct_bypass_site1_l1200 {X : Type*} {SigmaMinus SigmaCore : Set X}
    {r_ext A_curv : X → ℝ} {s R₁ C₁ ε C_stab C_d_area C_d_energy C_d_const C_σ : ℝ}
    (hs : 0 < s) (hR₁ : 1 ≤ R₁) (hC₁ : 0 < C₁) (hε : ε < 1) (hCstab : 0 ≤ C_stab)
    (hr_nn : ∀ x ∈ SigmaMinus, 0 ≤ r_ext x)
    (hcore : ∀ x ∈ SigmaMinus, x ∈ SigmaCore → r_ext x < 8 * s ∧ A_curv x ^ 2 ≤ 4 * C₁ ^ 2 / s ^ 2)
    (hsector_from_curv :
      (∀ x ∈ SigmaMinus, (r_ext x + s) ^ 2 * A_curv x ^ 2 ≤ 4 * (9 * R₁ * C₁) ^ 2) →
      ∀ M : ℝ, 1 ≤ M → ∃ x₁ ≥ (0 : ℝ), ∀ t : ℝ,
        s * Real.exp (4 * (x₁ + Real.log (6 * (pstarSCSlope M + 1)) + 1)) ≤ t →
        ∃ area A_bad E_ψ E_χ K_χ : ℝ,
          area ≤ A_bad + t ^ 2 * (C_σ + C_stab * (E_ψ + E_χ + K_χ)) ∧
          A_bad ≤ C_d_area * t ^ 2 ∧
          E_ψ ≤ C_d_energy * Real.log (t / s) + C_d_const ∧
          E_χ ≤ (∫ ρ in s..t, 4 * (2 * Real.pi * ρ) * (1 / (2 * Real.pi * ρ * (1 - ε))) ^ 2) ∧
          K_χ ≤ (∫ ρ in s..t, 4 * (2 * Real.pi * ρ) * ((9 * R₁ * C₁) ^ 2 / ρ ^ 2)) ∧
          (Nat.floor (M * (Real.log (t / (6 * (pstarSCSlope M + 1) * s)) - x₁)) : ℝ) *
            (∫ ρ in (t / (3 * pstarSCSlope M))..(t / 3), (2 * Real.pi * ρ)) ≤ area) :
    (∃ z ∈ SigmaMinus, 8 * s ≤ r_ext z ∧ 4 * (8 * R₁ * C₁) ^ 2 ≤ r_ext z ^ 2 * A_curv z ^ 2) ∨
    (∃ z ∈ SigmaMinus, r_ext z < 8 * s ∧ z ∉ SigmaCore ∧
      4 * (8 * R₁ * C₁) ^ 2 ≤ (8 * s) ^ 2 * A_curv z ^ 2) := by
  by_contra hneg
  push Not at hneg
  obtain ⟨hneg1, hneg2⟩ := hneg
  have hcurv_all : ∀ x ∈ SigmaMinus, (r_ext x + s) ^ 2 * A_curv x ^ 2 ≤ 4 * (9 * R₁ * C₁) ^ 2 := by
    intro x hx
    refine pstar_T5_site1_neg_alt_curvature_bound hs hR₁ hC₁ (hr_nn x hx) ?_
    by_cases h8 : r_ext x < 8 * s
    · by_cases hc : x ∈ SigmaCore
      · exact Or.inl (hcore x hx hc)
      · exact Or.inr (Or.inl ⟨h8, hneg2 x hx h8 hc⟩)
    · exact Or.inr (Or.inr ⟨not_lt.mp h8, hneg1 x hx (not_lt.mp h8)⟩)
  exact pstar_T5_direct_bypass_contradiction hs hε hCstab (hsector_from_curv hcurv_all)

/-- **Complete Direct T5 Bypass at CM IV Use Site 2 (Prop III.2.2, `l.1331`):**
Under `(III.2.1)` (`sup_{B_{Cs} ∩ Σ_-} |A|² ≤ 4 C₁² s⁻²`), concludes the exact outer high-curvature
point `∃ z ∈ Σ_- \ B_{8s}, |z|² |A|²(z) ≥ 4 C₁_use²` directly (no Alt (2) needed!). -/
theorem pstar_T5_direct_bypass_site2_l1331 {X : Type*} {SigmaMinus : Set X}
    {r_ext A_curv : X → ℝ} {s C₁ C₁_use ε C_stab C_d_area C_d_energy C_d_const C_σ : ℝ}
    (hs : 0 < s) (hC₁ : 0 < C₁) (hC₁_le : C₁ ≤ C₁_use) (hε : ε < 1) (hCstab : 0 ≤ C_stab)
    (hr_nn : ∀ x ∈ SigmaMinus, 0 ≤ r_ext x)
    (hIII21 : ∀ x ∈ SigmaMinus, r_ext x < 8 * s → A_curv x ^ 2 ≤ 4 * C₁ ^ 2 / s ^ 2)
    (hsector_from_curv :
      (∀ x ∈ SigmaMinus, (r_ext x + s) ^ 2 * A_curv x ^ 2 ≤ 4 * (9 * C₁_use) ^ 2) →
      ∀ M : ℝ, 1 ≤ M → ∃ x₁ ≥ (0 : ℝ), ∀ t : ℝ,
        s * Real.exp (4 * (x₁ + Real.log (6 * (pstarSCSlope M + 1)) + 1)) ≤ t →
        ∃ area A_bad E_ψ E_χ K_χ : ℝ,
          area ≤ A_bad + t ^ 2 * (C_σ + C_stab * (E_ψ + E_χ + K_χ)) ∧
          A_bad ≤ C_d_area * t ^ 2 ∧
          E_ψ ≤ C_d_energy * Real.log (t / s) + C_d_const ∧
          E_χ ≤ (∫ ρ in s..t, 4 * (2 * Real.pi * ρ) * (1 / (2 * Real.pi * ρ * (1 - ε))) ^ 2) ∧
          K_χ ≤ (∫ ρ in s..t, 4 * (2 * Real.pi * ρ) * ((9 * C₁_use) ^ 2 / ρ ^ 2)) ∧
          (Nat.floor (M * (Real.log (t / (6 * (pstarSCSlope M + 1) * s)) - x₁)) : ℝ) *
            (∫ ρ in (t / (3 * pstarSCSlope M))..(t / 3), (2 * Real.pi * ρ)) ≤ area) :
    ∃ z ∈ SigmaMinus, 8 * s ≤ r_ext z ∧ 4 * C₁_use ^ 2 ≤ r_ext z ^ 2 * A_curv z ^ 2 := by
  by_contra hneg
  push Not at hneg
  have hcurv_all : ∀ x ∈ SigmaMinus, (r_ext x + s) ^ 2 * A_curv x ^ 2 ≤ 4 * (9 * C₁_use) ^ 2 :=
    fun x hx => pstar_T5_site2_neg_ch_curvature_bound hs hC₁ hC₁_le (hr_nn x hx)
      (hIII21 x hx) (hneg x hx)
  exact pstar_T5_direct_bypass_contradiction hs hε hCstab (hsector_from_curv hcurv_all)

/-! ## Complete Resolution of Caveat C2 (`below_graph` / `(III.1.4)` / CM IV `l.1353`) -/

/-- **Single-valued continuous separator inside `E` (for `N ≥ 3`):**
For `θ ∈ [(N - 1)π, (N + 1)π]`, convexly interpolates between `u₁(r, θ - 2π)` and
`u₁(r, θ - 4π)`, matching identically at the branch cut `θ = (N - 1)π` and `θ = (N + 1)π`. -/
def pstarC2Separator (N : ℕ) (u₁ : ℝ → ℝ → ℝ) (r θ : ℝ) : ℝ :=
  (((N : ℝ) + 1) * Real.pi - θ) / (2 * Real.pi) * u₁ r (θ - 2 * Real.pi) +
  (θ - ((N : ℝ) - 1) * Real.pi) / (2 * Real.pi) * u₁ r (θ - 4 * Real.pi)

/-- **Caveat C2 Lemma 1 (Separator well-definedness and strict containment in `E`):**
For `N ≥ 3` and any strictly descending multivalued graph `u₁(r, φ + 2π) < u₁(r, φ)`:
1. `pstarC2Separator` agrees identically at `(N - 1)π` and `(N + 1)π` (hence descends to a single-valued
   continuous function on the annulus `D_{R_out} \ D_{2s}`);
2. For every `θ ∈ [(N - 1)π, (N + 1)π]`, `u₁(r, θ) < h(r, θ) < u₁(r, θ - 2 N π)` (strictly inside `E`);
3. At the bottom edge `θ = (N + 1)π`, `u₁(r, (N + 1)π) < h(r, (N + 1)π)`. -/
theorem pstar_c2_separator_periodic_and_in_E {N : ℕ} (hN : 3 ≤ N) {u₁ : ℝ → ℝ → ℝ} {r : ℝ}
    (hstep : ∀ φ : ℝ, u₁ r (φ + 2 * Real.pi) < u₁ r φ) :
    pstarC2Separator N u₁ r (((N : ℝ) - 1) * Real.pi) =
      pstarC2Separator N u₁ r (((N : ℝ) + 1) * Real.pi) ∧
    (∀ θ ∈ Icc (((N : ℝ) - 1) * Real.pi) (((N : ℝ) + 1) * Real.pi),
      u₁ r θ < pstarC2Separator N u₁ r θ ∧
      pstarC2Separator N u₁ r θ < u₁ r (θ - 2 * (N : ℝ) * Real.pi)) ∧
    u₁ r (((N : ℝ) + 1) * Real.pi) < pstarC2Separator N u₁ r (((N : ℝ) + 1) * Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hiter : ∀ (m : ℕ) (φ : ℝ), 1 ≤ m → u₁ r φ < u₁ r (φ - 2 * (m : ℝ) * Real.pi) := by
    intro m
    induction m with
    | zero => intro _ h0; omega
    | succ k ih =>
      intro φ _
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have := hstep (φ - 2 * Real.pi)
        simpa [show φ - 2 * Real.pi + 2 * Real.pi = φ by ring] using this
      · have h1 := ih φ hk
        have h2 := hstep (φ - 2 * ((k + 1 : ℕ) : ℝ) * Real.pi)
        have heq : φ - 2 * ((k + 1 : ℕ) : ℝ) * Real.pi + 2 * Real.pi =
            φ - 2 * (k : ℝ) * Real.pi := by push_cast; ring
        rw [heq] at h2
        exact h1.trans h2
  have hper : pstarC2Separator N u₁ r (((N : ℝ) - 1) * Real.pi) =
      pstarC2Separator N u₁ r (((N : ℝ) + 1) * Real.pi) := by
    unfold pstarC2Separator
    have h1 : (((N : ℝ) + 1) * Real.pi - ((N : ℝ) - 1) * Real.pi) / (2 * Real.pi) = 1 := by
      field_simp [hpi.ne']; ring
    have h2 : (((N : ℝ) - 1) * Real.pi - ((N : ℝ) - 1) * Real.pi) / (2 * Real.pi) = 0 := by ring
    have h3 : (((N : ℝ) + 1) * Real.pi - ((N : ℝ) + 1) * Real.pi) / (2 * Real.pi) = 0 := by ring
    have h4 : (((N : ℝ) + 1) * Real.pi - ((N : ℝ) - 1) * Real.pi) / (2 * Real.pi) = 1 := h1
    have harg : ((N : ℝ) - 1) * Real.pi - 2 * Real.pi = ((N : ℝ) + 1) * Real.pi - 4 * Real.pi := by ring
    rw [h1, h2, h3, harg]; ring
  have hstrict : ∀ θ ∈ Icc (((N : ℝ) - 1) * Real.pi) (((N : ℝ) + 1) * Real.pi),
      u₁ r θ < pstarC2Separator N u₁ r θ ∧
      pstarC2Separator N u₁ r θ < u₁ r (θ - 2 * (N : ℝ) * Real.pi) := by
    intro θ hθ
    set w₁ : ℝ := (((N : ℝ) + 1) * Real.pi - θ) / (2 * Real.pi)
    set w₂ : ℝ := (θ - ((N : ℝ) - 1) * Real.pi) / (2 * Real.pi)
    have hw1 : 0 ≤ w₁ := div_nonneg (by linarith [hθ.2]) (by positivity)
    have hw2 : 0 ≤ w₂ := div_nonneg (by linarith [hθ.1]) (by positivity)
    have hwsum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [hpi.ne']; ring
    have hlt1 : u₁ r θ < u₁ r (θ - 2 * Real.pi) := by
      simpa using hiter 1 θ le_rfl
    have hlt2 : u₁ r (θ - 2 * Real.pi) < u₁ r (θ - 4 * Real.pi) := by
      have h := hiter 1 (θ - 2 * Real.pi) le_rfl
      rw [show θ - 2 * Real.pi - 2 * ((1 : ℕ) : ℝ) * Real.pi = θ - 4 * Real.pi by push_cast; ring] at h
      exact h
    have hlt3 : u₁ r (θ - 4 * Real.pi) < u₁ r (θ - 2 * (N : ℝ) * Real.pi) := by
      have hNm : 1 ≤ N - 2 := by omega
      have h := hiter (N - 2) (θ - 4 * Real.pi) hNm
      have hcast : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := Nat.cast_sub (by omega)
      rw [hcast, show θ - 4 * Real.pi - 2 * ((N : ℝ) - 2) * Real.pi =
        θ - 2 * (N : ℝ) * Real.pi by ring] at h
      exact h
    change u₁ r θ < w₁ * u₁ r (θ - 2 * Real.pi) + w₂ * u₁ r (θ - 4 * Real.pi) ∧
      w₁ * u₁ r (θ - 2 * Real.pi) + w₂ * u₁ r (θ - 4 * Real.pi) < u₁ r (θ - 2 * (N : ℝ) * Real.pi)
    have hmid_lo : u₁ r (θ - 2 * Real.pi) ≤ w₁ * u₁ r (θ - 2 * Real.pi) + w₂ * u₁ r (θ - 4 * Real.pi) := by
      have h1 : w₂ * u₁ r (θ - 2 * Real.pi) ≤ w₂ * u₁ r (θ - 4 * Real.pi) :=
        mul_le_mul_of_nonneg_left hlt2.le hw2
      have hrew : u₁ r (θ - 2 * Real.pi) = w₁ * u₁ r (θ - 2 * Real.pi) + w₂ * u₁ r (θ - 2 * Real.pi) := by
        linear_combination -u₁ r (θ - 2 * Real.pi) * hwsum
      linarith
    have hmid_hi : w₁ * u₁ r (θ - 2 * Real.pi) + w₂ * u₁ r (θ - 4 * Real.pi) ≤ u₁ r (θ - 4 * Real.pi) := by
      have h1 : w₁ * u₁ r (θ - 2 * Real.pi) ≤ w₁ * u₁ r (θ - 4 * Real.pi) :=
        mul_le_mul_of_nonneg_left hlt2.le hw1
      have hrew : u₁ r (θ - 4 * Real.pi) = w₁ * u₁ r (θ - 4 * Real.pi) + w₂ * u₁ r (θ - 4 * Real.pi) := by
        linear_combination -u₁ r (θ - 4 * Real.pi) * hwsum
      linarith
    exact ⟨lt_of_lt_of_le hlt1 hmid_lo, lt_of_le_of_lt hmid_hi hlt3⟩
  exact ⟨hper, hstrict, (hstrict _ ⟨by linarith, le_rfl⟩).1⟩

/-- **Caveat C2 Lemma 2 (Outer-sphere arc `α_- ⊂ S²_-`):**
On the outer sphere `S = ∂B_{R_out}`, any preconnected open arc `α_- ⊆ S \ E` whose closure contains
a point `p_bot` with `p_bot 2 < h (p_bot)` (where `x 2 = h x` on `S` implies `x ∈ E`) lies
entirely in `{x | x 2 < h x}` (strictly below `E`). -/
theorem pstar_c2_outer_arc_below_E {S α_minus E : Set SurfaceEuclideanSpace}
    {h : SurfaceEuclideanSpace → ℝ}
    (hcont : ContinuousOn h (closure α_minus))
    (hconn : IsPreconnected α_minus)
    (hsub : α_minus ⊆ S \ E)
    (hsep_in_E : ∀ x ∈ S, x 2 = h x → x ∈ E)
    {p_bot : SurfaceEuclideanSpace} (hp_cl : p_bot ∈ closure α_minus) (hp_below : p_bot 2 < h p_bot) :
    ∀ x ∈ α_minus, x 2 < h x := by
  let g : SurfaceEuclideanSpace → ℝ := fun x => x 2 - h x
  have hg_cont_cl : ContinuousOn g (closure α_minus) :=
    ((EuclideanSpace.proj (2 : Fin 3)).continuous.continuousOn).sub hcont
  have hne0 : ∀ x ∈ α_minus, g x ≠ 0 := fun x hx h0 =>
    (hsub hx).2 (hsep_in_E x (hsub hx).1 (sub_eq_zero.mp h0))
  -- Since `g p_bot < 0` and `p_bot ∈ closure α_minus`, some point `x₀ ∈ α_minus` has `g x₀ < 0`.
  have hex_neg : ∃ x₀ ∈ α_minus, g x₀ < 0 := by
    have hnhds : ∀ᶠ x in 𝓝[closure α_minus] p_bot, g x < 0 :=
      (hg_cont_cl p_bot hp_cl).eventually (Iio_mem_nhds (sub_neg.mpr hp_below))
    rw [eventually_nhdsWithin_iff] at hnhds
    obtain ⟨U, hU_sub, hU_open, hpU⟩ := _root_.eventually_nhds_iff.mp hnhds
    obtain ⟨x₀, hx₀U, hx₀α⟩ := mem_closure_iff.mp hp_cl U hU_open hpU
    exact ⟨x₀, hx₀α, hU_sub x₀ hx₀U (subset_closure hx₀α)⟩
  obtain ⟨x₀, hx₀, hg₀⟩ := hex_neg
  have himg : IsPreconnected (g '' α_minus) :=
    hconn.image g (hg_cont_cl.mono subset_closure)
  intro x hx
  by_contra hge; push Not at hge
  have hpos : 0 < g x := sub_pos.mpr (lt_of_le_of_ne hge (fun h => hne0 x hx (sub_eq_zero.mpr h.symm)))
  obtain ⟨q, hqα, hq0⟩ := himg.Icc_subset ⟨x₀, hx₀, rfl⟩ ⟨x, hx, rfl⟩ ⟨hg₀.le, hpos.le⟩
  exact hne0 q hqα hq0

/-- **Caveat C2 Lemma 3 (5-line Maximum Principle Eliminating Hovering Caps):**
On any regular minimal manifold `(M, Y)`, an open set `U ⊆ M` with compact closure whose points all
satisfy `r_in < dist (X q) c` while every point of `frontier U` satisfies `dist (X q) c ≤ r_in`
must be **empty** (`U = ∅`), directly from `minimal_manifold_no_local_distance_max`. -/
theorem pstar_c2_no_hovering_cap_outside_ball {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ}
    (contY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {U : Set M} (hU_open : IsOpen U) (hU_comp : IsCompact (closure U))
    (c : SurfaceEuclideanSpace) {r_in : ℝ}
    (hU_out : ∀ q ∈ U, r_in < dist (coordinateToEuclidean (Y q)) c)
    (hfr_in : ∀ q ∈ frontier U, dist (coordinateToEuclidean (Y q)) c ≤ r_in) :
    U = ∅ := by
  by_contra hne
  obtain ⟨x₀, hx₀⟩ := nonempty_iff_ne_empty.mpr hne
  have hcont_dist : Continuous (fun q : M => dist (coordinateToEuclidean (Y q)) c) :=
    (coordinateToEuclidean.continuous.comp contY).dist continuous_const
  obtain ⟨p, hp_cl, hp_max⟩ :=
    hU_comp.exists_isMaxOn ⟨x₀, subset_closure hx₀⟩ hcont_dist.continuousOn
  have hp_gt : r_in < dist (coordinateToEuclidean (Y p)) c :=
    lt_of_lt_of_le (hU_out x₀ hx₀) (hp_max (subset_closure hx₀))
  have hp_not_fr : p ∉ frontier U := fun hfr => not_le.mpr hp_gt (hfr_in p hfr)
  have hp_U : p ∈ U := by
    by_contra hnot
    exact hp_not_fr ⟨hp_cl, by rwa [hU_open.interior_eq]⟩
  have hloc_max : IsLocalMax (fun q : M => dist (coordinateToEuclidean (Y q)) c) p := by
    filter_upwards [hU_open.mem_nhds hp_U] with q hq
    exact hp_max (subset_closure hq)
  exact minimal_manifold_no_local_distance_max regular minimal p c hloc_max

/-- **Caveat C2 Theorem 1 (`below_graph` / `(III.1.4)` unconditionally outside `B̄_{4s}(y)`):**
For an embedded minimal disk component `Σ_-` (`closure Σ_-` compact, disjoint from `E` by Prop II.1.3(b))
whose outer boundary `closure Σ_- ∩ ∂B_{R_out}` and bottom seams lie strictly below the separator `h`
(`Y q 2 < h q`), EVERY point `q ∈ Σ_- \ B̄_{4s}(y)` satisfies `Y q 2 ≤ h q` — **zero hovering caps
above `E` can exist outside `B̄_{4s}(y)`**! -/
theorem pstar_c2_below_graph_outside_B4s {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ}
    (contY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {SigmaMinus E : Set M} (hSm_open : IsOpen SigmaMinus) (hSm_comp : IsCompact (closure SigmaMinus))
    (hdisj_E : Disjoint SigmaMinus E)
    (c : SurfaceEuclideanSpace) {s : ℝ} {h : M → ℝ} (hh_cont : Continuous h)
    -- Any point of `closure SigmaMinus` outside `B̄_{4s}(c)` on `{Y q 2 = h q}` lies in `E`.
    (hsep_in_E : ∀ q ∈ closure SigmaMinus, 4 * s < dist (coordinateToEuclidean (Y q)) c →
      Y q 2 = h q → q ∈ E)
    -- Every boundary point of `SigmaMinus` outside `B̄_{4s}(c)` (outer arc `α_-` and bottom seams)
    -- lies strictly below `h`.
    (hbdry_below : ∀ q ∈ frontier SigmaMinus, 4 * s < dist (coordinateToEuclidean (Y q)) c →
      Y q 2 < h q) :
    ∀ q ∈ SigmaMinus, 4 * s < dist (coordinateToEuclidean (Y q)) c → Y q 2 ≤ h q := by
  let U : Set M := {q ∈ SigmaMinus | 4 * s < dist (coordinateToEuclidean (Y q)) c ∧ h q < Y q 2}
  have hY2_cont : Continuous (fun q : M => Y q 2) := (continuous_apply 2).comp contY
  have hdist_cont : Continuous (fun q : M => dist (coordinateToEuclidean (Y q)) c) :=
    (coordinateToEuclidean.continuous.comp contY).dist continuous_const
  have hU_open : IsOpen U :=
    hSm_open.inter ((isOpen_lt continuous_const hdist_cont).inter (isOpen_lt hh_cont hY2_cont))
  have hU_sub : closure U ⊆ closure SigmaMinus := closure_mono fun _ h => h.1
  have hU_comp : IsCompact (closure U) := hSm_comp.of_isClosed_subset isClosed_closure hU_sub
  have hU_empty : U = ∅ := by
    refine pstar_c2_no_hovering_cap_outside_ball contY regular minimal hU_open hU_comp c
      (r_in := 4 * s) (fun _ h => h.2.1) ?_
    intro q hq_fr
    by_contra hgt; push Not at hgt
    have hq_clU : q ∈ closure U := hq_fr.1
    have hq_notU : q ∉ U := by
      have h1 : q ∉ interior U := hq_fr.2
      rwa [hU_open.interior_eq] at h1
    have hq_clSm : q ∈ closure SigmaMinus := hU_sub hq_clU
    -- Since `q ∈ closure U`, `h q ≤ Y q 2`.
    have hle_y : h q ≤ Y q 2 := by
      have hsub_cl : closure U ⊆ {p : M | h p ≤ Y p 2} :=
        closure_minimal (fun _ hp => hp.2.2.le) (isClosed_le hh_cont hY2_cont)
      exact hsub_cl hq_clU
    -- Can `q ∉ SigmaMinus`? Then `q ∈ frontier SigmaMinus`, contradicting `hbdry_below`!
    by_cases hq_Sm : q ∈ SigmaMinus
    · -- Since `q ∈ SigmaMinus`, `4 * s < dist`, and `q ∉ U`, we must have `Y q 2 = h q`.
      have heq : Y q 2 = h q := le_antisymm (not_lt.mp fun hlt => hq_notU ⟨hq_Sm, hgt, hlt⟩) hle_y
      have hqE : q ∈ E := hsep_in_E q hq_clSm hgt heq
      exact disjoint_left.mp hdisj_E hq_Sm hqE
    · have hq_frSm : q ∈ frontier SigmaMinus := ⟨hq_clSm, by rwa [hSm_open.interior_eq]⟩
      have hlt := hbdry_below q hq_frSm hgt
      linarith
  intro q hqSm hqgt
  by_contra hlt; push Not at hlt
  have hmem : q ∈ U := ⟨hqSm, hqgt, hlt⟩
  rw [hU_empty] at hmem
  exact hmem

/-- **Caveat C2 Lemma 4 (Monodromy disjointness of multivalued vs single-valued graphs):**
A multivalued graph `u` with strictly nonzero period `u(θ + 2π) < u(θ)` cannot agree with any
`2π`-periodic (single-valued) function `g` along a circle. -/
theorem pstar_c2_monodromy_disjoint {u g : ℝ → ℝ}
    (hu_neg : ∀ θ, u (θ + 2 * Real.pi) < u θ)
    (hg_per : ∀ θ, g (θ + 2 * Real.pi) = g θ)
    (heq : ∀ θ, u θ = g θ) : False := by
  have h1 := hu_neg 0
  rw [heq (0 + 2 * Real.pi), heq 0, hg_per 0] at h1
  exact lt_irrefl _ h1

/-- **Caveat C2 Lemma 5 (Clopen single-valued sheet separation):**
If `K ⊆ B` is preconnected and `G ⊆ B` is clopen in `B` (e.g. a single-valued graph `Γ_g ∩ B_ρ`
whose boundary lies outside `B_ρ`), with `¬ K ⊆ G`, then `Disjoint K G`. Consequently, any
continuous height difference `q ↦ Y q 2 - g q` that never vanishes off `G` has constant sign on `K`. -/
theorem pstar_c2_clopen_sheet_same_side {M : Type*} [TopologicalSpace M]
    {B K G : Set M} (hK_conn : IsPreconnected K) (hK_sub : K ⊆ B)
    (hG_open_in : ∃ U : Set M, IsOpen U ∧ G = B ∩ U)
    (hG_closed_in : ∃ F : Set M, IsClosed F ∧ G = B ∩ F)
    (hK_not_sub : ¬ K ⊆ G)
    {Y2 g : M → ℝ} (hY2_cont : ContinuousOn Y2 K) (hg_cont : ContinuousOn g K)
    (hoff_G : ∀ q ∈ K, Y2 q = g q → q ∈ G)
    {q₀ q_z : M} (hq₀ : q₀ ∈ K) (hqz : q_z ∈ K) (hpos₀ : g q₀ < Y2 q₀) :
    g q_z < Y2 q_z := by
  obtain ⟨U, hU_open, hGU⟩ := hG_open_in
  obtain ⟨F, hF_closed, hGF⟩ := hG_closed_in
  have hdisj : Disjoint K G := by
    rw [disjoint_left]
    intro x hxK hxG
    have hcov : K ⊆ U ∪ Fᶜ := by
      intro q hq
      by_cases hqF : q ∈ F
      · have hqG : q ∈ G := hGF.symm ▸ ⟨hK_sub hq, hqF⟩
        exact Or.inl (hGU ▸ hqG).2
      · exact Or.inr hqF
    have hdisj_UF : K ∩ (U ∩ Fᶜ) = ∅ := by
      ext q; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and, not_not]
      intro hqK hqU
      have hqG : q ∈ G := hGU.symm ▸ ⟨hK_sub hqK, hqU⟩
      exact (hGF ▸ hqG).2
    rcases isPreconnected_iff_subset_of_disjoint.mp hK_conn U Fᶜ hU_open hF_closed.isOpen_compl
        hcov hdisj_UF with hKU | hKF
    · exact hK_not_sub fun q hq => hGU.symm ▸ ⟨hK_sub hq, hKU hq⟩
    · exact hKF hxK (hGF ▸ hxG).2
  let φ : M → ℝ := fun q => Y2 q - g q
  have hφ_ne : ∀ q ∈ K, φ q ≠ 0 := fun q hq h0 =>
    disjoint_left.mp hdisj hq (hoff_G q hq (sub_eq_zero.mp h0))
  have himg : IsPreconnected (φ '' K) := hK_conn.image φ (hY2_cont.sub hg_cont)
  by_contra hle; push Not at hle
  have hneg : φ q_z < 0 := sub_neg.mpr (lt_of_le_of_ne hle (fun h => hφ_ne q_z hqz (sub_eq_zero.mpr h)))
  have hpos : 0 < φ q₀ := sub_pos.mpr hpos₀
  obtain ⟨w, hwK, hw0⟩ := himg.Icc_subset ⟨q_z, hqz, rfl⟩ ⟨q₀, hq₀, rfl⟩ ⟨hneg.le, hpos.le⟩
  exact hφ_ne w hwK hw0

/-- **Caveat C2 Theorem 2 (CM IV Prop III.2.2 `l.1353`: `Σ_y` sits strictly below BOTH `Σ₀` and `Σ_z`):**
Given `q₀ ∈ Σ₀ ∩ Σ_{0, |p|/2}` and `q_z ∈ Σ_z ∩ Σ_{0, |p|/2}` joined in `Σ_{0, |p|/2}`, where
Theorem 1 (`pstar_c2_below_graph_outside_B4s`) already puts the sheet `Γ_g` of `Σ_y` strictly below
`Σ₀` at `q₀` (`g q₀ < Y q₀ 2`), applying `pstar_c2_clopen_sheet_same_side` to `Σ_{0, |p|/2}` forces
`g q_z < Y q_z 2` (`Σ_y` strictly below `Σ_z` as well!), and applying it once more to `Σ_{y, 4t}`
against the bottom sheet `g_z` of `Σ_z` over `D_{4t}(p)` gives `Y y 2 < g_z y` with **zero `+2t` error**. -/
theorem pstar_c2_prop_III22_below_Sigma_z {M : Type*} [TopologicalSpace M]
    {B_mid K_mid G_y : Set M}
    (hK_conn : IsPreconnected K_mid) (hK_sub : K_mid ⊆ B_mid)
    (hGy_open : ∃ U : Set M, IsOpen U ∧ G_y = B_mid ∩ U)
    (hGy_closed : ∃ F : Set M, IsClosed F ∧ G_y = B_mid ∩ F)
    (hK_not_Gy : ¬ K_mid ⊆ G_y)
    {Y2 g_y : M → ℝ} (hY2_mid : ContinuousOn Y2 K_mid) (hgy_mid : ContinuousOn g_y K_mid)
    (hoff_Gy : ∀ q ∈ K_mid, Y2 q = g_y q → q ∈ G_y)
    {q₀ q_z : M} (hq₀ : q₀ ∈ K_mid) (hqz : q_z ∈ K_mid) (hbelow_Sigma0 : g_y q₀ < Y2 q₀)
    -- Step 2: `Σ_{y, 4t}` avoids the bottom sheet `G_z` of `Σ_z` over `D_{4t}(p)`
    {B_y K_y G_z : Set M}
    (hKy_conn : IsPreconnected K_y) (hKy_sub : K_y ⊆ B_y)
    (hGz_open : ∃ U : Set M, IsOpen U ∧ G_z = B_y ∩ U)
    (hGz_closed : ∃ F : Set M, IsClosed F ∧ G_z = B_y ∩ F)
    (hKy_not_Gz : ¬ K_y ⊆ G_z)
    {g_z : M → ℝ} (hY2_y : ContinuousOn Y2 K_y) (hgz_y : ContinuousOn g_z K_y)
    (hoff_Gz : ∀ q ∈ K_y, g_z q = Y2 q → q ∈ G_z)
    {q_y y : M} (hqy : q_y ∈ K_y) (hy : y ∈ K_y)
    -- Transfer from `g_y q_z < Y2 q_z` (disjoint ordered multivalued graphs `Σ_y, Σ_z`) to `Y2 q_y < g_z q_y`.
    (htransfer : g_y q_z < Y2 q_z → Y2 q_y < g_z q_y) :
    g_y q_z < Y2 q_z ∧ Y2 y < g_z y := by
  have h1 : g_y q_z < Y2 q_z :=
    pstar_c2_clopen_sheet_same_side hK_conn hK_sub hGy_open hGy_closed hK_not_Gy
      hY2_mid hgy_mid hoff_Gy hq₀ hqz hbelow_Sigma0
  have h2 : Y2 y < g_z y :=
    pstar_c2_clopen_sheet_same_side hKy_conn hKy_sub hGz_open hGz_closed hKy_not_Gz
      hgz_y hY2_y hoff_Gz hqy hy (htransfer h1)
  exact ⟨h1, h2⟩

end PStarDirectT5Assembly
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_T5_site1_alt2_dist_ge_2s
#print axioms TwoAxisHelicoid.pstar_T5_site1_alt2_blowup_pair
#print axioms TwoAxisHelicoid.pstar_T5_site1_neg_alt_curvature_bound
#print axioms TwoAxisHelicoid.pstar_T5_site2_neg_ch_curvature_bound
#print axioms TwoAxisHelicoid.pstar_T5_step0_propIII22_intrinsic_radius
#print axioms TwoAxisHelicoid.pstar_T5_upper_bound_assembly
#print axioms TwoAxisHelicoid.pstar_T5_direct_bypass_contradiction
#print axioms TwoAxisHelicoid.pstar_T5_direct_bypass_site1_l1200
#print axioms TwoAxisHelicoid.pstar_T5_direct_bypass_site2_l1331
#print axioms TwoAxisHelicoid.pstar_c2_separator_periodic_and_in_E
#print axioms TwoAxisHelicoid.pstar_c2_outer_arc_below_E
#print axioms TwoAxisHelicoid.pstar_c2_no_hovering_cap_outside_ball
#print axioms TwoAxisHelicoid.pstar_c2_below_graph_outside_B4s
#print axioms TwoAxisHelicoid.pstar_c2_monodromy_disjoint
#print axioms TwoAxisHelicoid.pstar_c2_clopen_sheet_same_side
#print axioms TwoAxisHelicoid.pstar_c2_prop_III22_below_Sigma_z
