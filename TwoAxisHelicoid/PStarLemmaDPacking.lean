import TwoAxisHelicoid.PStarLocalizedL1
import TwoAxisHelicoid.HalfStablePacking
import TwoAxisHelicoid.PStarTopology

/-!
# `$S$-only` Lemma D, Part 1: Dyadic Shell Packing (`VB^{(0)}`, `VB^{(1)}`, `VB^{(2)}`)

Formalizes `pstar-hnb-resolution.md` §3.2–3.3 and §4 Step 3.4 (eliminating `(H-nb)` unconditionally
via Slab Screening on the controlled subsurface `S`):

* **Scale ratios & boundary-distance checks (`pstar_lemmaD_shell_scale_bounds`,
  `pstar_lemmaD_check1_dist_to_bdry`, `pstar_lemmaD_check2_away_from_collar`)**:
  continuous scales `ρ₁(x) = c₄ |x| / C̄₁`, `ρ₂(x) = c₂ |x| / C̄₁`, dyadic shell comparison
  `ρ₁^{(k)} ≤ ρ₁(x) ≤ 2 ρ₁^{(k)}`, and the `dist_S(·, ∂S) ≥ 20 ρ₂(·)` checks via `Fact T6`.
* **Inner-collar packing `VB^{(0)}` (`pstar_lemmaD_area_disjoint_card_le`,
  `pstar_lemmaD_VB0_packing`)**:
  packs maximal `ℬ_{ρ₁^{(0)}}`-separated sets in the bounded-area inner collar of Direct T5.
* **Lemma 3.1: `VB^{(1)} ∩ A_k` packing (`pstar_lemmaD_VB1_halfball_disjoint`,
  `pstar_lemmaD_VB1_shell_packing`)**:
  quarter-ball exclusion in `B^+_{y_a}` plus 3D volume packing (`disjoint_balls_card_le`) yields
  `ν₁(k) ≤ (64 C̄₁ / c₄)³`.
* **Lemma 3.2: `VB^{(2)} ∩ A_k` packing (`pstar_lemmaD_convex_wedge`,
  `pstar_lemmaD_greedy_ratio_le_256`, `pstar_lemmaD_chord_arc_disjoint_sheets`,
  `pstar_lemmaD_VB2_patch_card_le_two`, `pstar_lemmaD_planar_cover_card_le`,
  `pstar_lemmaD_VB2_shell_packing`, `pstar_lemmaD_total_shell_packing`)**:
  convex-wedge connected collar patches `C_p`, greedy `7 ρ₁^{(k)}`-separation (`|I_p| ≤ 256 |J_p|`),
  CM II (2.9) sheet disjointness (`ℬ_{2 ρ₂^{(k)}}`), and `pstar_slab_screening_at_most_two`
  yielding `|J_p| ≤ 2`, hence `ν₂(k) ≤ 1024 (24 C̄₁ / c₄)²` uniformly across all dyadic shells.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarLemmaDPacking
open Set Complex Real Metric Function Topology Filter MeasureTheory
open scoped Topology ENNReal

/-! ## §3.2: Scale definitions, shell comparability, and boundary distance checks -/

/-- Continuous variable scale `c * r / C̄₁`. -/
def pstarLemmaDScale (c C₁bar r : ℝ) : ℝ := c * r / C₁bar

/-- Coordinate edge-collar opening angle `θ₀ = 80 c₂ / C̄₁`. -/
def pstarLemmaDEdgeAngle (c₂ C₁bar : ℝ) : ℝ := 80 * c₂ / C₁bar

/-- Dyadic shell scale `c * 2^(k - 1) / C̄₁` on the shell `A_k = {2^(k-1) ≤ |x| ≤ 2^k}`. -/
def pstarLemmaDShellRadius (c C₁bar : ℝ) (k : ℤ) : ℝ := c * (2 : ℝ) ^ (k - 1) / C₁bar

/-- Uniform per-shell packing constant for `VB^{(1)} ∩ A_k`. -/
def pstarLemmaDVB1ShellConst (c₄ C₁bar : ℝ) : ℕ :=
  Nat.floor ((64 * C₁bar / c₄) ^ 3)

/-- Uniform planar cover constant for one coordinate collar sheet on shell `A_k`. -/
def pstarLemmaDCollarCoverConst (c₄ C₁bar : ℝ) : ℕ :=
  Nat.floor ((24 * C₁bar / c₄) ^ 2)

/-- Uniform per-shell packing constant for `VB^{(2)} ∩ A_k`. -/
def pstarLemmaDVB2ShellConst (c₄ C₁bar : ℝ) : ℕ :=
  1024 * pstarLemmaDCollarCoverConst c₄ C₁bar

/-- Combined per-shell packing constant `ν₁(k) + ν₂(k) ≤ C_pack(c₄, C̄₁)`. -/
def pstarLemmaDShellPackBound (c₄ C₁bar : ℝ) : ℕ :=
  pstarLemmaDVB1ShellConst c₄ C₁bar + pstarLemmaDVB2ShellConst c₄ C₁bar

/-- On the dyadic shell `A_k = {2^(k-1) ≤ r ≤ 2^k}`, `ρ^{(k)} ≤ ρ(r) ≤ 2 ρ^{(k)}`. -/
theorem pstar_lemmaD_shell_scale_bounds {c C₁bar r : ℝ} {k : ℤ}
    (hc : 0 < c) (hC₁ : 0 < C₁bar)
    (hr_lo : (2 : ℝ) ^ (k - 1) ≤ r) (hr_hi : r ≤ (2 : ℝ) ^ k) :
    pstarLemmaDShellRadius c C₁bar k ≤ pstarLemmaDScale c C₁bar r ∧
    pstarLemmaDScale c C₁bar r ≤ 2 * pstarLemmaDShellRadius c C₁bar k := by
  unfold pstarLemmaDShellRadius pstarLemmaDScale
  have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by ring]
    rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
  constructor
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr_lo hc.le) hC₁.le
  · rw [show 2 * (c * (2 : ℝ) ^ (k - 1) / C₁bar) = c * (2 * (2 : ℝ) ^ (k - 1)) / C₁bar by ring,
      ← hpow]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr_hi hc.le) hC₁.le

/-- Scale-ratio compatibility inequalities from `pstar-hnb-resolution.md` §3.2. -/
theorem pstar_lemmaD_c4_bounds {c₂ c₄ C₀ ρ₀ δ : ℝ}
    (hc₂ : 0 < c₂) (hC₀ : 0 < C₀) (hρ₀ : 0 < ρ₀) (hδ : 0 < δ)
    (hc₄ : c₄ ≤ (c₂ / 64) * min 1 (min (ρ₀ / (12 * C₀)) (δ / (4 * C₀)))) :
    64 * c₄ ≤ c₂ ∧ C₀ * (c₄ / c₂) ≤ ρ₀ / 4 ∧ C₀ * (c₄ / c₂) ≤ δ := by
  have hm1 : c₄ ≤ c₂ / 64 := by
    have h1 := hc₄.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
    linarith
  have hm2 : c₄ ≤ (c₂ / 64) * (ρ₀ / (12 * C₀)) :=
    hc₄.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by positivity))
  have hm3 : c₄ ≤ (c₂ / 64) * (δ / (4 * C₀)) :=
    hc₄.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by positivity))
  refine ⟨by linarith, ?_, ?_⟩
  · have hdiv : c₄ / c₂ ≤ ρ₀ / (768 * C₀) := by
      rw [div_le_iff₀ hc₂]
      calc c₄ ≤ (c₂ / 64) * (ρ₀ / (12 * C₀)) := hm2
        _ = ρ₀ / (768 * C₀) * c₂ := by ring
    have hmul := mul_le_mul_of_nonneg_left hdiv hC₀.le
    have heq : C₀ * (ρ₀ / (768 * C₀)) = ρ₀ / 768 := by field_simp [hC₀.ne']
    linarith
  · have hdiv : c₄ / c₂ ≤ δ / (256 * C₀) := by
      rw [div_le_iff₀ hc₂]
      calc c₄ ≤ (c₂ / 64) * (δ / (4 * C₀)) := hm3
        _ = δ / (256 * C₀) * c₂ := by ring
    have hmul := mul_le_mul_of_nonneg_left hdiv hC₀.le
    have heq : C₀ * (δ / (256 * C₀)) = δ / 256 := by field_simp [hC₀.ne']
    linarith

/-- **Distance Check 1 (`pstar-hnb-resolution.md` §3.2):**
Every `x ∈ Σ₀' ∩ (B_{C₂ r₀/2} \ B_{8 C_b r₀})` (`C_b ≥ 2`, `c₂ / C̄₁ ≤ 1 / 40`) has distance
`≥ (3 / 4) ‖x‖ ≥ 20 ρ₂(x)` to `∂B_{C₂ r₀}`, to `B̄_{2 C_b r₀}`, and across any cone sheet `Σ_i`
from `θ = 2π` to `θ = -2π`. -/
theorem pstar_lemmaD_check1_dist_to_bdry {L r₀ C_b C₂ c₂ C₁bar : ℝ}
    (hL : 0 ≤ L) (hr₀ : 0 < r₀) (hCb : 2 ≤ C_b)
    (hc₂_ratio : c₂ / C₁bar ≤ 1 / 40)
    {X : ℝ → SurfaceEuclideanSpace}
    (hlip : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (X s) (X t) ≤ |s - t|)
    (hx_lo : 8 * C_b * r₀ ≤ ‖X 0‖) (hx_hi : ‖X 0‖ ≤ C₂ * r₀ / 2)
    (hreach :
      C₂ * r₀ ≤ ‖X L‖ ∨
      (∃ t₀ ∈ Icc 0 L, ‖X t₀‖ ≤ 2 * C_b * r₀) ∨
      (∃ t₁ t₂ : ℝ, ∃ ρ θ : ℝ → ℝ,
        0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ L ∧
        ContinuousOn θ (Icc t₁ t₂) ∧
        (∀ s ∈ Icc t₁ t₂, 0 ≤ ρ s) ∧
        (∀ s ∈ Icc t₁ t₂, |X s 2| ≤ ρ s) ∧
        θ t₁ = 2 * Real.pi ∧ θ t₂ = -2 * Real.pi ∧
        (∀ s ∈ Icc t₁ t₂, X s 0 = ρ s * Real.cos (θ s) ∧ X s 1 = ρ s * Real.sin (θ s)))) :
    20 * pstarLemmaDScale c₂ C₁bar ‖X 0‖ ≤ (3 / 4) * ‖X 0‖ ∧ (3 / 4) * ‖X 0‖ ≤ L := by
  have h20 : 20 * pstarLemmaDScale c₂ C₁bar ‖X 0‖ ≤ (3 / 4) * ‖X 0‖ := by
    unfold pstarLemmaDScale
    have hnorm : 0 ≤ ‖X 0‖ := norm_nonneg _
    have h1 : 20 * (c₂ * ‖X 0‖ / C₁bar) = 20 * (c₂ / C₁bar) * ‖X 0‖ := by ring
    rw [h1]
    nlinarith
  refine ⟨h20, ?_⟩
  have hT6 := pstar_T6_intrinsic_distance_bounds (r₀ := r₀) (C₂ := C₂) hL hr₀.le hlip
  rcases hreach with hout | (⟨t₀, ht₀, hin⟩ | hcross)
  · have := hT6.1 hout; linarith
  · have h1 := hlip 0 (left_mem_Icc.mpr hL) t₀ ht₀
    rw [abs_of_nonpos (by linarith [ht₀.1]), neg_sub] at h1
    have h2 : ‖X 0‖ - ‖X t₀‖ ≤ dist (X 0) (X t₀) := by
      rw [dist_eq_norm]; exact norm_sub_norm_le (X 0) (X t₀)
    linarith [ht₀.2]
  · have h1 := hT6.2 (Or.inr hcross)
    have h4 : 4 * r₀ ≤ (1 / 4) * ‖X 0‖ := by nlinarith
    linarith

/-- **Distance Check 2 (`pstar-hnb-resolution.md` §3.2):**
Every point `y = X 0` on a cone sheet `{|x₃| ≤ ρ}` outside the coordinate edge collar
(`θ(0) ≥ -2π + θ₀`, `θ₀ = 80 c₂ / C̄₁ ≤ π / 2`) satisfies `dist_S(y, e_i^{top}) ≥ 20 ρ₂(y)`. -/
theorem pstar_lemmaD_check2_away_from_collar {L c₂ C₁bar ρ₀ : ℝ}
    (hL : 0 ≤ L) (hc₂ : 0 < c₂) (hC₁ : 0 < C₁bar) (hρ₀ : 0 < ρ₀)
    (hc₂_ratio : c₂ / C₁bar ≤ 1 / 60)
    {X : ℝ → SurfaceEuclideanSpace} {ρ θ : ℝ → ℝ}
    (hlip : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (X s) (X t) ≤ |s - t|)
    (hρ_init : ρ 0 = ρ₀) (hcone0 : |X 0 2| ≤ ρ₀)
    (hproj0 : X 0 0 = ρ 0 * Real.cos (θ 0) ∧ X 0 1 = ρ 0 * Real.sin (θ 0))
    (hreach :
      (∃ t₀ ∈ Icc 0 L, 0 ≤ ρ t₀ ∧ ρ t₀ ≤ ρ₀ / 2 ∧
        X t₀ 0 = ρ t₀ * Real.cos (θ t₀) ∧ X t₀ 1 = ρ t₀ * Real.sin (θ t₀)) ∨
      (ContinuousOn θ (Icc 0 L) ∧
        (∀ s ∈ Icc 0 L, ρ₀ / 2 ≤ ρ s) ∧
        (∀ s ∈ Icc 0 L, X s 0 = ρ s * Real.cos (θ s) ∧ X s 1 = ρ s * Real.sin (θ s)) ∧
        -2 * Real.pi + pstarLemmaDEdgeAngle c₂ C₁bar ≤ θ 0 ∧ θ L = -2 * Real.pi)) :
    20 * pstarLemmaDScale c₂ C₁bar ‖X 0‖ ≤ L := by
  have hnorm0_sq : ‖X 0‖ ^ 2 ≤ 2 * ρ₀ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, hproj0.1, hproj0.2, hρ_init]
    have hcs := Real.cos_sq_add_sin_sq (θ 0)
    have hsq2 : X 0 2 ^ 2 ≤ ρ₀ ^ 2 := by
      rw [← sq_abs (X 0 2)]; exact pow_le_pow_left₀ (abs_nonneg _) hcone0 2
    nlinarith [show (ρ₀ * Real.cos (θ 0)) ^ 2 + (ρ₀ * Real.sin (θ 0)) ^ 2 =
        ρ₀ ^ 2 * (Real.cos (θ 0) ^ 2 + Real.sin (θ 0) ^ 2) by ring]
  have hnorm0_le : ‖X 0‖ ≤ Real.sqrt 2 * ρ₀ := by
    have hsq : ‖X 0‖ ^ 2 ≤ (Real.sqrt 2 * ρ₀) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact hnorm0_sq
    nlinarith [norm_nonneg (X 0), mul_nonneg (Real.sqrt_nonneg 2) hρ₀.le]
  have hhoriz_le : ∀ s ∈ Icc 0 L,
      Real.sqrt ((X 0 0 - X s 0) ^ 2 + (X 0 1 - X s 1) ^ 2) ≤ s := by
    intro s hs
    have hd := hlip 0 (left_mem_Icc.mpr hL) s hs
    rw [abs_of_nonpos (by linarith [hs.1]), neg_sub, sub_zero] at hd
    have hsq : (X 0 0 - X s 0) ^ 2 + (X 0 1 - X s 1) ^ 2 ≤ dist (X 0) (X s) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (X 0 2 - X s 2)]
    exact (Real.sqrt_le_iff.mpr ⟨dist_nonneg, hsq⟩).trans hd
  rcases hreach with ⟨t₀, ht₀, hρt_nn, hρt_le, hp0, hp1⟩ | ⟨hθ_cont, hρ_ge, hproj, hθ_start, hθ_end⟩
  · -- Radial drop case: `ρ(t₀) ≤ ρ₀ / 2` costs at least `ρ₀ / 2`.
    have hsq : (ρ₀ - ρ t₀) ^ 2 ≤ (X 0 0 - X t₀ 0) ^ 2 + (X 0 1 - X t₀ 1) ^ 2 := by
      rw [hproj0.1, hproj0.2, hρ_init, hp0, hp1]
      have hcs0 := Real.cos_sq_add_sin_sq (θ 0)
      have hcs1 := Real.cos_sq_add_sin_sq (θ t₀)
      have hcos_le : Real.cos (θ 0 - θ t₀) ≤ 1 := Real.cos_le_one _
      rw [Real.cos_sub] at hcos_le
      have hid : (ρ₀ * Real.cos (θ 0) - ρ t₀ * Real.cos (θ t₀)) ^ 2 +
          (ρ₀ * Real.sin (θ 0) - ρ t₀ * Real.sin (θ t₀)) ^ 2 =
          ρ₀ ^ 2 * (Real.cos (θ 0) ^ 2 + Real.sin (θ 0) ^ 2) +
          ρ t₀ ^ 2 * (Real.cos (θ t₀) ^ 2 + Real.sin (θ t₀) ^ 2) -
          2 * ρ₀ * ρ t₀ * (Real.cos (θ 0) * Real.cos (θ t₀) + Real.sin (θ 0) * Real.sin (θ t₀)) := by ring
      rw [hid, hcs0, hcs1]
      nlinarith [mul_nonneg hρ₀.le hρt_nn]
    have hdrop : ρ₀ / 2 ≤ t₀ := by
      have h1 : ρ₀ / 2 ≤ Real.sqrt ((X 0 0 - X t₀ 0) ^ 2 + (X 0 1 - X t₀ 1) ^ 2) :=
        Real.le_sqrt_of_sq_le (by nlinarith)
      exact h1.trans (hhoriz_le t₀ ht₀)
    have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
      have : (Real.sqrt 2) ^ 2 < (3 / 2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    unfold pstarLemmaDScale
    have hrew : 20 * (c₂ * ‖X 0‖ / C₁bar) = 20 * (c₂ / C₁bar) * ‖X 0‖ := by ring
    rw [hrew]
    nlinarith [ht₀.2, norm_nonneg (X 0)]
  · -- Angular crossing case: `θ` crosses `θ₀ = 80 c₂ / C̄₁` at radius `≥ ρ₀ / 2`.
    set θ₀ := pstarLemmaDEdgeAngle c₂ C₁bar
    have hθ₀_pos : 0 < θ₀ := by unfold θ₀ pstarLemmaDEdgeAngle; positivity
    have hθ₀_le : θ₀ ≤ 4 / 3 := by
      unfold θ₀ pstarLemmaDEdgeAngle
      have : 80 * c₂ / C₁bar = 80 * (c₂ / C₁bar) := by ring
      linarith
    have hhalf_mem : θ₀ / 2 ∈ Icc (0 : ℝ) (Real.pi / 2) := ⟨by linarith, by linarith [Real.pi_gt_three]⟩
    have hsin_ge : θ₀ / Real.pi ≤ Real.sin (θ₀ / 2) := by
      have h := Real.mul_le_sin hhalf_mem.1 hhalf_mem.2
      linarith [show 2 / Real.pi * (θ₀ / 2) = θ₀ / Real.pi by field_simp [Real.pi_pos.ne']]
    obtain ⟨tStar, htStar, hθStar⟩ := intermediate_value_Icc' hL hθ_cont
      (show θ 0 - θ₀ ∈ Icc (θ L) (θ 0) by rw [hθ_end]; constructor <;> linarith)
    have hρStar_ge : ρ₀ / 2 ≤ ρ tStar := hρ_ge tStar htStar
    have hsq : (Real.sqrt 2 * ρ₀ * Real.sin (θ₀ / 2)) ^ 2 ≤
        (X 0 0 - X tStar 0) ^ 2 + (X 0 1 - X tStar 1) ^ 2 := by
      rw [(hproj 0 (left_mem_Icc.mpr hL)).1, (hproj 0 (left_mem_Icc.mpr hL)).2, hρ_init,
        (hproj tStar htStar).1, (hproj tStar htStar).2]
      have hcs0 := Real.cos_sq_add_sin_sq (θ 0)
      have hcs1 := Real.cos_sq_add_sin_sq (θ tStar)
      have hcos_sub : Real.cos (θ 0) * Real.cos (θ tStar) + Real.sin (θ 0) * Real.sin (θ tStar) =
          Real.cos θ₀ := by
        rw [← Real.cos_sub, hθStar, sub_sub_cancel]
      have hcos_half : 1 - Real.cos θ₀ = 2 * Real.sin (θ₀ / 2) ^ 2 := by
        have h := Real.cos_two_mul' (θ₀ / 2)
        have hcs := Real.cos_sq_add_sin_sq (θ₀ / 2)
        rw [show 2 * (θ₀ / 2) = θ₀ by ring] at h
        linarith
      have hid : (ρ₀ * Real.cos (θ 0) - ρ tStar * Real.cos (θ tStar)) ^ 2 +
          (ρ₀ * Real.sin (θ 0) - ρ tStar * Real.sin (θ tStar)) ^ 2 =
          (ρ₀ - ρ tStar) ^ 2 + 2 * ρ₀ * ρ tStar * (1 - Real.cos θ₀) := by
        rw [← hcos_sub]
        linear_combination ρ₀ ^ 2 * hcs0 + ρ tStar ^ 2 * hcs1
      rw [hid, hcos_half, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      have hterm : 2 * ρ₀ ^ 2 * Real.sin (θ₀ / 2) ^ 2 ≤ 2 * ρ₀ * ρ tStar * (2 * Real.sin (θ₀ / 2) ^ 2) := by
        have h1 : ρ₀ ^ 2 ≤ 2 * ρ₀ * ρ tStar := by nlinarith
        have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * Real.sin (θ₀ / 2) ^ 2 by positivity)
        linarith
      linarith [sq_nonneg (ρ₀ - ρ tStar)]
    have hchord : Real.sqrt 2 * ρ₀ * Real.sin (θ₀ / 2) ≤ tStar := by
      have h1 : Real.sqrt 2 * ρ₀ * Real.sin (θ₀ / 2) ≤
          Real.sqrt ((X 0 0 - X tStar 0) ^ 2 + (X 0 1 - X tStar 1) ^ 2) :=
        Real.le_sqrt_of_sq_le hsq
      exact h1.trans (hhoriz_le tStar htStar)
    have hstep1 : ‖X 0‖ * (θ₀ / Real.pi) ≤ Real.sqrt 2 * ρ₀ * Real.sin (θ₀ / 2) :=
      mul_le_mul hnorm0_le hsin_ge (by positivity [Real.pi_pos]) (by positivity)
    have hstep2 : 20 * pstarLemmaDScale c₂ C₁bar ‖X 0‖ ≤ ‖X 0‖ * (θ₀ / Real.pi) := by
      unfold pstarLemmaDScale θ₀ pstarLemmaDEdgeAngle
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have hfrac : 20 * (c₂ / C₁bar) ≤ (80 * c₂ / C₁bar) / Real.pi := by
        rw [le_div_iff₀ Real.pi_pos]
        have hpos : 0 < c₂ / C₁bar := div_pos hc₂ hC₁
        nlinarith [show 80 * c₂ / C₁bar = 80 * (c₂ / C₁bar) by ring]
      have hrew : 20 * (c₂ * ‖X 0‖ / C₁bar) = ‖X 0‖ * (20 * (c₂ / C₁bar)) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hfrac (norm_nonneg _)
    linarith [htStar.2]

/-! ## General Area Packing and Inner-Collar `VB^{(0)}` Packing (§4 Step 3.4) -/

/-- **Abstract measure packing bound:** pairwise disjoint measurable sets of measure `≥ a_min > 0`
inside a region of measure `≤ A_tot` number at most `A_tot / a_min`. -/
theorem pstar_lemmaD_area_disjoint_card_le {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) {F : Finset ι} {B : ι → Set X} {U : Set X} {a_min A_tot : ℝ}
    (hA_nn : 0 ≤ A_tot)
    (hmeas : ∀ i ∈ F, MeasurableSet (B i))
    (hdisj : (F : Set ι).PairwiseDisjoint B)
    (hsub : ∀ i ∈ F, B i ⊆ U)
    (hlow : ∀ i ∈ F, ENNReal.ofReal a_min ≤ μ (B i))
    (hhigh : μ U ≤ ENNReal.ofReal A_tot) :
    (F.card : ℝ) * a_min ≤ A_tot := by
  have hunion_le : (∑ i ∈ F, μ (B i)) ≤ ENNReal.ofReal A_tot := by
    rw [← measure_biUnion_finset hdisj hmeas]
    exact (measure_mono (iUnion₂_subset hsub)).trans hhigh
  have hsum_low : ENNReal.ofReal ((F.card : ℝ) * a_min) ≤ ∑ i ∈ F, μ (B i) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← nsmul_eq_mul,
      ← Finset.sum_const]
    exact Finset.sum_le_sum hlow
  exact (ENNReal.ofReal_le_ofReal_iff hA_nn).mp (hsum_low.trans hunion_le)

/-- **Inner-collar packing (`VB^{(0)}`, `pstar-hnb-resolution.md` §4 Step 3.4):**
Given an area upper bound `C_in * s²` on the enlarged inner collar and a lower bound
`c₀ * (ρ₁^{(0)})²` on each `ℬ_{ρ₁^{(0)}}`-ball, there exists a maximal separated family
`F₀ ⊆ VB^{(0)}` with `F₀.card ≤ ⌊C_in * s² / (c₀ * (ρ₁^{(0)})²)⌋₊`. -/
theorem pstar_lemmaD_VB0_packing {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {VB₀ U_col : Set X} {B : X → Set X} {close : X → X → Prop} {s ρ₁0 c₀ C_in : ℝ}
    (hs : 0 < s) (hρ₁ : 0 < ρ₁0) (hc₀ : 0 < c₀) (hCin : 0 ≤ C_in)
    (hmeas : ∀ x ∈ VB₀, MeasurableSet (B x))
    (hdisj : ∀ x ∈ VB₀, ∀ y ∈ VB₀, ¬ close x y → Disjoint (B x) (B y))
    (hsub : ∀ x ∈ VB₀, B x ⊆ U_col)
    (hlow : ∀ x ∈ VB₀, ENNReal.ofReal (c₀ * ρ₁0 ^ 2) ≤ μ (B x))
    (hhigh : μ U_col ≤ ENNReal.ofReal (C_in * s ^ 2)) :
    ∃ F₀ : Finset X, (F₀ : Set X) ⊆ VB₀ ∧
      (F₀ : Set X).Pairwise (fun x y => ¬ close x y) ∧
      (∀ x ∈ VB₀, x ∈ F₀ ∨ ∃ y ∈ F₀, close x y ∨ close y x) ∧
      F₀.card ≤ Nat.floor (C_in * s ^ 2 / (c₀ * ρ₁0 ^ 2)) := by
  have hcard_le : ∀ F : Finset X, (F : Set X) ⊆ VB₀ →
      (F : Set X).Pairwise (fun x y => ¬ close x y) →
      F.card ≤ Nat.floor (C_in * s ^ 2 / (c₀ * ρ₁0 ^ 2)) := by
    intro F hFsub hFsep
    have hpd : (F : Set X).PairwiseDisjoint B := fun x hx y hy hxy =>
      hdisj x (hFsub hx) y (hFsub hy) (hFsep hx hy hxy)
    have hprod := pstar_lemmaD_area_disjoint_card_le μ (by positivity)
      (fun x hx => hmeas x (hFsub hx)) hpd (fun x hx => hsub x (hFsub hx))
      (fun x hx => hlow x (hFsub hx)) hhigh
    exact Nat.le_floor ((le_div_iff₀ (by positivity)).mpr hprod)
  obtain ⟨F₀, hF₀sub, hF₀sep, hF₀max⟩ := exists_maximal_separated_finset VB₀ close hcard_le
  exact ⟨F₀, hF₀sub, hF₀sep, hF₀max, hcard_le F₀ hF₀sub hF₀sep⟩

/-! ## §3.3 Lemma 3.1: Quarter-ball exclusion and `VB^{(1)} ∩ A_k` packing -/

/-- **Lemma 3.1 core exclusion (`pstar-hnb-resolution.md` §3.3):**
If two points `y_a, y_b ∈ VB^{(1)}` lie on disjoint ordered graphs `v_a, v_b` in the `T_{y_a} S × ℝ`
frame (`v_a ≠ v_b` everywhere on a convex disk `D`) and their positive half-balls `B^+_{y_a}` and
`B^+_{y_b}` share a point `p = (z_p, t_p)`, then one point lies on the positive side of the other,
contradicting `VB^{(1)}` emptiness. -/
theorem pstar_lemmaD_VB1_halfball_disjoint {D : Set ℂ} (hD : Convex ℝ D)
    {v_a v_b : ℂ → ℝ} (hva_cont : ContinuousOn v_a D) (hvb_cont : ContinuousOn v_b D)
    (hdisj : ∀ z ∈ D, v_a z ≠ v_b z)
    {z_a z_b z_p : ℂ} (hza : z_a ∈ D) (hzb : z_b ∈ D) (hzp : z_p ∈ D)
    {t_p : ℝ} {s_b : ℝ} (hsb : s_b = 1 ∨ s_b = -1)
    (hp_a : v_a z_p < t_p)
    (hp_b : 0 < s_b * (t_p - v_b z_p))
    (hvb1_a : ¬ (v_a z_b < v_b z_b))
    (hvb1_b : ¬ (0 < s_b * (v_a z_a - v_b z_a))) :
    False := by
  -- Since `D` is convex (hence preconnected) and `v_a - v_b` is nonzero on `D`, `v_b < v_a` on `D`.
  have hlt_all : ∀ z ∈ D, v_b z < v_a z := by
    have hlt_zb : v_b z_b < v_a z_b := lt_of_le_of_ne (not_lt.mp hvb1_a) (hdisj z_b hzb).symm
    let g : ℂ → ℝ := fun z => v_a z - v_b z
    have hg_cont : ContinuousOn g D := hva_cont.sub hvb_cont
    have himg : IsPreconnected (g '' D) := hD.isPreconnected.image g hg_cont
    intro z hz
    by_contra hge; push Not at hge
    have hneg : g z < 0 := sub_neg.mpr (lt_of_le_of_ne hge (hdisj z hz))
    have hpos : 0 < g z_b := sub_pos.mpr hlt_zb
    obtain ⟨w, hwD, hw0⟩ := himg.Icc_subset ⟨z, hz, rfl⟩ ⟨z_b, hzb, rfl⟩ ⟨hneg.le, hpos.le⟩
    exact sub_ne_zero.mpr (hdisj w hwD) hw0
  -- At `z_p`, `v_b z_p < v_a z_p < t_p`, so `t_p - v_b z_p > 0`, forcing `s_b = 1`.
  have htp_gt : 0 < t_p - v_b z_p := by linarith [hlt_all z_p hzp]
  have hsb1 : s_b = 1 := by
    rcases hsb with rfl | rfl
    · rfl
    · linarith
  -- Then at `z_a`, `s_b * (v_a z_a - v_b z_a) = v_a z_a - v_b z_a > 0`, contradicting `hvb1_b`.
  rw [hsb1, one_mul] at hvb1_b
  exact hvb1_b (sub_pos.mpr (hlt_all z_a hza))

/-- **Lemma 3.1 (`pstar-hnb-resolution.md` §3.3):**
A maximal separated subset of `VB^{(1)} ∩ A_k` whose shifted balls `B_{ρ₁^{(k)} / 16}(c(y))` are
pairwise disjoint inside `B_{2^(k+1)}(0)` has cardinality `≤ pstarLemmaDVB1ShellConst c₄ C₁bar`. -/
theorem pstar_lemmaD_VB1_shell_packing {X : Type*} {VB₁ : Set X} {close : X → X → Prop}
    {c : X → SurfaceEuclideanSpace} {c₄ C₁bar : ℝ} {k : ℤ}
    (hc₄ : 0 < c₄) (hC₁ : 0 < C₁bar)
    (hdisj : ∀ x ∈ VB₁, ∀ y ∈ VB₁, ¬ close x y →
      Disjoint (ball (c x) (pstarLemmaDShellRadius c₄ C₁bar k / 16))
        (ball (c y) (pstarLemmaDShellRadius c₄ C₁bar k / 16)))
    (hinside : ∀ x ∈ VB₁,
      ball (c x) (pstarLemmaDShellRadius c₄ C₁bar k / 16) ⊆ ball (0 : SurfaceEuclideanSpace) ((2 : ℝ) ^ (k + 1))) :
    ∃ F₁ : Finset X, (F₁ : Set X) ⊆ VB₁ ∧
      (F₁ : Set X).Pairwise (fun x y => ¬ close x y) ∧
      (∀ x ∈ VB₁, x ∈ F₁ ∨ ∃ y ∈ F₁, close x y ∨ close y x) ∧
      F₁.card ≤ pstarLemmaDVB1ShellConst c₄ C₁bar := by
  classical
  set ρ₁ := pstarLemmaDShellRadius c₄ C₁bar k
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
  have hρ₁_pos : 0 < ρ₁ := by unfold ρ₁ pstarLemmaDShellRadius; positivity
  have hR'_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have hcard_le : ∀ F : Finset X, (F : Set X) ⊆ VB₁ →
      (F : Set X).Pairwise (fun x y => ¬ close x y) →
      F.card ≤ pstarLemmaDVB1ShellConst c₄ C₁bar := by
    intro F hFsub hFsep
    have hinj : InjOn c (F : Set X) := by
      intro x hx y hy hxy
      by_contra hne
      have hd := hdisj x (hFsub hx) y (hFsub hy) (hFsep hx hy hne)
      exact disjoint_left.mp hd (mem_ball_self (by positivity))
        (hxy ▸ mem_ball_self (by positivity))
    have hpd : ((F.image c : Finset SurfaceEuclideanSpace) : Set SurfaceEuclideanSpace).PairwiseDisjoint
        (fun p => ball p (ρ₁ / 16)) := by
      intro p hp q hq hpq
      rw [Finset.coe_image] at hp hq
      obtain ⟨x, hx, rfl⟩ := hp
      obtain ⟨y, hy, rfl⟩ := hq
      have hxy : x ≠ y := fun h => hpq (h ▸ rfl)
      exact hdisj x (hFsub hx) y (hFsub hy) (hFsep hx hy hxy)
    have hvol := disjoint_balls_card_le (F := F.image c) (s := ρ₁ / 16) (R' := (2 : ℝ) ^ (k + 1))
      (by positivity) hR'_pos hpd (fun p hp => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
        exact hinside x (hFsub hx))
    rw [Finset.card_image_of_injOn hinj] at hvol
    have hratio : ((2 : ℝ) ^ (k + 1)) / (ρ₁ / 16) = 64 * C₁bar / c₄ := by
      unfold ρ₁ pstarLemmaDShellRadius
      have hpow : (2 : ℝ) ^ (k + 1) = 4 * (2 : ℝ) ^ (k - 1) := by
        rw [show k + 1 = (k - 1) + 2 by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num; ring
      rw [hpow]
      field_simp [hc₄.ne', hC₁.ne', h2k_pos.ne']
      ring
    have hbound : (F.card : ℝ) ≤ (64 * C₁bar / c₄) ^ 3 := by
      rw [← hratio, div_pow, le_div_iff₀ (by positivity)]
      exact hvol
    exact Nat.le_floor hbound
  obtain ⟨F₁, hF₁sub, hF₁sep, hF₁max⟩ := exists_maximal_separated_finset VB₁ close hcard_le
  exact ⟨F₁, hF₁sub, hF₁sep, hF₁max, hcard_le F₁ hF₁sub hF₁sep⟩

/-! ## §3.3 Lemma 3.2: Convex-wedge cover, greedy separation, and Slab Screening (`m ≤ 2`) -/

/-- Closed planar wedge `{z : Im(z e^{-i θ_a}) ≥ 0 ∧ Im(e^{i(θ_a + θ₀)} z̄) ≥ 0}` of opening
`θ₀ ∈ (0, π / 2]`, covering `{r e^{i θ} : r ≥ 0, θ ∈ [θ_a, θ_a + θ₀]}`. -/
def pstarConvexWedge (θa θ₀ : ℝ) : Set ℂ :=
  {z : ℂ | 0 ≤ (z * Complex.exp (-(θa : ℂ) * I)).im ∧
    0 ≤ (Complex.exp (((θa + θ₀ : ℝ) : ℂ) * I) * starRingEnd ℂ z).im}

/-- **Lemma 3.2 Step 2 (`pstar-hnb-resolution.md` §3.3):**
The wedge `pstarConvexWedge θa θ₀` is convex, contains all polar points `r e^{i θ}` with `r ≥ 0`
and `θ ∈ [θa, θa + θ₀]` (`0 < θ₀ ≤ π / 2`), and its intersection with any open disk `ball p' R`
lifts via a continuous graph `u` to a preconnected patch `C_p`. -/
theorem pstar_lemmaD_convex_wedge {θa θ₀ : ℝ} (hθ₀_pos : 0 < θ₀) (hθ₀_le : θ₀ ≤ Real.pi / 2) :
    Convex ℝ (pstarConvexWedge θa θ₀) ∧
    (∀ r ≥ (0 : ℝ), ∀ θ ∈ Icc θa (θa + θ₀),
      (r : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ pstarConvexWedge θa θ₀) ∧
    (∀ (p' : ℂ) (R : ℝ) (u : ℂ → ℝ),
      ContinuousOn u (pstarConvexWedge θa θ₀ ∩ ball p' R) →
      IsPreconnected ((fun z => (z, u z)) '' (pstarConvexWedge θa θ₀ ∩ ball p' R))) := by
  have hconv : Convex ℝ (pstarConvexWedge θa θ₀) := by
    intro x hx y hy a b ha hb _
    change 0 ≤ ((a • x + b • y) * Complex.exp (-(θa : ℂ) * I)).im ∧
      0 ≤ (Complex.exp (((θa + θ₀ : ℝ) : ℂ) * I) * starRingEnd ℂ (a • x + b • y)).im
    have hsm1 : ∀ (c : ℝ) (w : ℂ), ((c • w) * Complex.exp (-(θa : ℂ) * I)).im =
        c * (w * Complex.exp (-(θa : ℂ) * I)).im := fun c w => by
      rw [Complex.real_smul, mul_assoc, Complex.mul_im]; simp
    have hsm2 : ∀ (c : ℝ) (w : ℂ),
        (Complex.exp (((θa + θ₀ : ℝ) : ℂ) * I) * starRingEnd ℂ (c • w)).im =
        c * (Complex.exp (((θa + θ₀ : ℝ) : ℂ) * I) * starRingEnd ℂ w).im := fun c w => by
      rw [Complex.real_smul, map_mul, Complex.conj_ofReal, ← mul_assoc, mul_comm (Complex.exp _) (c : ℂ),
        mul_assoc, Complex.mul_im]; simp
    constructor
    · rw [add_mul, Complex.add_im, hsm1, hsm1]
      exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
    · rw [map_add, mul_add, Complex.add_im, hsm2, hsm2]
      exact add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)
  refine ⟨hconv, ?_, ?_⟩
  · intro r hr θ hθ
    change 0 ≤ (((r : ℂ) * Complex.exp ((θ : ℂ) * I)) * Complex.exp (-(θa : ℂ) * I)).im ∧
      0 ≤ (Complex.exp (((θa + θ₀ : ℝ) : ℂ) * I) *
        starRingEnd ℂ ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).im
    constructor
    · have h1 : ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) * Complex.exp (-(θa : ℂ) * I) =
          (r : ℂ) * Complex.exp (((θ - θa : ℝ) : ℂ) * I) := by
        rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      rw [h1, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
      exact mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1])
        (by linarith [hθ.2, Real.pi_pos]))
    · have hconj : starRingEnd ℂ ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) =
          (r : ℂ) * Complex.exp (-(θ : ℂ) * I) := by
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
        congr 1; simp [mul_comm]
      have h2 : Complex.exp (((θa + θ₀ : ℝ) : ℂ) * I) *
            ((r : ℂ) * Complex.exp (-(θ : ℂ) * I)) =
          (r : ℂ) * Complex.exp (((θa + θ₀ - θ : ℝ) : ℂ) * I) := by
        rw [← mul_assoc, mul_comm (Complex.exp _) (r : ℂ), mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [hconj, h2, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
      exact mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.2])
        (by linarith [hθ.1, Real.pi_pos]))
  · intro p' R u hu_cont
    have hpre : IsPreconnected (pstarConvexWedge θa θ₀ ∩ ball p' R) :=
      (hconv.inter (convex_ball p' R)).isPreconnected
    exact hpre.image (fun z => (z, u z)) (continuousOn_id.prodMk hu_cont)

/-- **Lemma 3.2 Step 3a (`pstar-hnb-resolution.md` §3.3):**
In a `ℬ_{ρ₁}`-disjoint finite family `I_p`, any `7 ρ₁`-covering subfamily `J_p ⊆ I_p` satisfies
`|I_p| ≤ 256 |J_p|` by comparing `(π/2) ρ₁²` against `2π (8 ρ₁)²`. -/
theorem pstar_lemmaD_greedy_ratio_le_256 {X ι : Type*} [MeasurableSpace X] (μ : Measure X)
    {I_p J_p : Finset ι} {B₁ B₈ : ι → Set X} {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁)
    (hmeas₁ : ∀ β ∈ I_p, MeasurableSet (B₁ β))
    (hdisj₁ : (I_p : Set ι).PairwiseDisjoint B₁)
    (hlow₁ : ∀ β ∈ I_p, ENNReal.ofReal ((Real.pi / 2) * ρ₁ ^ 2) ≤ μ (B₁ β))
    (hcov : ∀ β ∈ I_p, ∃ α ∈ J_p, B₁ β ⊆ B₈ α)
    (hhigh₈ : ∀ α ∈ J_p, μ (B₈ α) ≤ ENNReal.ofReal (2 * Real.pi * (8 * ρ₁) ^ 2)) :
    I_p.card ≤ 256 * J_p.card := by
  have hunion_sub : (⋃ β ∈ I_p, B₁ β) ⊆ ⋃ α ∈ J_p, B₈ α := by
    intro x hx
    rw [mem_iUnion₂] at hx ⊢
    obtain ⟨β, hβ, hxβ⟩ := hx
    obtain ⟨α, hα, hsub⟩ := hcov β hβ
    exact ⟨α, hα, hsub hxβ⟩
  have hLHS : ENNReal.ofReal ((I_p.card : ℝ) * ((Real.pi / 2) * ρ₁ ^ 2)) ≤ μ (⋃ β ∈ I_p, B₁ β) := by
    rw [measure_biUnion_finset hdisj₁ hmeas₁, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hlow₁
  have hRHS : μ (⋃ α ∈ J_p, B₈ α) ≤ ENNReal.ofReal ((J_p.card : ℝ) * (2 * Real.pi * (8 * ρ₁) ^ 2)) := by
    calc μ (⋃ α ∈ J_p, B₈ α)
        ≤ ∑ α ∈ J_p, μ (B₈ α) := measure_biUnion_finset_le J_p B₈
      _ ≤ ∑ _α ∈ J_p, ENNReal.ofReal (2 * Real.pi * (8 * ρ₁) ^ 2) := Finset.sum_le_sum hhigh₈
      _ = ENNReal.ofReal ((J_p.card : ℝ) * (2 * Real.pi * (8 * ρ₁) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hineq := (ENNReal.ofReal_le_ofReal_iff (by positivity [Real.pi_pos])).mp
    ((hLHS.trans (measure_mono hunion_sub)).trans hRHS)
  have hpos : 0 < (Real.pi / 2) * ρ₁ ^ 2 := by positivity [Real.pi_pos]
  have hreal : (I_p.card : ℝ) ≤ (256 * J_p.card : ℝ) := by
    have hcalc : (J_p.card : ℝ) * (2 * Real.pi * (8 * ρ₁) ^ 2) =
        (256 * (J_p.card : ℝ)) * ((Real.pi / 2) * ρ₁ ^ 2) := by ring
    rw [hcalc] at hineq
    exact le_of_mul_le_mul_right hineq hpos
  exact_mod_cast hreal

/-- **Lemma 3.2 Step 3b (`pstar-hnb-resolution.md` §3.3, CM II (2.9) sheet disjointness):**
If `x_α, x_β` have `dist_ext < 6 ρ₁`, `dist_S ≥ 7 ρ₁`, and CM II (2.9) holds
(`dist_S < 4 ρ₂ → (9/10) dist_S < dist_ext`), then `dist_S ≥ 4 ρ₂`, making the intrinsic
`2 ρ₂`-balls disjoint. -/
theorem pstar_lemmaD_chord_arc_disjoint_sheets {d_ext d_int ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁)
    (hext : d_ext < 6 * ρ₁) (hint : 7 * ρ₁ ≤ d_int)
    (hcm29 : d_int < 4 * ρ₂ → (9 / 10) * d_int < d_ext) :
    4 * ρ₂ ≤ d_int := by
  by_contra hlt; push Not at hlt
  have := hcm29 hlt
  linarith

/-- **Lemma 3.2 Step 4 (`pstar-hnb-resolution.md` §3.3, Slab Screening ⇒ `m ≤ 2`):**
Directly wires `pstar_slab_screening_at_most_two` to `m` pairwise disjoint ordered graphs
`v₁ < ⋯ < v_m` over `D` whose points `x_k = (z_k, v_k z_k)` each attain their nearest neighbor
`y_k ∈ P` in their positive half-ball `B^+_{x_k}` outside `ℬ_{4 ρ₁(x_k)}(x_k)`, while every other
graph `G_j` (`j ≠ k`) lies outside `ℬ_{4 ρ₁(x_k)}(x_k)` (guaranteed by
`pstar_lemmaD_chord_arc_disjoint_sheets`). Concludes **`m ≤ 2`**. -/
theorem pstar_lemmaD_VB2_patch_card_le_two {D : Set ℂ} (hD : Convex ℝ D)
    {m : ℕ} {v : Fin m → ℂ → ℝ}
    (hv_cont : ∀ k : Fin m, ContinuousOn (v k) D)
    (hv_ord : ∀ i j : Fin m, i < j → ∀ z ∈ D, v i z < v j z)
    {P : Set (ℂ × ℝ)} (hP_sub : ∀ p ∈ P, p.1 ∈ D) (hP_conn : IsPreconnected P)
    (hP_disj : ∀ k : Fin m, ∀ p ∈ P, p.2 ≠ v k p.1)
    (hmin_neighbor : ∀ k : Fin m, ∃ z ∈ D, ∃ p ∈ P,
      -- Every strictly closer point on another graph `G_j` (`j ≠ k`) on the same side of `G_k` as `p`
      -- contradicts minimality of `p` in `B^+_{x_k} ∩ S \ ℬ_{4 ρ₁(x_k)}(x_k)`.
      ∀ j : Fin m, j ≠ k → ∀ q : ℂ × ℝ, q.1 ∈ D → q.2 = v j q.1 →
        ((p.2 < v k p.1 ∧ q.2 < v k q.1) ∨ (v k p.1 < p.2 ∧ v k q.1 < q.2)) →
        dist (z, v k z) p ≤ dist (z, v k z) q) :
    m ≤ 2 := by
  refine pstar_slab_screening_at_most_two hD hv_cont hv_ord hP_sub hP_conn hP_disj ?_
  intro k
  obtain ⟨z, hzD, p, hpP, hmin⟩ := hmin_neighbor k
  refine ⟨z, hzD, p, hpP, fun j hjk t ht hhit hside => ?_⟩
  let zt : ℂ := (1 - t) • z + t • p.1
  let ht' : ℝ := (1 - t) * v k z + t * p.2
  have hztD : zt ∈ D := hD hzD (hP_sub p hpP) (by linarith [ht.2]) ht.1.le (by ring)
  have hle := hmin j hjk (zt, ht') hztD hhit hside
  -- Compute `dist (z, v k z) (zt, ht') = t * dist (z, v k z) p < dist (z, v k z) p`.
  have hdiff_z : zt - z = t • (p.1 - z) := by
    dsimp [zt]; push_cast; ring
  have hdiff_h : ht' - v k z = t * (p.2 - v k z) := by dsimp [ht']; ring
  have hd_z : dist z zt = t * dist z p.1 := by
    rw [dist_comm, dist_eq_norm, hdiff_z, norm_smul, Real.norm_of_nonneg ht.1.le,
      ← dist_eq_norm, dist_comm]
  have hd_h : dist (v k z) ht' = t * dist (v k z) p.2 := by
    rw [dist_comm, Real.dist_eq, hdiff_h, abs_mul, abs_of_nonneg ht.1.le,
      ← Real.dist_eq, dist_comm]
  have hd_prod : dist (z, v k z) (zt, ht') = t * dist (z, v k z) p := by
    rw [Prod.dist_eq, Prod.dist_eq, hd_z, hd_h, mul_max_of_nonneg _ _ ht.1.le]
  have hp_ne : p ≠ (z, v k z) := fun heq => by
    rcases Prod.ext_iff.mp heq with ⟨h1, h2⟩
    exact hP_disj k p hpP (h2.trans (congrArg (v k) h1.symm))
  have hd_pos : 0 < dist (z, v k z) p := dist_pos.mpr hp_ne.symm
  rw [hd_prod] at hle
  nlinarith [ht.2]

/-- **2D planar covering bound for one coordinate collar on shell `A_k`:**
Any maximal `(ρ₁ / 2)`-separated subset of `D_{2^(k+1)}(0) ⊂ ℂ` covers the region by balls of
radius `ρ₁ / 2` and has cardinality `≤ pstarLemmaDCollarCoverConst c₄ C₁bar`. -/
theorem pstar_lemmaD_planar_cover_card_le {S : Set ℂ} {c₄ C₁bar : ℝ} {k : ℤ}
    (hc₄ : 0 < c₄) (hC₁ : 0 < C₁bar) (hc₄_le : c₄ ≤ C₁bar)
    (hS_sub : S ⊆ ball (0 : ℂ) ((2 : ℝ) ^ (k + 1))) :
    ∃ C_cov : Finset ℂ, (C_cov : Set ℂ) ⊆ S ∧
      (∀ z ∈ S, ∃ p ∈ C_cov, dist z p < pstarLemmaDShellRadius c₄ C₁bar k / 2) ∧
      C_cov.card ≤ pstarLemmaDCollarCoverConst c₄ C₁bar := by
  classical
  set ρ₁ := pstarLemmaDShellRadius c₄ C₁bar k
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
  have hρ₁_pos : 0 < ρ₁ := by unfold ρ₁ pstarLemmaDShellRadius; positivity
  have hρ₁_le : ρ₁ ≤ (2 : ℝ) ^ (k - 1) := by
    unfold ρ₁ pstarLemmaDShellRadius
    have : c₄ / C₁bar ≤ 1 := (div_le_one hC₁).mpr hc₄_le
    nlinarith [show c₄ * (2 : ℝ) ^ (k - 1) / C₁bar = (c₄ / C₁bar) * (2 : ℝ) ^ (k - 1) by ring]
  let close : ℂ → ℂ → Prop := fun x y => dist x y < ρ₁ / 2
  have hcard_le : ∀ F : Finset ℂ, (F : Set ℂ) ⊆ S →
      (F : Set ℂ).Pairwise (fun x y => ¬ close x y) →
      F.card ≤ pstarLemmaDCollarCoverConst c₄ C₁bar := by
    intro F hFsub hFsep
    have hpd : (F : Set ℂ).PairwiseDisjoint (fun p => ball p (ρ₁ / 4)) := by
      intro x hx y hy hxy
      change Disjoint (ball x (ρ₁ / 4)) (ball y (ρ₁ / 4))
      rw [disjoint_left]
      intro w hwx hwy
      have hge : ρ₁ / 2 ≤ dist x y := not_lt.mp (hFsep hx hy hxy)
      have htri := dist_triangle x w y
      rw [dist_comm x w] at htri
      linarith [mem_ball.mp hwx, mem_ball.mp hwy]
    set R' : ℝ := 3 * (2 : ℝ) ^ k
    have hR'_pos : 0 < R' := by positivity
    have hsubR' : ∀ p ∈ F, ball p (ρ₁ / 4) ⊆ ball (0 : ℂ) R' := by
      intro p hp w hw
      have hp_lt : dist p 0 < (2 : ℝ) ^ (k + 1) := mem_ball.mp (hS_sub (hFsub hp))
      have hpow1 : (2 : ℝ) ^ (k + 1) = 4 * (2 : ℝ) ^ (k - 1) := by
        rw [show k + 1 = (k - 1) + 2 by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
      have hpow2 : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by ring]
        rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
      have htri := dist_triangle w p 0
      rw [mem_ball] at hw ⊢
      dsimp [R']
      linarith
    have hfin : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
    have hunion : volume (⋃ p ∈ F, ball p (ρ₁ / 4)) = ∑ p ∈ F, volume (ball p (ρ₁ / 4)) :=
      measure_biUnion_finset hpd (fun _ _ => measurableSet_ball)
    have heach (p : ℂ) : volume (ball p (ρ₁ / 4)) =
        ENNReal.ofReal ((ρ₁ / 4) ^ 2) * volume (ball (0 : ℂ) 1) := by
      rw [Measure.addHaar_ball_of_pos volume p (by positivity), hfin]
    have hbig : volume (ball (0 : ℂ) R') = ENNReal.ofReal (R' ^ 2) * volume (ball (0 : ℂ) 1) := by
      rw [Measure.addHaar_ball_of_pos volume 0 hR'_pos, hfin]
    have hle := measure_mono (μ := (volume : Measure ℂ)) (iUnion₂_subset hsubR')
    rw [hunion, hbig] at hle
    simp_rw [heach] at hle
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hle
    have hpos1 : volume (ball (0 : ℂ) 1) ≠ 0 := (measure_ball_pos volume (0 : ℂ) one_pos).ne'
    have htop1 : volume (ball (0 : ℂ) 1) ≠ ⊤ := measure_ball_lt_top.ne
    have hle' := (ENNReal.mul_le_mul_iff_left hpos1 htop1).mp hle
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at hle'
    have harea := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle'
    have hratio : R' / (ρ₁ / 4) = 24 * C₁bar / c₄ := by
      unfold R' ρ₁ pstarLemmaDShellRadius
      have hpow2 : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by ring]
        rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
      rw [hpow2]
      field_simp [hc₄.ne', hC₁.ne', h2k_pos.ne']
      ring
    have hbound : (F.card : ℝ) ≤ (24 * C₁bar / c₄) ^ 2 := by
      rw [← hratio, div_pow, le_div_iff₀ (by positivity)]
      exact harea
    exact Nat.le_floor hbound
  obtain ⟨C_cov, hCsub, hCsep, hCmax⟩ := exists_maximal_separated_finset S close hcard_le
  refine ⟨C_cov, hCsub, fun z hz => ?_, hcard_le C_cov hCsub hCsep⟩
  rcases hCmax z hz with hzC | ⟨p, hpC, hcl | hcl⟩
  · exact ⟨z, hzC, by rw [dist_self]; positivity⟩
  · exact ⟨p, hpC, hcl⟩
  · exact ⟨p, hpC, by rwa [dist_comm]⟩

/-- **Lemma 3.2 (`pstar-hnb-resolution.md` §3.3, full `VB^{(2)} ∩ A_k` shell packing):**
Combining the `2` collar covers (`N_cov ≤ pstarLemmaDCollarCoverConst c₄ C₁bar` centers each),
greedy `7 ρ₁`-separation (`|I_p| ≤ 256 |J_p|`), and Slab Screening (`|J_p| ≤ 2`) bounds the total
cardinality of any `ℬ_{ρ₁^{(k)}}`-separated subset of `VB^{(2)} ∩ A_k` by
`pstarLemmaDVB2ShellConst c₄ C₁bar = 1024 * N_cov`. -/
theorem pstar_lemmaD_VB2_shell_packing {ι : Type*} [DecidableEq ι]
    {F : Finset ι} {C₁ C₂ : Finset ℂ} {c₄ C₁bar : ℝ}
    (hC₁_card : C₁.card ≤ pstarLemmaDCollarCoverConst c₄ C₁bar)
    (hC₂_card : C₂.card ≤ pstarLemmaDCollarCoverConst c₄ C₁bar)
    {I₁ I₂ : ℂ → Finset ι}
    (hcover : ∀ α ∈ F, (∃ p ∈ C₁, α ∈ I₁ p) ∨ (∃ p ∈ C₂, α ∈ I₂ p))
    (hpatch₁ : ∀ p ∈ C₁, (I₁ p).card ≤ 512)
    (hpatch₂ : ∀ p ∈ C₂, (I₂ p).card ≤ 512) :
    F.card ≤ pstarLemmaDVB2ShellConst c₄ C₁bar := by
  have hsub : F ⊆ C₁.biUnion I₁ ∪ C₂.biUnion I₂ := by
    intro α hα
    rw [Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion]
    exact hcover α hα
  have h1 : (C₁.biUnion I₁).card ≤ C₁.card * 512 := by
    calc (C₁.biUnion I₁).card ≤ ∑ p ∈ C₁, (I₁ p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ C₁, 512 := Finset.sum_le_sum hpatch₁
      _ = C₁.card * 512 := by rw [Finset.sum_const, smul_eq_mul]
  have h2 : (C₂.biUnion I₂).card ≤ C₂.card * 512 := by
    calc (C₂.biUnion I₂).card ≤ ∑ p ∈ C₂, (I₂ p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ C₂, 512 := Finset.sum_le_sum hpatch₂
      _ = C₂.card * 512 := by rw [Finset.sum_const, smul_eq_mul]
  calc F.card ≤ (C₁.biUnion I₁ ∪ C₂.biUnion I₂).card := Finset.card_le_card hsub
    _ ≤ (C₁.biUnion I₁).card + (C₂.biUnion I₂).card := Finset.card_union_le _ _
    _ ≤ C₁.card * 512 + C₂.card * 512 := add_le_add h1 h2
    _ ≤ pstarLemmaDCollarCoverConst c₄ C₁bar * 512 +
          pstarLemmaDCollarCoverConst c₄ C₁bar * 512 := by omega
    _ = pstarLemmaDVB2ShellConst c₄ C₁bar := by unfold pstarLemmaDVB2ShellConst; ring

/-- **Combined per-shell packing bound:** `ν₁(k) + ν₂(k) ≤ pstarLemmaDShellPackBound c₄ C₁bar`,
uniformly across all dyadic shells `A_k`. -/
theorem pstar_lemmaD_total_shell_packing {ι : Type*} [DecidableEq ι]
    {F₁ F₂ : Finset ι} {c₄ C₁bar : ℝ}
    (h1 : F₁.card ≤ pstarLemmaDVB1ShellConst c₄ C₁bar)
    (h2 : F₂.card ≤ pstarLemmaDVB2ShellConst c₄ C₁bar) :
    (F₁ ∪ F₂).card ≤ pstarLemmaDShellPackBound c₄ C₁bar :=
  (Finset.card_union_le F₁ F₂).trans (add_le_add h1 h2)

end PStarLemmaDPacking
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_lemmaD_shell_scale_bounds
#print axioms TwoAxisHelicoid.pstar_lemmaD_c4_bounds
#print axioms TwoAxisHelicoid.pstar_lemmaD_check1_dist_to_bdry
#print axioms TwoAxisHelicoid.pstar_lemmaD_check2_away_from_collar
#print axioms TwoAxisHelicoid.pstar_lemmaD_area_disjoint_card_le
#print axioms TwoAxisHelicoid.pstar_lemmaD_VB0_packing
#print axioms TwoAxisHelicoid.pstar_lemmaD_VB1_halfball_disjoint
#print axioms TwoAxisHelicoid.pstar_lemmaD_VB1_shell_packing
#print axioms TwoAxisHelicoid.pstar_lemmaD_convex_wedge
#print axioms TwoAxisHelicoid.pstar_lemmaD_greedy_ratio_le_256
#print axioms TwoAxisHelicoid.pstar_lemmaD_chord_arc_disjoint_sheets
#print axioms TwoAxisHelicoid.pstar_lemmaD_VB2_patch_card_le_two
#print axioms TwoAxisHelicoid.pstar_lemmaD_planar_cover_card_le
#print axioms TwoAxisHelicoid.pstar_lemmaD_VB2_shell_packing
#print axioms TwoAxisHelicoid.pstar_lemmaD_total_shell_packing
