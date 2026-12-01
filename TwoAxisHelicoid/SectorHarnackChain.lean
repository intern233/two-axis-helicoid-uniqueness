import TwoAxisHelicoid.TubeWallsHarnack
import TwoAxisHelicoid.SublinearSeparationEnergyBound

/-!
# Harnack chains over sectors and annuli

CM I uses the Harnack inequality for the separation of two ordered minimal
graphs along chains of balls:

* Corollary II.3.1 (l. 1495): the walls `Σ₁`, `Σ₃` over
  `D_{3ωR₂/2} \ D_{2R₂/3}` have separation `≤ ω^C δ R₂`;
* Corollary II.3.7 (l. 1529): the separation of consecutive sheets of an
  `N_g`-valued graph over `D_{e^{N_g}R₂} \ D_{e^{-N_g}R₂}` is controlled by its
  value at one point, with a constant depending only on `N_g`.

The repository has the single-ball inequality (`minimal_graph_separation_harnack`,
its R1 form `f6_walls_separation_harnack`, and the general
`planar_divergence_harnack`). This module chains it.

* `sector_harnack_chain`, `sector_harnack_segment`: finitely many balls along a
  segment of a convex set of centers give `v ζ ≤ C ^ n v ζ'` once
  `2 ‖ζ' - ζ‖ < n r`.
* `sector_harnack_exp_segment`: the scale-invariant Cartesian version. Centers
  `e^ζ` with `ζ` in a convex set of the log-polar plane and Cartesian balls of
  radius `κ |e^ζ|`; then `4 ‖ζ' - ζ‖ < n κ` suffices.
* Annular sectors `a ≤ ρ ≤ b`, `θ₁ ≤ θ ≤ θ₂` are images of log-polar rectangles
  (`sectorHarnackRectangle`); the chain has `⌈4 L / κ⌉₊ + 1` balls with
  `L = log (b/a) + (θ₂ - θ₁)` (`sectorHarnackSteps`), and
  `C ^ (⌈4L/κ⌉₊ + 1) ≤ C² · C^{4(θ₂-θ₁)/κ} · (b/a)^{4 log C / κ}`
  (`sector_harnack_steps_rpow`): the `ω^C` bound with `ω = b/a`.
* Instances: two Cartesian minimal graphs ordered on the scale-invariant
  neighbourhood (`sector_harnack_minimal_graphs`, `sector_harnack_annulus_minimal_graphs`);
  pinch-free walls from R1 (`sector_harnack_trapped_walls`,
  `sector_harnack_annulus_trapped_walls`), which need no ordering hypothesis
  beyond the R1 data; two log-polar minimal graphs (`sector_harnack_log_ball`,
  `sector_harnack_log_segment`); and consecutive sheets of a multivalued minimal
  graph in the sheet region of the sublinear-growth step
  (`sector_harnack_multivalued`), with `C ^ (⌈8 (1 + π) N⌉₊ + 1)`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter MeasureTheory Metric Topology Complex
open scoped ContDiff Topology Matrix

/-! ## Chains of balls -/

/-- **Harnack chain through finitely many points.** -/
theorem sector_harnack_chain {v : ℂ → ℝ} {C : ℝ} (hC : 0 ≤ C) (P : ℕ → ℂ) (n : ℕ)
    (step : ∀ k < n, v (P k) ≤ C * v (P (k + 1))) : v (P 0) ≤ C ^ n * v (P n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (fun k hk => step k (Nat.lt_succ_of_lt hk))
    have h2 := step n (Nat.lt_succ_self n)
    calc v (P 0) ≤ C ^ n * v (P n) := h1
      _ ≤ C ^ n * (C * v (P (n + 1))) := mul_le_mul_of_nonneg_left h2 (pow_nonneg hC n)
      _ = C ^ (n + 1) * v (P (n + 1)) := by ring

/-- **Harnack chain along a segment.** If `v z ≤ C v w` for `z, w ∈ B_{r/2}(c)` and every
center `c` of a convex set `R`, then `v ζ ≤ C ^ n v ζ'` for `ζ, ζ' ∈ R` whenever
`2 ‖ζ' - ζ‖ < n r`. -/
theorem sector_harnack_segment {v : ℂ → ℝ} {C r : ℝ} {R : Set ℂ} (hC : 0 ≤ C) (hr : 0 < r)
    (convex : Convex ℝ R)
    (harnack : ∀ c ∈ R, ∀ z ∈ ball c (r / 2), ∀ w ∈ ball c (r / 2), v z ≤ C * v w)
    {ζ ζ' : ℂ} (hζ : ζ ∈ R) (hζ' : ζ' ∈ R) {n : ℕ} (hn : 2 * ‖ζ' - ζ‖ < n * r) :
    v ζ ≤ C ^ n * v ζ' := by
  have npos : (0 : ℝ) < n := by
    by_contra h
    have h0 : (n : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg n)
    rw [h0, zero_mul] at hn
    linarith [norm_nonneg (ζ' - ζ)]
  let P : ℕ → ℂ := fun k => ζ + ((k : ℝ) / n) • (ζ' - ζ)
  have mem : ∀ k ≤ n, P k ∈ R := fun k hk =>
    convex.add_smul_sub_mem hζ hζ' ⟨div_nonneg (Nat.cast_nonneg k) npos.le,
      (div_le_one npos).mpr (Nat.cast_le.mpr hk)⟩
  have chain := sector_harnack_chain hC P n (fun k hk => by
    refine harnack (P k) (mem k hk.le) (P k) (mem_ball_self (by linarith [hr])) (P (k + 1)) ?_
    rw [mem_ball, dist_eq_norm]
    have e : P (k + 1) - P k = (1 / (n : ℝ)) • (ζ' - ζ) := by
      show ζ + (((k + 1 : ℕ) : ℝ) / n) • (ζ' - ζ) - (ζ + ((k : ℝ) / n) • (ζ' - ζ)) = _
      rw [add_sub_add_left_eq_sub, ← sub_smul]
      congr 1
      push_cast
      rw [← sub_div]
      ring
    rw [e, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one npos.le)]
    have e2 : 1 / (n : ℝ) * ‖ζ' - ζ‖ = ‖ζ' - ζ‖ / n := by ring
    rw [e2, div_lt_iff₀ npos]
    linarith)
  have P0 : P 0 = ζ := by
    show ζ + (((0 : ℕ) : ℝ) / n) • (ζ' - ζ) = ζ
    simp
  have Pn : P n = ζ' := by
    show ζ + ((n : ℝ) / n) • (ζ' - ζ) = ζ'
    rw [div_self npos.ne', one_smul]
    abel
  rwa [P0, Pn] at chain

/-- **Scale-invariant Cartesian Harnack chain.** Centers `e^ζ` with `ζ` in a convex set
`R` of the log-polar plane, Cartesian half balls of radius `κ |e^ζ| / 2`: then
`v (e^ζ) ≤ C ^ n v (e^ζ')` whenever `4 ‖ζ' - ζ‖ < n κ`. -/
theorem sector_harnack_exp_segment {v : ℂ → ℝ} {C κ : ℝ} {R : Set ℂ} (hC : 0 ≤ C)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (convex : Convex ℝ R)
    (harnack : ∀ ζ ∈ R, ∀ z ∈ ball (exp ζ) (κ * ‖exp ζ‖ / 2),
      ∀ w ∈ ball (exp ζ) (κ * ‖exp ζ‖ / 2), v z ≤ C * v w)
    {ζ ζ' : ℂ} (hζ : ζ ∈ R) (hζ' : ζ' ∈ R) {n : ℕ} (hn : 4 * ‖ζ' - ζ‖ < n * κ) :
    v (exp ζ) ≤ C ^ n * v (exp ζ') := by
  have near : ∀ c z : ℂ, z ∈ ball c (κ / 2 / 2) → exp z ∈ ball (exp c) (κ * ‖exp c‖ / 2) := by
    intro c z hz
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have hz1 : ‖z - c‖ ≤ 1 := by linarith [hκ1]
    have e : exp z - exp c = exp c * (exp (z - c) - 1) := by
      rw [mul_sub, ← Complex.exp_add, add_sub_cancel, mul_one]
    rw [e, norm_mul]
    have h2 := Complex.norm_exp_sub_one_le hz1
    have hpos : 0 < ‖exp c‖ := norm_pos_iff.mpr (Complex.exp_ne_zero c)
    calc ‖exp c‖ * ‖exp (z - c) - 1‖ ≤ ‖exp c‖ * (2 * ‖z - c‖) :=
          mul_le_mul_of_nonneg_left h2 hpos.le
      _ < ‖exp c‖ * (2 * (κ / 2 / 2)) := mul_lt_mul_of_pos_left (by linarith) hpos
      _ = κ * ‖exp c‖ / 2 := by ring
  exact sector_harnack_segment (v := fun z => v (exp z)) hC (by linarith : 0 < κ / 2) convex
    (fun c hc z hz w hw => harnack c hc (exp z) (near c z hz) (exp w) (near c w hw)) hζ hζ'
    (by linarith)

/-! ## The Harnack constant is at least one -/

/-- The separation Harnack constant is at least `1` (test it on the constant
graphs `0 < 1`). -/
theorem sector_harnack_constant_one_le : 1 ≤ minimalGraphSeparationHarnackConstant := by
  have smooth : ∀ c : ℝ, ∀ z ∈ (univ : Set ℂ), ContDiffAt ℝ 2 (fun _ : ℂ => c) z :=
    fun _ _ _ => contDiffAt_const
  have slope0 : ∀ (c : ℝ) (v : ℂ), graphSlope (fun _ : ℂ => c) v = fun _ => 0 := by
    intro c v
    funext z
    simp [graphSlope]
  have minimal : ∀ c : ℝ, ∀ z ∈ (univ : Set ℂ), MinimalGraphEquation (fun _ : ℂ => c) z := by
    intro c z _
    show (1 + (graphSlope (fun _ : ℂ => c) I z) ^ 2) *
          fderiv ℝ (graphSlope (fun _ : ℂ => c) 1) z 1 -
        2 * graphSlope (fun _ : ℂ => c) 1 z * graphSlope (fun _ : ℂ => c) I z *
          fderiv ℝ (graphSlope (fun _ : ℂ => c) I) z 1 +
        (1 + (graphSlope (fun _ : ℂ => c) 1 z) ^ 2) *
          fderiv ℝ (graphSlope (fun _ : ℂ => c) I) z I = 0
    simp only [slope0]
    simp
  have gradient : ∀ c : ℝ, ∀ z ∈ (univ : Set ℂ),
      fderiv ℝ (fun _ : ℂ => c) z 1 ^ 2 + fderiv ℝ (fun _ : ℂ => c) z I ^ 2 ≤ 1 / 4 := by
    intro c z _
    simp
  have h := minimal_graph_separation_harnack (u₁ := fun _ => (0 : ℝ)) (u₂ := fun _ => (1 : ℝ))
    (U := univ) (c := 0) (r := 1) isOpen_univ one_pos (subset_univ _) (smooth 0) (smooth 1)
    (minimal 0) (minimal 1) (gradient 0) (gradient 1) (fun _ _ => zero_lt_one)
    (z := 0) (w := 0) (mem_ball_self (by norm_num)) (mem_ball_self (by norm_num))
  simpa using h

/-! ## Annular sectors as log-polar rectangles -/

/-- The log-polar rectangle `log a ≤ Re ζ ≤ log b`, `θ₁ ≤ Im ζ ≤ θ₂`; `exp` maps it onto
the annular sector `a ≤ ρ ≤ b`, `θ₁ ≤ θ ≤ θ₂`. -/
def sectorHarnackRectangle (a b θ₁ θ₂ : ℝ) : Set ℂ :=
  {ζ : ℂ | Real.log a ≤ ζ.re ∧ ζ.re ≤ Real.log b ∧ θ₁ ≤ ζ.im ∧ ζ.im ≤ θ₂}

theorem sector_harnack_rectangle_convex (a b θ₁ θ₂ : ℝ) :
    Convex ℝ (sectorHarnackRectangle a b θ₁ θ₂) := by
  intro x hx y hy s t hs ht hst
  obtain ⟨h1, h2, h3, h4⟩ := hx
  obtain ⟨k1, k2, k3, k4⟩ := hy
  have re : (s • x + t • y).re = s * x.re + t * y.re := by simp
  have im : (s • x + t • y).im = s * x.im + t * y.im := by simp
  obtain rfl : t = 1 - s := by linarith
  show Real.log a ≤ (s • x + (1 - s) • y).re ∧ (s • x + (1 - s) • y).re ≤ Real.log b ∧
    θ₁ ≤ (s • x + (1 - s) • y).im ∧ (s • x + (1 - s) • y).im ≤ θ₂
  rw [re, im]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hs (sub_nonneg.mpr h1), mul_nonneg ht (sub_nonneg.mpr k1)]
  · nlinarith [mul_nonneg hs (sub_nonneg.mpr h2), mul_nonneg ht (sub_nonneg.mpr k2)]
  · nlinarith [mul_nonneg hs (sub_nonneg.mpr h3), mul_nonneg ht (sub_nonneg.mpr k3)]
  · nlinarith [mul_nonneg hs (sub_nonneg.mpr h4), mul_nonneg ht (sub_nonneg.mpr k4)]

/-- Two points of the rectangle are at distance at most `log b - log a + (θ₂ - θ₁)`. -/
theorem sector_harnack_rectangle_norm_le {a b θ₁ θ₂ : ℝ} {ζ ζ' : ℂ}
    (hζ : ζ ∈ sectorHarnackRectangle a b θ₁ θ₂) (hζ' : ζ' ∈ sectorHarnackRectangle a b θ₁ θ₂) :
    ‖ζ' - ζ‖ ≤ (Real.log b - Real.log a) + (θ₂ - θ₁) := by
  obtain ⟨h1, h2, h3, h4⟩ := hζ
  obtain ⟨k1, k2, k3, k4⟩ := hζ'
  have h := Complex.norm_le_abs_re_add_abs_im (ζ' - ζ)
  rw [Complex.sub_re, Complex.sub_im] at h
  have hr : |ζ'.re - ζ.re| ≤ Real.log b - Real.log a := abs_le.mpr ⟨by linarith, by linarith⟩
  have hi : |ζ'.im - ζ.im| ≤ θ₂ - θ₁ := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

/-- The number of balls of a log-polar chain of length `L` with relative radius `κ`. -/
def sectorHarnackSteps (L κ : ℝ) : ℕ := ⌈4 * L / κ⌉₊ + 1

theorem sector_harnack_steps_spec {L κ : ℝ} (hκ : 0 < κ) :
    4 * L < (sectorHarnackSteps L κ : ℝ) * κ := by
  unfold sectorHarnackSteps
  have h := Nat.le_ceil (4 * L / κ)
  have h2 : 4 * L / κ * κ ≤ (⌈4 * L / κ⌉₊ : ℝ) * κ := mul_le_mul_of_nonneg_right h hκ.le
  rw [div_mul_cancel₀ _ hκ.ne'] at h2
  have e : ((⌈4 * L / κ⌉₊ + 1 : ℕ) : ℝ) * κ = (⌈4 * L / κ⌉₊ : ℝ) * κ + κ := by
    push_cast
    ring
  rw [e]
  linarith

/-- **The `ω^C` form.** For `C ≥ 1`, `0 < a ≤ b` and `κ > 0`, with
`L = log b - log a + Θ`, `Θ ≥ 0`:
`C ^ (⌈4L/κ⌉₊ + 1) ≤ C² · C^{4Θ/κ} · (b/a)^{4 log C / κ}`. -/
theorem sector_harnack_steps_rpow {C a b Θ κ : ℝ} (hC : 1 ≤ C) (ha : 0 < a) (hab : a ≤ b)
    (hΘ : 0 ≤ Θ) (hκ : 0 < κ) :
    C ^ sectorHarnackSteps (Real.log b - Real.log a + Θ) κ ≤
      C ^ 2 * C ^ (4 * Θ / κ) * (b / a) ^ (4 * Real.log C / κ) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC
  have hlog : 0 ≤ Real.log b - Real.log a :=
    sub_nonneg.mpr (Real.log_le_log ha hab)
  set L := Real.log b - Real.log a + Θ with hL
  have hL0 : 0 ≤ 4 * L / κ := div_nonneg (by linarith [hlog, hΘ]) hκ.le
  have step1 : C ^ sectorHarnackSteps L κ ≤ C ^ (4 * L / κ + 2) := by
    unfold sectorHarnackSteps
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hC
    push_cast
    linarith [Nat.ceil_lt_add_one hL0]
  have split : 4 * L / κ + 2 = 4 * (Real.log b - Real.log a) / κ + (4 * Θ / κ + 2) := by
    rw [hL]
    ring
  have power : C ^ (4 * (Real.log b - Real.log a) / κ) = (b / a) ^ (4 * Real.log C / κ) := by
    rw [Real.rpow_def_of_pos hC0, Real.rpow_def_of_pos (div_pos hb ha),
      Real.log_div hb.ne' ha.ne']
    congr 1
    ring
  calc C ^ sectorHarnackSteps L κ ≤ C ^ (4 * L / κ + 2) := step1
    _ = C ^ (4 * (Real.log b - Real.log a) / κ) * (C ^ (4 * Θ / κ) * C ^ (2 : ℝ)) := by
        rw [split, Real.rpow_add hC0, Real.rpow_add hC0]
    _ = C ^ 2 * C ^ (4 * Θ / κ) * (b / a) ^ (4 * Real.log C / κ) := by
        rw [power, Real.rpow_two]
        ring

/-! ## Cartesian sectors: two ordered minimal graphs -/

/-- **Sector Harnack chain for two ordered minimal graphs** (Cartesian). Two minimal
graphs with slopes `|∇uᵢ| ≤ 1/2` on `U`, ordered on the Cartesian balls
`B_{κ|e^ζ|}(e^ζ)` (closures in `U`) for `ζ` in a convex set `R`: the separation at
`e^ζ` is at most `C ^ n` times the separation at `e^ζ'` whenever `4 ‖ζ' - ζ‖ < n κ`. -/
theorem sector_harnack_minimal_graphs {u₁ u₂ : ℂ → ℝ} {U : Set ℂ} (openU : IsOpen U)
    (smooth₁ : ∀ z ∈ U, ContDiffAt ℝ 2 u₁ z) (smooth₂ : ∀ z ∈ U, ContDiffAt ℝ 2 u₂ z)
    (minimal₁ : ∀ z ∈ U, MinimalGraphEquation u₁ z)
    (minimal₂ : ∀ z ∈ U, MinimalGraphEquation u₂ z)
    (gradient₁ : ∀ z ∈ U, fderiv ℝ u₁ z 1 ^ 2 + fderiv ℝ u₁ z I ^ 2 ≤ 1 / 4)
    (gradient₂ : ∀ z ∈ U, fderiv ℝ u₂ z 1 ^ 2 + fderiv ℝ u₂ z I ^ 2 ≤ 1 / 4)
    {R : Set ℂ} (convex : Convex ℝ R) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (inside : ∀ ζ ∈ R, closedBall (exp ζ) (κ * ‖exp ζ‖) ⊆ U)
    (ordered : ∀ ζ ∈ R, ∀ z ∈ ball (exp ζ) (κ * ‖exp ζ‖), u₁ z < u₂ z)
    {ζ ζ' : ℂ} (hζ : ζ ∈ R) (hζ' : ζ' ∈ R) {n : ℕ} (hn : 4 * ‖ζ' - ζ‖ < n * κ) :
    u₂ (exp ζ) - u₁ (exp ζ) ≤
      minimalGraphSeparationHarnackConstant ^ n * (u₂ (exp ζ') - u₁ (exp ζ')) := by
  refine sector_harnack_exp_segment (v := fun z => u₂ z - u₁ z)
    (planarHarnackConstant_pos _ _).le hκ hκ1 convex ?_ hζ hζ' hn
  intro c hc z hz w hw
  have radius : 0 < κ * ‖exp c‖ := mul_pos hκ (norm_pos_iff.mpr (Complex.exp_ne_zero c))
  exact minimal_graph_separation_harnack openU radius (inside c hc) smooth₁ smooth₂ minimal₁
    minimal₂ gradient₁ gradient₂ (ordered c hc) hz hw

/-- **The `ω^C` bound over an annular sector** (CM I l. 1495, Cartesian form). Over the
sector `a ≤ ρ ≤ b`, `θ₁ ≤ θ ≤ θ₂` (the image of `sectorHarnackRectangle a b θ₁ θ₂`),
two ordered minimal graphs with slopes `≤ 1/2` satisfy
`(u₂ - u₁)(e^ζ) ≤ C² C^{4(θ₂-θ₁)/κ} (b/a)^{4 log C / κ} (u₂ - u₁)(e^ζ')`. -/
theorem sector_harnack_annulus_minimal_graphs {u₁ u₂ : ℂ → ℝ} {U : Set ℂ} (openU : IsOpen U)
    (smooth₁ : ∀ z ∈ U, ContDiffAt ℝ 2 u₁ z) (smooth₂ : ∀ z ∈ U, ContDiffAt ℝ 2 u₂ z)
    (minimal₁ : ∀ z ∈ U, MinimalGraphEquation u₁ z)
    (minimal₂ : ∀ z ∈ U, MinimalGraphEquation u₂ z)
    (gradient₁ : ∀ z ∈ U, fderiv ℝ u₁ z 1 ^ 2 + fderiv ℝ u₁ z I ^ 2 ≤ 1 / 4)
    (gradient₂ : ∀ z ∈ U, fderiv ℝ u₂ z 1 ^ 2 + fderiv ℝ u₂ z I ^ 2 ≤ 1 / 4)
    {a b θ₁ θ₂ κ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hθ : θ₁ ≤ θ₂) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (inside : ∀ ζ ∈ sectorHarnackRectangle a b θ₁ θ₂, closedBall (exp ζ) (κ * ‖exp ζ‖) ⊆ U)
    (ordered : ∀ ζ ∈ sectorHarnackRectangle a b θ₁ θ₂,
      ∀ z ∈ ball (exp ζ) (κ * ‖exp ζ‖), u₁ z < u₂ z)
    {ζ ζ' : ℂ} (hζ : ζ ∈ sectorHarnackRectangle a b θ₁ θ₂)
    (hζ' : ζ' ∈ sectorHarnackRectangle a b θ₁ θ₂) :
    u₂ (exp ζ) - u₁ (exp ζ) ≤
      minimalGraphSeparationHarnackConstant ^ 2 *
          minimalGraphSeparationHarnackConstant ^ (4 * (θ₂ - θ₁) / κ) *
          (b / a) ^ (4 * Real.log minimalGraphSeparationHarnackConstant / κ) *
        (u₂ (exp ζ') - u₁ (exp ζ')) := by
  have chain := sector_harnack_minimal_graphs openU smooth₁ smooth₂ minimal₁ minimal₂ gradient₁
    gradient₂ (sector_harnack_rectangle_convex a b θ₁ θ₂) hκ hκ1 inside ordered hζ hζ'
    (lt_of_le_of_lt (by linarith [sector_harnack_rectangle_norm_le hζ hζ'])
      (sector_harnack_steps_spec (L := Real.log b - Real.log a + (θ₂ - θ₁)) hκ))
  have positive : 0 ≤ u₂ (exp ζ') - u₁ (exp ζ') := by
    have hr : 0 < κ * ‖exp ζ'‖ := mul_pos hκ (norm_pos_iff.mpr (Complex.exp_ne_zero ζ'))
    exact (sub_pos.mpr (ordered ζ' hζ' (exp ζ') (mem_ball_self hr))).le
  refine chain.trans (mul_le_mul_of_nonneg_right ?_ positive)
  exact sector_harnack_steps_rpow sector_harnack_constant_one_le ha hab (sub_nonneg.mpr hθ) hκ

/-! ## Cartesian sectors: pinch-free walls (R1) -/

/-- **Sector Harnack chain for pinch-free walls.** The walls of R1
(`f6_walls_pinch_free`): no ordering hypothesis beyond the R1 data at one point
`p₀ ∈ V`; the scale-invariant balls must lie in `V`. -/
theorem sector_harnack_trapped_walls {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} {U : Set ℂ} {u₁ u₃ : ℂ → ℝ} {δ : ℝ}
    (walls : TrappedWalls Y U u₁ u₃ δ) {V : Set ℂ} {r : ℂ → ℝ}
    (scale : TrappedScale Y U u₁ u₃ V r) (connected : IsPreconnected V) {p₀ : ℂ}
    (hp₀ : p₀ ∈ V) (ordered : u₁ p₀ < u₃ p₀) (present : TrappedPresence Y U u₁ u₃ p₀ (r p₀))
    (smooth₁ : ∀ z ∈ U, ContDiffAt ℝ 2 u₁ z) (smooth₃ : ∀ z ∈ U, ContDiffAt ℝ 2 u₃ z)
    (minimal₁ : ∀ z ∈ U, MinimalGraphEquation u₁ z)
    (minimal₃ : ∀ z ∈ U, MinimalGraphEquation u₃ z)
    (gradient₁ : ∀ z ∈ U, fderiv ℝ u₁ z 1 ^ 2 + fderiv ℝ u₁ z Complex.I ^ 2 ≤ 1 / 4)
    (gradient₃ : ∀ z ∈ U, fderiv ℝ u₃ z 1 ^ 2 + fderiv ℝ u₃ z Complex.I ^ 2 ≤ 1 / 4)
    {R : Set ℂ} (convex : Convex ℝ R) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (inside : ∀ ζ ∈ R, closedBall (exp ζ) (κ * ‖exp ζ‖) ⊆ U)
    (covered : ∀ ζ ∈ R, ball (exp ζ) (κ * ‖exp ζ‖) ⊆ V)
    {ζ ζ' : ℂ} (hζ : ζ ∈ R) (hζ' : ζ' ∈ R) {n : ℕ} (hn : 4 * ‖ζ' - ζ‖ < n * κ) :
    u₃ (exp ζ) - u₁ (exp ζ) ≤
      minimalGraphSeparationHarnackConstant ^ n * (u₃ (exp ζ') - u₁ (exp ζ')) := by
  refine sector_harnack_exp_segment (v := fun z => u₃ z - u₁ z)
    (planarHarnackConstant_pos _ _).le hκ hκ1 convex ?_ hζ hζ' hn
  intro c hc z hz w hw
  have radius : 0 < κ * ‖exp c‖ := mul_pos hκ (norm_pos_iff.mpr (Complex.exp_ne_zero c))
  exact f6_walls_separation_harnack walls scale connected hp₀ ordered present smooth₁ smooth₃
    minimal₁ minimal₃ gradient₁ gradient₃ radius (inside c hc) (covered c hc) hz hw

/-- **The `ω^C` bound for pinch-free walls over an annular sector** (CM I l. 1495:
"`Σ₁`, `Σ₃` are graphs over each other with separation `≤ ω^C δ R₂`"). -/
theorem sector_harnack_annulus_trapped_walls {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} {U : Set ℂ} {u₁ u₃ : ℂ → ℝ} {δ : ℝ}
    (walls : TrappedWalls Y U u₁ u₃ δ) {V : Set ℂ} {r : ℂ → ℝ}
    (scale : TrappedScale Y U u₁ u₃ V r) (connected : IsPreconnected V) {p₀ : ℂ}
    (hp₀ : p₀ ∈ V) (ordered : u₁ p₀ < u₃ p₀) (present : TrappedPresence Y U u₁ u₃ p₀ (r p₀))
    (smooth₁ : ∀ z ∈ U, ContDiffAt ℝ 2 u₁ z) (smooth₃ : ∀ z ∈ U, ContDiffAt ℝ 2 u₃ z)
    (minimal₁ : ∀ z ∈ U, MinimalGraphEquation u₁ z)
    (minimal₃ : ∀ z ∈ U, MinimalGraphEquation u₃ z)
    (gradient₁ : ∀ z ∈ U, fderiv ℝ u₁ z 1 ^ 2 + fderiv ℝ u₁ z Complex.I ^ 2 ≤ 1 / 4)
    (gradient₃ : ∀ z ∈ U, fderiv ℝ u₃ z 1 ^ 2 + fderiv ℝ u₃ z Complex.I ^ 2 ≤ 1 / 4)
    {a b θ₁ θ₂ κ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hθ : θ₁ ≤ θ₂) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (inside : ∀ ζ ∈ sectorHarnackRectangle a b θ₁ θ₂, closedBall (exp ζ) (κ * ‖exp ζ‖) ⊆ U)
    (covered : ∀ ζ ∈ sectorHarnackRectangle a b θ₁ θ₂, ball (exp ζ) (κ * ‖exp ζ‖) ⊆ V)
    {ζ ζ' : ℂ} (hζ : ζ ∈ sectorHarnackRectangle a b θ₁ θ₂)
    (hζ' : ζ' ∈ sectorHarnackRectangle a b θ₁ θ₂) :
    u₃ (exp ζ) - u₁ (exp ζ) ≤
      minimalGraphSeparationHarnackConstant ^ 2 *
          minimalGraphSeparationHarnackConstant ^ (4 * (θ₂ - θ₁) / κ) *
          (b / a) ^ (4 * Real.log minimalGraphSeparationHarnackConstant / κ) *
        (u₃ (exp ζ') - u₁ (exp ζ')) := by
  have chain := sector_harnack_trapped_walls walls scale connected hp₀ ordered present smooth₁
    smooth₃ minimal₁ minimal₃ gradient₁ gradient₃ (sector_harnack_rectangle_convex a b θ₁ θ₂) hκ
    hκ1 inside covered hζ hζ'
    (lt_of_le_of_lt (by linarith [sector_harnack_rectangle_norm_le hζ hζ'])
      (sector_harnack_steps_spec (L := Real.log b - Real.log a + (θ₂ - θ₁)) hκ))
  have positive : 0 ≤ u₃ (exp ζ') - u₁ (exp ζ') := by
    have hr : 0 < κ * ‖exp ζ'‖ := mul_pos hκ (norm_pos_iff.mpr (Complex.exp_ne_zero ζ'))
    exact (sub_pos.mpr (f6_walls_pinch_free walls scale connected hp₀ ordered present (exp ζ')
      (covered ζ' hζ' (mem_ball_self hr))).1).le
  refine chain.trans (mul_le_mul_of_nonneg_right ?_ positive)
  exact sector_harnack_steps_rpow sector_harnack_constant_one_le ha hab (sub_nonneg.mpr hθ) hκ

/-! ## Log-polar coordinates -/

/-- Measurability of the explicit difference coefficient along measurable slopes. -/
theorem sector_harnack_coefficient_measurable {a b c d : ℂ → ℝ} (ha : Measurable a)
    (hb : Measurable b) (hc : Measurable c) (hd : Measurable d) (i j : Fin 2) :
    Measurable fun z => minimalGraphDifferenceCoefficient (a z) (b z) (c z) (d z) i j := by
  have hW (p q : ℂ → ℝ) (hp : Measurable p) (hq : Measurable q) :
      Measurable fun z => graphAreaWeight (p z) (q z) :=
    ((measurable_const.add (hp.pow_const 2)).add (hq.pow_const 2)).sqrt
  have hD : Measurable fun z => minimalGraphDifferenceDenominator (a z) (b z) (c z) (d z) :=
    ((hW _ _ ha hb).mul (hW _ _ hc hd)).mul ((hW _ _ ha hb).add (hW _ _ hc hd))
  fin_cases i <;> fin_cases j
  · exact (measurable_const.div (hW _ _ hc hd)).sub ((ha.mul (ha.add hc)).div hD)
  · exact ((ha.mul (hb.add hd)).div hD).neg
  · exact ((hb.mul (ha.add hc)).div hD).neg
  · exact (measurable_const.div (hW _ _ hc hd)).sub ((hb.mul (hb.add hd)).div hD)

/-- The log-polar separation coefficient is measurable. -/
theorem sector_harnack_log_coefficient_measurable (u₁ u₂ : ℂ → ℝ) (i j : Fin 2) :
    Measurable fun z => sublinearSepLogCoefficient u₁ u₂ z i j := by
  have he : Measurable fun z : ℂ => Real.exp (-z.re) :=
    (Real.continuous_exp.comp Complex.continuous_re.neg).measurable
  exact sector_harnack_coefficient_measurable
    (he.mul (measurable_fderiv_apply_const ℝ u₁ (1 : ℂ)))
    (he.mul (measurable_fderiv_apply_const ℝ u₁ Complex.I))
    (he.mul (measurable_fderiv_apply_const ℝ u₂ (1 : ℂ)))
    (he.mul (measurable_fderiv_apply_const ℝ u₂ Complex.I)) i j

/-- **Harnack for the separation of two log-polar minimal graphs.** Two log-polar minimal
graphs (`SublinearSepLogMinimal`, Cartesian slopes `≤ 1/2`) ordered on `B_r(c)` satisfy
`(u₂ - u₁)(z) ≤ C (u₂ - u₁)(w)` on `B_{r/2}(c)`, with the universal constant of the
Cartesian case: the log-polar equation has the same ellipticity `λ = 1/2`, `Λ = 2`. -/
theorem sector_harnack_log_ball {u₁ u₂ : ℂ → ℝ} {U : Set ℂ} (openU : IsOpen U)
    (smooth₁ : ∀ z ∈ U, ContDiffAt ℝ 2 u₁ z) (smooth₂ : ∀ z ∈ U, ContDiffAt ℝ 2 u₂ z)
    (minimal₁ : ∀ z ∈ U, SublinearSepLogMinimal u₁ z)
    (minimal₂ : ∀ z ∈ U, SublinearSepLogMinimal u₂ z)
    (gradient₁ : ∀ z ∈ U, fderiv ℝ u₁ z 1 ^ 2 + fderiv ℝ u₁ z I ^ 2 ≤ Real.exp (2 * z.re) / 4)
    (gradient₂ : ∀ z ∈ U, fderiv ℝ u₂ z 1 ^ 2 + fderiv ℝ u₂ z I ^ 2 ≤ Real.exp (2 * z.re) / 4)
    {c : ℂ} {r : ℝ} (radius : 0 < r) (inside : closedBall c r ⊆ U)
    (ordered : ∀ z ∈ ball c r, u₁ z < u₂ z) {z w : ℂ} (hz : z ∈ ball c (r / 2))
    (hw : w ∈ ball c (r / 2)) :
    u₂ z - u₁ z ≤ minimalGraphSeparationHarnackConstant * (u₂ w - u₁ w) := by
  have hweak := sublinear_sep_log_difference_weak openU smooth₁ smooth₂ minimal₁ minimal₂
  have sub : ball c r ⊆ U := ball_subset_closedBall.trans inside
  exact planar_divergence_harnack (v := fun z => u₂ z - u₁ z) openU radius inside
    (sector_harnack_log_coefficient_measurable u₁ u₂) (by norm_num) (by norm_num)
    (fun y hy ξ => sublinear_sep_log_coefficient_coercive (gradient₁ y (sub hy))
      (gradient₂ y (sub hy)) ξ)
    (fun y hy i j => sublinear_sep_log_coefficient_bounded (gradient₁ y (sub hy))
      (gradient₂ y (sub hy)) i j)
    (fun y hy => (((smooth₂ y hy).sub (smooth₁ y hy)).of_le (by norm_num)).contDiffWithinAt)
    (fun y hy => sub_pos.mpr (ordered y hy))
    (fun φ hφ compact support => hweak φ hφ compact (support.trans sub)) hz hw

/-- **Log-polar Harnack chain.** Two log-polar minimal graphs ordered on `B_r(c)` for every
`c` of a convex set `R` (closures in `U`): `(u₂ - u₁)(ζ) ≤ C ^ n (u₂ - u₁)(ζ')` whenever
`2 ‖ζ' - ζ‖ < n r`. In the log-polar plane the balls do not shrink near the origin,
so a multivalued graph over `e^{-N} R < ρ < e^N R` needs `O(N)` balls per sheet. -/
theorem sector_harnack_log_segment {u₁ u₂ : ℂ → ℝ} {U : Set ℂ} (openU : IsOpen U)
    (smooth₁ : ∀ z ∈ U, ContDiffAt ℝ 2 u₁ z) (smooth₂ : ∀ z ∈ U, ContDiffAt ℝ 2 u₂ z)
    (minimal₁ : ∀ z ∈ U, SublinearSepLogMinimal u₁ z)
    (minimal₂ : ∀ z ∈ U, SublinearSepLogMinimal u₂ z)
    (gradient₁ : ∀ z ∈ U, fderiv ℝ u₁ z 1 ^ 2 + fderiv ℝ u₁ z I ^ 2 ≤ Real.exp (2 * z.re) / 4)
    (gradient₂ : ∀ z ∈ U, fderiv ℝ u₂ z 1 ^ 2 + fderiv ℝ u₂ z I ^ 2 ≤ Real.exp (2 * z.re) / 4)
    {R : Set ℂ} (convex : Convex ℝ R) {r : ℝ} (hr : 0 < r)
    (inside : ∀ c ∈ R, closedBall c r ⊆ U) (ordered : ∀ c ∈ R, ∀ z ∈ ball c r, u₁ z < u₂ z)
    {ζ ζ' : ℂ} (hζ : ζ ∈ R) (hζ' : ζ' ∈ R) {n : ℕ} (hn : 2 * ‖ζ' - ζ‖ < n * r) :
    u₂ ζ - u₁ ζ ≤ minimalGraphSeparationHarnackConstant ^ n * (u₂ ζ' - u₁ ζ') :=
  sector_harnack_segment (v := fun z => u₂ z - u₁ z) (planarHarnackConstant_pos _ _).le hr
    convex (fun c hc _ hz _ hw => sector_harnack_log_ball openU smooth₁ smooth₂ minimal₁
      minimal₂ gradient₁ gradient₂ hr (inside c hc) (ordered c hc) hz hw) hζ hζ' hn

/-! ## Consecutive sheets of a multivalued minimal graph -/

/-- The inner part `|Re ζ - log R| ≤ N - 1`, `|Im ζ| ≤ π N - 1` of the sheet region. -/
def sectorHarnackInnerSheets (R N : ℝ) : Set ℂ :=
  {ζ : ℂ | |ζ.re - Real.log R| ≤ N - 1 ∧ |ζ.im| ≤ Real.pi * N - 1}

theorem sector_harnack_inner_sheets_convex (R N : ℝ) :
    Convex ℝ (sectorHarnackInnerSheets R N) := by
  intro x hx y hy s t hs ht hst
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨k1, k2⟩ := hy
  have re : (s • x + t • y).re - Real.log R =
      s * (x.re - Real.log R) + t * (y.re - Real.log R) := by
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    linear_combination Real.log R * hst
  have im : (s • x + t • y).im = s * x.im + t * y.im := by simp
  show |(s • x + t • y).re - Real.log R| ≤ N - 1 ∧ |(s • x + t • y).im| ≤ Real.pi * N - 1
  rw [re, im]
  constructor
  · calc |s * (x.re - Real.log R) + t * (y.re - Real.log R)|
        ≤ |s * (x.re - Real.log R)| + |t * (y.re - Real.log R)| := abs_add_le _ _
      _ = s * |x.re - Real.log R| + t * |y.re - Real.log R| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ ≤ s * (N - 1) + t * (N - 1) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hs) (mul_le_mul_of_nonneg_left k1 ht)
      _ = N - 1 := by rw [← add_mul, hst, one_mul]
  · calc |s * x.im + t * y.im| ≤ |s * x.im| + |t * y.im| := abs_add_le _ _
      _ = s * |x.im| + t * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ ≤ s * (Real.pi * N - 1) + t * (Real.pi * N - 1) :=
          add_le_add (mul_le_mul_of_nonneg_left h2 hs) (mul_le_mul_of_nonneg_left k2 ht)
      _ = Real.pi * N - 1 := by rw [← add_mul, hst, one_mul]

theorem sector_harnack_inner_sheets_norm_le {R N : ℝ} {ζ ζ' : ℂ}
    (hζ : ζ ∈ sectorHarnackInnerSheets R N) (hζ' : ζ' ∈ sectorHarnackInnerSheets R N) :
    ‖ζ' - ζ‖ ≤ 2 * (1 + Real.pi) * N := by
  obtain ⟨h1, h2⟩ := hζ
  obtain ⟨k1, k2⟩ := hζ'
  have h := Complex.norm_le_abs_re_add_abs_im (ζ' - ζ)
  rw [Complex.sub_re, Complex.sub_im] at h
  obtain ⟨h1a, h1b⟩ := abs_le.mp h1
  obtain ⟨h2a, h2b⟩ := abs_le.mp h2
  obtain ⟨k1a, k1b⟩ := abs_le.mp k1
  obtain ⟨k2a, k2b⟩ := abs_le.mp k2
  have hr : |ζ'.re - ζ.re| ≤ 2 * (N - 1) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hi : |ζ'.im - ζ.im| ≤ 2 * (Real.pi * N - 1) := abs_le.mpr ⟨by linarith, by linarith⟩
  have e : 2 * (N - 1) + 2 * (Real.pi * N - 1) ≤ 2 * (1 + Real.pi) * N := by nlinarith
  linarith

/-- The closed half-unit balls around the inner sheets lie in the sheet region. -/
theorem sector_harnack_inner_sheets_ball {R N : ℝ} {c : ℂ}
    (hc : c ∈ sectorHarnackInnerSheets R N) :
    closedBall c (1 / 2) ⊆ sublinearSepSheetRegion R N := by
  intro z hz
  obtain ⟨h1, h2⟩ := hc
  rw [mem_closedBall, dist_eq_norm] at hz
  have hre : |z.re - c.re| ≤ 1 / 2 := by
    have := Complex.abs_re_le_norm (z - c)
    rw [Complex.sub_re] at this
    linarith
  have him : |z.im - c.im| ≤ 1 / 2 := by
    have := Complex.abs_im_le_norm (z - c)
    rw [Complex.sub_im] at this
    linarith
  show |z.re - Real.log R| < N ∧ |z.im| < Real.pi * N
  constructor
  · have e : z.re - Real.log R = (z.re - c.re) + (c.re - Real.log R) := by ring
    rw [e]
    calc |(z.re - c.re) + (c.re - Real.log R)| ≤ |z.re - c.re| + |c.re - Real.log R| :=
          abs_add_le _ _
      _ < N := by linarith
  · have e : z.im = (z.im - c.im) + c.im := by ring
    rw [e]
    calc |(z.im - c.im) + c.im| ≤ |z.im - c.im| + |c.im| := abs_add_le _ _
      _ < Real.pi * N := by linarith

/-- **Harnack chain for consecutive sheets of a multivalued minimal graph** (CM I l. 1529:
the separation of consecutive sheets over `e^{-N} R < ρ < e^N R` is controlled by its
value at one point). For a multivalued minimal graph over the graph region with positive
separation `w z = u (z + 2πi) - u z` on the sheet region, any two points of the inner
sheets satisfy `w ζ ≤ C ^ (⌈8 (1 + π) N⌉₊ + 1) w ζ'`. -/
theorem sector_harnack_multivalued {R N : ℝ} {u : ℂ → ℝ}
    (graph : SublinearSepMinimalGraph u (sublinearSepGraphRegion R N))
    (positive : ∀ z ∈ sublinearSepSheetRegion R N, 0 < sublinearSepSeparation u z)
    {ζ ζ' : ℂ} (hζ : ζ ∈ sectorHarnackInnerSheets R N) (hζ' : ζ' ∈ sectorHarnackInnerSheets R N) :
    sublinearSepSeparation u ζ ≤
      minimalGraphSeparationHarnackConstant ^ (⌈8 * (1 + Real.pi) * N⌉₊ + 1) *
        sublinearSepSeparation u ζ' := by
  obtain ⟨weak, -, coercive, bounded, wsmooth⟩ := sublinear_sep_separation_equation graph
  have openS := sublinear_sep_sheetRegion_open R N
  have shifted_meas := sector_harnack_log_coefficient_measurable u
    (fun y => u (y + logarithmicGraphStep))
  have step : ∀ c ∈ sectorHarnackInnerSheets R N, ∀ z ∈ Metric.ball c ((1 / 2) / 2),
      ∀ w ∈ Metric.ball c ((1 / 2) / 2), sublinearSepSeparation u z ≤
        minimalGraphSeparationHarnackConstant * sublinearSepSeparation u w := by
    intro c hc z hz w hw
    have inside := sector_harnack_inner_sheets_ball hc
    have sub : Metric.ball c (1 / 2) ⊆ sublinearSepSheetRegion R N :=
      ball_subset_closedBall.trans inside
    exact planar_divergence_harnack openS (by norm_num) inside shifted_meas (by norm_num)
      (by norm_num) (fun y hy ξ => coercive y (sub hy) ξ) (fun y hy i j => bounded y (sub hy) i j)
      (fun y hy => ((wsmooth y hy).of_le (by simp)).contDiffWithinAt)
      (fun y hy => positive y (sub hy))
      (fun φ hφ compact support => weak φ hφ compact (support.trans sub)) hz hw
  refine sector_harnack_segment (planarHarnackConstant_pos _ _).le (by norm_num : (0 : ℝ) < 1 / 2)
    (sector_harnack_inner_sheets_convex R N) step hζ hζ' ?_
  have hd := sector_harnack_inner_sheets_norm_le hζ hζ'
  have hceil := Nat.le_ceil (8 * (1 + Real.pi) * N)
  push_cast
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.sector_harnack_chain
#print axioms TwoAxisHelicoid.sector_harnack_segment
#print axioms TwoAxisHelicoid.sector_harnack_exp_segment
#print axioms TwoAxisHelicoid.sector_harnack_constant_one_le
#print axioms TwoAxisHelicoid.sector_harnack_steps_rpow
#print axioms TwoAxisHelicoid.sector_harnack_minimal_graphs
#print axioms TwoAxisHelicoid.sector_harnack_annulus_minimal_graphs
#print axioms TwoAxisHelicoid.sector_harnack_trapped_walls
#print axioms TwoAxisHelicoid.sector_harnack_annulus_trapped_walls
#print axioms TwoAxisHelicoid.sector_harnack_log_ball
#print axioms TwoAxisHelicoid.sector_harnack_log_segment
#print axioms TwoAxisHelicoid.sector_harnack_multivalued
