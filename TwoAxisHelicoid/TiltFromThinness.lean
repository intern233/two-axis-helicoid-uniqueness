import TwoAxisHelicoid.UTSMinimalGraphGauss
import TwoAxisHelicoid.UniformMinimalTangentGraph
import Mathlib.Analysis.Complex.Schwarz

/-!
# Lemma T: Tilt from thinness between two graphs (Node F4)

Proves quantitative small-slope / normal-alignment bounds for minimal surfaces trapped in a thin
wedge between two graphs of small slope, with **no prior slope bound** on the trapped surface:

1. **Minimal-graph form (Consumer (2) of CM IV Part II, Node D3):**
   * `tilt_from_thinness_gauss_bound`: if `u : ℂ → ℝ` is a smooth minimal graph over `ball a R`
     (`R > 0`) satisfying the wedge bound `|u z - u a| ≤ δ' * R + ε' * ‖z - a‖` on `ball a (R/2)`,
     then the finite Gauss map `G` of `minimal_graph_actual_conformal_disk` satisfies
     `‖G 0‖ ≤ 79 * √δ' + 27 * ε'` (for ALL `δ' ≥ 0, ε' ≥ 0`).
   * `tilt_from_thinness_graph_wedge` & `tilt_from_thinness_between_graphs`: if additionally
     `79 * √δ' + 27 * ε' ≤ 1 / 2`, then `‖utsMgGrad u a‖ ≤ 211 * √δ' + 72 * ε'` and
     `‖fderiv ℝ u a‖ ≤ 211 * √δ' + 72 * ε'` (with zero prior slope or curvature assumption on `u`).

2. **General curvature-controlled surface form (Consumer `Γ_i` of CM IV Prop II.1.3(b)):**
   * `tilt_from_thinness_uniform_tangent_graph`: for any `UniformTangentGraph Y N p B ρ`
     (`0 < B`, `0 < ρ`, `‖N p‖ = 1`) whose tangent plane at `p` is orthogonal to `N p`, if
     `|⟪X q - X p, e⟫| ≤ W + ε' * dist (X q) (X p)` along the graph for a unit vector `e`, then
     `√(1 - ⟪e, N p⟫²) ≤ max (6 * √(B * W)) (4 * W / ρ) + 4 * ε'` and
     `min ‖N p - e‖ ‖N p + e‖ ≤ Real.sqrt 2 * (max (6 * √(B * W)) (4 * W / ρ) + 4 * ε')`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate

/-! ### Part 1: Minimal graphs trapped in a wedge or between two `C¹` graphs -/

/-- Helper: norm bound on `finiteGaussTriple g 1` components `0` and `1` when `‖g‖ ≤ 6`. -/
private lemma finiteGaussTriple_horiz_norm_le {g : ℂ} (hg : ‖g‖ ≤ 6) :
    ‖finiteGaussTriple g 1 0‖ ≤ 37 / 2 ∧ ‖finiteGaussTriple g 1 1‖ ≤ 37 / 2 := by
  have hg2 : ‖g ^ 2‖ ≤ 36 := by
    rw [norm_pow]
    nlinarith [norm_nonneg g]
  constructor
  · change ‖(1 - g ^ 2) * 1 / 2‖ ≤ 37 / 2
    rw [mul_one, norm_div, Complex.norm_ofNat]
    have h1 : ‖(1 : ℂ) - g ^ 2‖ ≤ 37 :=
      (norm_sub_le (1 : ℂ) (g ^ 2)).trans (by rw [norm_one]; linarith)
    linarith
  · change ‖I * (1 + g ^ 2) * 1 / 2‖ ≤ 37 / 2
    rw [mul_one, norm_div, Complex.norm_ofNat, norm_mul, Complex.norm_I, one_mul]
    have h1 : ‖(1 : ℂ) + g ^ 2‖ ≤ 37 :=
      (norm_add_le (1 : ℂ) (g ^ 2)).trans (by rw [norm_one]; linarith)
    linarith

/-- Helper: `‖fderiv ℝ u a‖ ≤ ‖utsMgGrad u a‖` for any `u : ℂ → ℝ`. -/
theorem norm_fderiv_le_norm_utsMgGrad {u : ℂ → ℝ} {a : ℂ} :
    ‖fderiv ℝ u a‖ ≤ ‖utsMgGrad u a‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have hv : v = v.re • (1 : ℂ) + v.im • I := by
    apply Complex.ext <;> simp
  have hexp : fderiv ℝ u a v = v.re * fderiv ℝ u a 1 + v.im * fderiv ℝ u a I := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hexp, Real.norm_eq_abs]
  have hcs : (v.re * fderiv ℝ u a 1 + v.im * fderiv ℝ u a I) ^ 2 ≤
      (fderiv ℝ u a 1 ^ 2 + fderiv ℝ u a I ^ 2) * (v.re ^ 2 + v.im ^ 2) := by
    nlinarith [sq_nonneg (v.re * fderiv ℝ u a I - v.im * fderiv ℝ u a 1)]
  have h1 : fderiv ℝ u a 1 ^ 2 + fderiv ℝ u a I ^ 2 = ‖utsMgGrad u a‖ ^ 2 :=
    (uts_mg_grad_norm_sq u a).symm
  have h2 : v.re ^ 2 + v.im ^ 2 = ‖v‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [h1, h2] at hcs
  have hsq : |v.re * fderiv ℝ u a 1 + v.im * fderiv ℝ u a I| ^ 2 ≤ (‖utsMgGrad u a‖ * ‖v‖) ^ 2 := by
    rw [sq_abs, mul_pow]
    exact hcs
  nlinarith [abs_nonneg (v.re * fderiv ℝ u a 1 + v.im * fderiv ℝ u a I),
    mul_nonneg (norm_nonneg (utsMgGrad u a)) (norm_nonneg v)]

/-- **Lemma T (conformal Gauss value bound):** if `u : ℂ → ℝ` is a smooth minimal graph over
`ball a R` (`R > 0`) satisfying `|u z - u a| ≤ δ' * R + ε' * ‖z - a‖` for all `z ∈ ball a (R/2)`,
then the finite Gauss map of `minimal_graph_actual_conformal_disk` satisfies
`‖G 0‖ ≤ 79 * √δ' + 27 * ε'` (with zero prior slope or curvature assumption on `u`). -/
theorem tilt_from_thinness_gauss_bound {u : ℂ → ℝ} {a : ℂ} {R δ' ε' : ℝ}
    (hR : 0 < R) (hδ : 0 ≤ δ') (hε : 0 ≤ ε')
    (smooth : ∀ z ∈ ball a R, ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z ∈ ball a R, MinimalGraphEquation u z)
    (wedge : ∀ z ∈ ball a (R / 2), |u z - u a| ≤ δ' * R + ε' * ‖z - a‖) :
    ∃ (φ G : ℂ → ℂ), φ 0 = a ∧
      (∀ w ∈ ball (0 : ℂ) (R / 64), φ w ∈ ball a (R / 2) ∧ ‖G w‖ ≤ 6 ∧
        ContDiffAt ℝ ∞ φ w ∧
        HasFDerivAt (euclideanGraph u ∘ φ) (nullRealDerivative (finiteGaussTriple (G w) 1)) w) ∧
      ‖G 0‖ ≤ 79 * Real.sqrt δ' + 27 * ε' := by
  obtain ⟨φ, G, hφ0, hGana, hdata⟩ := minimal_graph_actual_conformal_disk hR smooth minimal
  refine ⟨φ, G, hφ0, hdata, ?_⟩
  have hG0le : ‖G 0‖ ≤ 6 := (hdata 0 (mem_ball_self (by positivity))).2.1
  by_cases hδ_big : 3 / 128 ≤ δ'
  · have hsq : (6 : ℝ) ^ 2 ≤ (79 * Real.sqrt δ') ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hδ]
      linarith
    have h6 : 6 ≤ 79 * Real.sqrt δ' := by nlinarith [Real.sqrt_nonneg δ']
    linarith
  push Not at hδ_big
  by_cases hG0zero : G 0 = 0
  · rw [hG0zero, norm_zero]
    positivity
  -- Step 1: On `ball 0 (R/128)`, `‖deriv G z‖ ≤ 1536 / R`, hence `‖G z - G 0‖ ≤ (1536 / R) * ‖z‖`.
  have hGderiv : ∀ z ∈ ball (0 : ℂ) (R / 128), ‖deriv G z‖ ≤ 1536 / R := by
    intro z hz
    have hsub : ball z (R / 128) ⊆ ball (0 : ℂ) (R / 64) := by
      intro y hy
      rw [mem_ball_zero_iff]
      have hz' : ‖z‖ < R / 128 := mem_ball_zero_iff.mp hz
      have hy' : ‖y - z‖ < R / 128 := by rwa [mem_ball, dist_eq_norm] at hy
      have htri : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by
        simpa [sub_add_cancel] using norm_add_le (y - z) z
      linarith
    have hbd : ‖deriv G z‖ ≤ 12 / (R / 128) :=
      Complex.norm_deriv_le_div_of_mapsTo_ball
        (hGana.differentiableOn.mono hsub)
        (fun y hy => by
          rw [mem_closedBall, dist_eq_norm]
          exact (norm_sub_le _ _).trans (by
            linarith [(hdata y (hsub hy)).2.1, (hdata z (ball_subset_ball (by linarith) hz)).2.1]))
        (by positivity)
    calc ‖deriv G z‖ ≤ 12 / (R / 128) := hbd
      _ = 1536 / R := by ring
  have hGdiff : ∀ z ∈ ball (0 : ℂ) (R / 128), ‖G z - G 0‖ ≤ (1536 / R) * ‖z‖ := by
    intro z hz
    have hconv : Convex ℝ (ball (0 : ℂ) (R / 128)) := convex_ball 0 (R / 128)
    have hdiffAt : ∀ y ∈ ball (0 : ℂ) (R / 128), DifferentiableAt ℝ G y := fun y hy =>
      (hGana y (ball_subset_ball (by linarith) hy)).differentiableAt.restrictScalars ℝ
    have hnormF : ∀ y ∈ ball (0 : ℂ) (R / 128), ‖fderiv ℝ G y‖ ≤ 1536 / R := by
      intro y hy
      have hda := (hGana y (ball_subset_ball (by linarith) hy)).differentiableAt
      have hfd : fderiv ℝ G y = (deriv G y • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ := by
        have h1 : HasDerivAt G (deriv G y) y := hda.hasDerivAt
        have h2 : HasFDerivAt G ((deriv G y • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) y := by
          have := h1.hasFDerivAt.restrictScalars ℝ
          convert this using 1
          ext v
          simp [smul_eq_mul, mul_comm]
        exact h2.fderiv
      rw [hfd]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      change ‖deriv G y * v‖ ≤ (1536 / R) * ‖v‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hGderiv y hy) (norm_nonneg v)
    simpa only [sub_zero] using hconv.norm_image_sub_le_of_norm_fderiv_le hdiffAt hnormF
      (mem_ball_self (by positivity)) hz
  -- Step 2: Lipschitz bound `‖φ w - a‖ ≤ 27 * ‖w‖` on `ball 0 (R/128)`.
  have hφlip : ∀ w ∈ ball (0 : ℂ) (R / 128), ‖φ w - a‖ ≤ 27 * ‖w‖ := by
    intro w hw
    have hconv : Convex ℝ (ball (0 : ℂ) (R / 128)) := convex_ball 0 (R / 128)
    have hdiffAt : ∀ y ∈ ball (0 : ℂ) (R / 128), DifferentiableAt ℝ φ y := fun y hy =>
      (hdata y (ball_subset_ball (by linarith) hy)).2.2.1.differentiableAt (by simp)
    have hnormF : ∀ y ∈ ball (0 : ℂ) (R / 128), ‖fderiv ℝ φ y‖ ≤ 27 := by
      intro y hy
      have hy64 : y ∈ ball (0 : ℂ) (R / 64) := ball_subset_ball (by linarith) hy
      have hdX := (hdata y hy64).2.2.2
      have hGbd := finiteGaussTriple_horiz_norm_le (hdata y hy64).2.1
      let L : (Fin 3 → ℝ) →L[ℝ] ℂ := equivRealProdCLM.symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1))
      have hφeq : φ = L ∘ (euclideanGraph u ∘ φ) := funext fun _ => rfl
      have hdφ : HasFDerivAt φ (L.comp (nullRealDerivative (finiteGaussTriple (G y) 1))) y := by
        rw [hφeq]
        exact L.hasFDerivAt.comp y hdX
      rw [hdφ.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
      have hv0 : |((L.comp (nullRealDerivative (finiteGaussTriple (G y) 1))) v).re| ≤ (37 / 2) * ‖v‖ := by
        change |(v * finiteGaussTriple (G y) 1 0).re| ≤ (37 / 2) * ‖v‖
        exact (Complex.abs_re_le_norm _).trans (by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left hGbd.1 (norm_nonneg v) |>.trans_eq (mul_comm _ _))
      have hv1 : |((L.comp (nullRealDerivative (finiteGaussTriple (G y) 1))) v).im| ≤ (37 / 2) * ‖v‖ := by
        change |(v * finiteGaussTriple (G y) 1 1).re| ≤ (37 / 2) * ‖v‖
        exact (Complex.abs_re_le_norm _).trans (by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left hGbd.2 (norm_nonneg v) |>.trans_eq (mul_comm _ _))
      set z := (L.comp (nullRealDerivative (finiteGaussTriple (G y) 1))) v
      have hsq : ‖z‖ ^ 2 ≤ (27 * ‖v‖) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have h0' : z.re ^ 2 ≤ ((37 / 2) * ‖v‖) ^ 2 := by nlinarith [abs_le.mp hv0]
        have h1' : z.im ^ 2 ≤ ((37 / 2) * ‖v‖) ^ 2 := by nlinarith [abs_le.mp hv1]
        nlinarith [sq_nonneg ‖v‖]
      nlinarith [norm_nonneg z, norm_nonneg v]
    have h1 := hconv.norm_image_sub_le_of_norm_fderiv_le hdiffAt hnormF
      (mem_ball_self (by positivity)) hw
    simpa only [hφ0, sub_zero] using h1
  -- Step 3: For every `ℓ ∈ (0, R / 128)`, test at `w = (ℓ / ‖G 0‖) • conj (G 0)`.
  have hstep : ∀ ℓ : ℝ, 0 < ℓ → ℓ < R / 128 →
      ‖G 0‖ ≤ δ' * R / ℓ + 1536 * ℓ / R + 27 * ε' := by
    intro ℓ hℓpos hℓlt
    have hG0pos : 0 < ‖G 0‖ := norm_pos_iff.mpr hG0zero
    let w : ℂ := ((ℓ / ‖G 0‖ : ℝ) : ℂ) * conj (G 0)
    have hwnorm : ‖w‖ = ℓ := by
      simp only [w, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos hℓpos hG0pos).le,
        RCLike.norm_conj]
      exact div_mul_cancel₀ ℓ hG0pos.ne'
    have hwball : w ∈ ball (0 : ℂ) (R / 128) := by
      rw [mem_ball_zero_iff, hwnorm]
      exact hℓlt
    have hwG0 : (w * G 0).re = ℓ * ‖G 0‖ := by
      have h1 : w * G 0 = ((ℓ * ‖G 0‖ : ℝ) : ℂ) := by
        dsimp only [w]
        rw [mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
        congr 1
        rw [sq]
        field_simp [hG0pos.ne']
      rw [h1, Complex.ofReal_re]
    -- Apply MVT to `ψ(z) := u (φ z) - (z * G 0).re` on `closedBall 0 ℓ`.
    let mulG0 : ℂ →L[ℝ] ℝ := Complex.reCLM.comp
      ((ContinuousLinearMap.mul ℝ ℂ).flip (G 0))
    let ψ : ℂ → ℝ := fun z => u (φ z) - mulG0 z
    have hψ_fderiv : ∀ z ∈ closedBall (0 : ℂ) ℓ,
        HasFDerivAt ψ (Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ).flip (G z - G 0))) z := by
      intro z hz
      have hz64 : z ∈ ball (0 : ℂ) (R / 64) := by
        rw [mem_ball_zero_iff]
        have := mem_closedBall_zero_iff.mp hz
        linarith
      have hproj : HasFDerivAt (fun y => u (φ y))
          ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).comp
            (nullRealDerivative (finiteGaussTriple (G z) 1))) z := by
        change HasFDerivAt (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3) ∘ (euclideanGraph u ∘ φ)) _ z
        exact (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).hasFDerivAt.comp z (hdata z hz64).2.2.2
      have hsub := hproj.sub mulG0.hasFDerivAt
      convert hsub using 1
      ext v
      simp only [sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, Complex.reCLM_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.mul_apply', mulG0]
      change (v * (G z - G 0)).re = (v * (G z * 1)).re - (v * G 0).re
      rw [mul_one, mul_sub, Complex.sub_re]
    have hψ_diff : ∀ z ∈ closedBall (0 : ℂ) ℓ, DifferentiableAt ℝ ψ z := fun z hz =>
      (hψ_fderiv z hz).differentiableAt
    have hψ_norm : ∀ z ∈ closedBall (0 : ℂ) ℓ, ‖fderiv ℝ ψ z‖ ≤ (1536 / R) * ℓ := by
      intro z hz
      rw [(hψ_fderiv z hz).fderiv]
      have hz128 : z ∈ ball (0 : ℂ) (R / 128) := by
        rw [mem_ball_zero_iff]
        have := mem_closedBall_zero_iff.mp hz
        linarith
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      change |(v * (G z - G 0)).re| ≤ (1536 / R) * ℓ * ‖v‖
      have h1 : |(v * (G z - G 0)).re| ≤ ‖v‖ * ‖G z - G 0‖ :=
        (Complex.abs_re_le_norm _).trans_eq (norm_mul v (G z - G 0))
      have h2 : ‖G z - G 0‖ ≤ (1536 / R) * ℓ :=
        (hGdiff z hz128).trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) (by positivity))
      calc |(v * (G z - G 0)).re| ≤ ‖v‖ * ‖G z - G 0‖ := h1
        _ ≤ ‖v‖ * ((1536 / R) * ℓ) := mul_le_mul_of_nonneg_left h2 (norm_nonneg v)
        _ = (1536 / R) * ℓ * ‖v‖ := by ring
    have hmvt := (convex_closedBall (0 : ℂ) ℓ).norm_image_sub_le_of_norm_fderiv_le hψ_diff hψ_norm
      (mem_closedBall_self hℓpos.le) (mem_closedBall_zero_iff.mpr hwnorm.le)
    rw [sub_zero, hwnorm, Real.norm_eq_abs] at hmvt
    have hψ0 : ψ 0 = u a := by simp [ψ, hφ0, mulG0]
    have hψw : ψ w = u (φ w) - ℓ * ‖G 0‖ := by
      simp only [ψ, mulG0, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
      rw [hwG0]
    rw [hψw, hψ0] at hmvt
    have htri : ℓ * ‖G 0‖ - (1536 / R) * ℓ ^ 2 ≤ |u (φ w) - u a| := by
      have h1 : -(1536 / R * ℓ ^ 2) ≤ u (φ w) - ℓ * ‖G 0‖ - u a := by
        have := (abs_le.mp hmvt).1
        rwa [mul_assoc, ← sq] at this
      have h2 := le_abs_self (u (φ w) - u a)
      linarith
    have hwedge_w : |u (φ w) - u a| ≤ δ' * R + ε' * (27 * ℓ) := by
      have h1 := wedge (φ w) (hdata w (ball_subset_ball (by linarith) hwball)).1
      have h2 := hφlip w hwball
      rw [hwnorm] at h2
      have h3 : ε' * ‖φ w - a‖ ≤ ε' * (27 * ℓ) := mul_le_mul_of_nonneg_left h2 hε
      linarith
    have hcomb : ‖G 0‖ * ℓ ≤ δ' * R + (1536 / R) * ℓ ^ 2 + 27 * ε' * ℓ := by linarith
    have hdiv : ‖G 0‖ ≤ (δ' * R + (1536 / R) * ℓ ^ 2 + 27 * ε' * ℓ) / ℓ :=
      (le_div_iff₀ hℓpos).mpr hcomb
    calc ‖G 0‖ ≤ (δ' * R + (1536 / R) * ℓ ^ 2 + 27 * ε' * ℓ) / ℓ := hdiv
      _ = δ' * R / ℓ + 1536 * ℓ / R + 27 * ε' := by field_simp [hℓpos.ne', hR.ne']
  -- Step 4: Optimize `ℓ`.
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · rw [Real.sqrt_zero, mul_zero, zero_add]
    by_contra hgt
    push Not at hgt
    set gap := ‖G 0‖ - 27 * ε'
    have hgap : 0 < gap := by linarith
    set ℓ := min (R / 256) (gap * R / 3072)
    have hℓpos : 0 < ℓ := lt_min (by positivity) (by positivity)
    have hℓlt : ℓ < R / 128 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have h1 := hstep ℓ hℓpos hℓlt
    simp only [zero_mul, zero_div, zero_add] at h1
    have hℓle : 1536 * ℓ / R ≤ gap / 2 := by
      have hle : ℓ ≤ gap * R / 3072 := min_le_right _ _
      have hmul : 1536 * ℓ ≤ 1536 * (gap * R / 3072) :=
        mul_le_mul_of_nonneg_left hle (by norm_num)
      have : 1536 * (gap * R / 3072) / R = gap / 2 := by field_simp [hR.ne']; ring
      exact (div_le_div_of_nonneg_right hmul hR.le).trans_eq this
    linarith
  · set ℓ := R * Real.sqrt (δ' / 1536)
    have hℓpos : 0 < ℓ := mul_pos hR (Real.sqrt_pos.mpr (by positivity))
    have hℓlt : ℓ < R / 128 := by
      have hsq : Real.sqrt (δ' / 1536) < 1 / 128 := by
        rw [Real.sqrt_lt' (by norm_num)]
        linarith
      calc ℓ = R * Real.sqrt (δ' / 1536) := rfl
        _ < R * (1 / 128) := mul_lt_mul_of_pos_left hsq hR
        _ = R / 128 := by ring
    have h1 := hstep ℓ hℓpos hℓlt
    have hsq1 : δ' * R / ℓ = Real.sqrt (1536 * δ') := by
      have hsq_pos : 0 < Real.sqrt (δ' / 1536) := Real.sqrt_pos.mpr (by positivity)
      have h1' : δ' * R / ℓ = δ' / Real.sqrt (δ' / 1536) := by
        dsimp only [ℓ]
        field_simp [hR.ne', hsq_pos.ne']
      rw [h1']
      apply Eq.symm
      rw [eq_div_iff hsq_pos.ne', ← Real.sqrt_mul (by positivity)]
      have hprod : 1536 * δ' * (δ' / 1536) = δ' ^ 2 := by ring
      rw [hprod, Real.sqrt_sq hδ]
    have hsq2 : 1536 * ℓ / R = Real.sqrt (1536 * δ') := by
      dsimp only [ℓ]
      have h1' : 1536 * (R * Real.sqrt (δ' / 1536)) / R = 1536 * Real.sqrt (δ' / 1536) := by
        field_simp [hR.ne']
      rw [h1', ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1536), ← Real.sqrt_mul (by positivity)]
      congr 1
      ring
    rw [hsq1, hsq2] at h1
    have hconst : 2 * Real.sqrt (1536 * δ') ≤ 79 * Real.sqrt δ' := by
      rw [Real.sqrt_mul (by norm_num)]
      have hnum : (2 * Real.sqrt 1536) ^ 2 ≤ (79 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have hnum' : 2 * Real.sqrt 1536 ≤ 79 := by nlinarith [Real.sqrt_nonneg 1536]
      have := mul_le_mul_of_nonneg_right hnum' (Real.sqrt_nonneg δ')
      linarith
    linarith

/-- **Lemma T (wedge slope bound for minimal graphs, zero prior slope assumption):**
if `u : ℂ → ℝ` is a smooth minimal graph on `ball a R` satisfying
`|u z - u a| ≤ δ' * R + ε' * ‖z - a‖` on `ball a (R/2)` with `79 * √δ' + 27 * ε' ≤ 1 / 2`,
then `‖utsMgGrad u a‖ ≤ 211 * √δ' + 72 * ε'` (and hence `‖fderiv ℝ u a‖ ≤ 211 * √δ' + 72 * ε'`). -/
theorem tilt_from_thinness_graph_wedge {u : ℂ → ℝ} {a : ℂ} {R δ' ε' : ℝ}
    (hR : 0 < R) (hδ : 0 ≤ δ') (hε : 0 ≤ ε')
    (smooth : ∀ z ∈ ball a R, ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z ∈ ball a R, MinimalGraphEquation u z)
    (wedge : ∀ z ∈ ball a (R / 2), |u z - u a| ≤ δ' * R + ε' * ‖z - a‖)
    (small : 79 * Real.sqrt δ' + 27 * ε' ≤ 1 / 2) :
    ‖utsMgGrad u a‖ ≤ 211 * Real.sqrt δ' + 72 * ε' ∧
      ‖fderiv ℝ u a‖ ≤ 211 * Real.sqrt δ' + 72 * ε' := by
  obtain ⟨φ, G, hφ0, hdata, hGbd⟩ :=
    tilt_from_thinness_gauss_bound hR hδ hε smooth minimal wedge
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (R / 64) := mem_ball_self (by positivity)
  have hrel := uts_mg_conformal_relation
    (by rw [hφ0]; exact (smooth a (mem_ball_self hR)).differentiableAt (by simp))
    ((hdata 0 h0).2.2.1.differentiableAt (by simp))
    (hdata 0 h0).2.2.2
  rw [hφ0] at hrel
  have hGhalf : ‖G 0‖ ≤ 1 / 2 := hGbd.trans small
  have hGsq : ‖G 0‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg (G 0)]
  have hnorm_rel : ‖utsMgGrad u a‖ * (1 - ‖G 0‖ ^ 2) ≤ 2 * ‖G 0‖ := by
    have h1 : ‖utsMgGrad u a‖ - ‖(starRingEnd ℂ) (utsMgGrad u a) * G 0 ^ 2‖ ≤
        ‖utsMgGrad u a - (starRingEnd ℂ) (utsMgGrad u a) * G 0 ^ 2‖ :=
      norm_sub_norm_le _ _
    rw [hrel, norm_mul, RCLike.norm_conj, norm_pow, norm_mul, Complex.norm_ofNat] at h1
    linarith
  have hgrad : ‖utsMgGrad u a‖ ≤ 211 * Real.sqrt δ' + 72 * ε' := by
    have h1 : (3 / 4 : ℝ) * ‖utsMgGrad u a‖ ≤ 2 * ‖G 0‖ := by
      have : (3 / 4 : ℝ) * ‖utsMgGrad u a‖ ≤ ‖utsMgGrad u a‖ * (1 - ‖G 0‖ ^ 2) := by
        nlinarith [norm_nonneg (utsMgGrad u a)]
      linarith
    have h2 : ‖utsMgGrad u a‖ ≤ (8 / 3 : ℝ) * ‖G 0‖ := by linarith
    have h3 : (8 / 3 : ℝ) * ‖G 0‖ ≤ (8 / 3 : ℝ) * (79 * Real.sqrt δ' + 27 * ε') :=
      mul_le_mul_of_nonneg_left hGbd (by norm_num)
    have h4 : (8 / 3 : ℝ) * (79 * Real.sqrt δ' + 27 * ε') ≤ 211 * Real.sqrt δ' + 72 * ε' := by
      nlinarith [Real.sqrt_nonneg δ']
    linarith
  exact ⟨hgrad, norm_fderiv_le_norm_utsMgGrad.trans hgrad⟩

/-- **Lemma T (between two `C¹` graphs, Consumer (2) of CM IV Part II / Node D3):**
if a smooth minimal graph `u` on `ball a R` lies between two differentiable functions
`f₁ ≤ u ≤ f₂` on `ball a R` with `‖fderiv ℝ f₁‖ ≤ ε'`, `‖fderiv ℝ f₂‖ ≤ ε'`,
`f₂ a - f₁ a ≤ δ' * R`, and `79 * √δ' + 27 * ε' ≤ 1 / 2`, then
`‖utsMgGrad u a‖ ≤ 211 * √δ' + 72 * ε'` and `‖fderiv ℝ u a‖ ≤ 211 * √δ' + 72 * ε'`. -/
theorem tilt_from_thinness_between_graphs {u f₁ f₂ : ℂ → ℝ} {a : ℂ} {R δ' ε' : ℝ}
    (hR : 0 < R) (hδ : 0 ≤ δ') (hε : 0 ≤ ε')
    (smooth : ∀ z ∈ ball a R, ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z ∈ ball a R, MinimalGraphEquation u z)
    (diff₁ : ∀ z ∈ ball a R, DifferentiableAt ℝ f₁ z)
    (diff₂ : ∀ z ∈ ball a R, DifferentiableAt ℝ f₂ z)
    (slope₁ : ∀ z ∈ ball a R, ‖fderiv ℝ f₁ z‖ ≤ ε')
    (slope₂ : ∀ z ∈ ball a R, ‖fderiv ℝ f₂ z‖ ≤ ε')
    (between : ∀ z ∈ ball a R, f₁ z ≤ u z ∧ u z ≤ f₂ z)
    (gap : f₂ a - f₁ a ≤ δ' * R)
    (small : 79 * Real.sqrt δ' + 27 * ε' ≤ 1 / 2) :
    ‖utsMgGrad u a‖ ≤ 211 * Real.sqrt δ' + 72 * ε' ∧
      ‖fderiv ℝ u a‖ ≤ 211 * Real.sqrt δ' + 72 * ε' := by
  refine tilt_from_thinness_graph_wedge hR hδ hε smooth minimal ?_ small
  intro z hz
  have hzR : z ∈ ball a R := ball_subset_ball (by linarith) hz
  have haR : a ∈ ball a R := mem_ball_self hR
  have hlip₁ : |f₁ z - f₁ a| ≤ ε' * ‖z - a‖ := by
    simpa only [Real.norm_eq_abs] using
      (convex_ball a R).norm_image_sub_le_of_norm_fderiv_le diff₁ slope₁ haR hzR
  have hlip₂ : |f₂ z - f₂ a| ≤ ε' * ‖z - a‖ := by
    simpa only [Real.norm_eq_abs] using
      (convex_ball a R).norm_image_sub_le_of_norm_fderiv_le diff₂ slope₂ haR hzR
  have ha_bet := between a haR
  have hz_bet := between z hzR
  rw [abs_le]
  have h1 := abs_le.mp hlip₁
  have h2 := abs_le.mp hlip₂
  constructor <;> linarith

/-! ### Part 2: General minimal surface piece with a `UniformTangentGraph` in a wedge -/

/-- **Lemma T (general surface form for `UniformTangentGraph`):**
if `G : UniformTangentGraph Y N p B ρ` (`0 < B`, `0 < ρ`) has unit normal `N p` perpendicular to
the tangent plane at `p` and satisfies the wedge bound
`|⟪X q - X p, e⟫| ≤ W + ε' * dist (X q) (X p)` on `G.parameter '' ball 0 ρ` for a unit vector `e`,
then `√(1 - ⟪e, N p⟫²) ≤ max (6 * √(B * W)) (4 * W / ρ) + 4 * ε'` and
`min ‖N p - e‖ ‖N p + e‖ ≤ Real.sqrt 2 * (max (6 * √(B * W)) (4 * W / ρ) + 4 * ε')`. -/
theorem tilt_from_thinness_uniform_tangent_graph {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {N : M → SurfaceEuclideanSpace} {p : M} {B ρ W ε' : ℝ}
    (hB : 0 < B) (hρ : 0 < ρ) (hW : 0 ≤ W) (hε : 0 ≤ ε')
    (hNp : ‖N p‖ = 1)
    (G : UniformTangentGraph Y N p B ρ)
    (perp0 : ∀ v : normalReferencePlane (N p),
      ⟪fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ G.parameter) 0 v, N p⟫ = 0)
    {e : SurfaceEuclideanSpace} (he : ‖e‖ = 1)
    (wedge : ∀ u ∈ ball (0 : normalReferencePlane (N p)) ρ,
      |⟪coordinateToEuclidean (Y (G.parameter u)) - coordinateToEuclidean (Y p), e⟫| ≤
        W + ε' * dist (coordinateToEuclidean (Y (G.parameter u))) (coordinateToEuclidean (Y p))) :
    let s := Real.sqrt (1 - ⟪e, N p⟫ ^ 2)
    let bound := max (6 * Real.sqrt (B * W)) (4 * W / ρ) + 4 * ε'
    s ≤ bound ∧ min ‖N p - e‖ ‖N p + e‖ ≤ Real.sqrt 2 * bound := by
  intro s bound
  let X := coordinateToEuclidean ∘ Y
  let F : normalReferencePlane (N p) → SurfaceEuclideanSpace := X ∘ G.parameter
  -- Step 1: 1D second-derivative bound `|⟪F u - X p, N p⟫| ≤ 8 * B * ‖u‖ ^ 2` along `t ↦ t • u`.
  have hh_bound : ∀ u ∈ ball (0 : normalReferencePlane (N p)) ρ,
      |⟪F u - X p, N p⟫| ≤ 8 * B * ‖u‖ ^ 2 := by
    intro u hu
    have hu_lt : ‖u‖ < ρ := mem_ball_zero_iff.mp hu
    let γ : ℝ → ℝ := fun t => ⟪N p, F (t • u) - X p⟫
    let γ' : ℝ → ℝ := fun t => ⟪N p, fderiv ℝ F (t • u) u⟫
    have htu_mem : ∀ t ∈ Icc (0 : ℝ) 1, t • u ∈ ball (0 : normalReferencePlane (N p)) ρ := by
      intro t ht
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg u) ht.2).trans_lt hu_lt
    have hγ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (γ' t) t := by
      intro t ht
      have hsm : ContDiffAt ℝ ∞ F (t • u) := G.smooth (t • u) (htu_mem t ht)
      have hdF : HasFDerivAt F (fderiv ℝ F (t • u)) (t • u) :=
        (hsm.differentiableAt (by simp)).hasFDerivAt
      let lineMap : ℝ →L[ℝ] normalReferencePlane (N p) :=
        (ContinuousLinearMap.id ℝ ℝ).smulRight u
      have hcomp := ((innerSL ℝ (N p)).hasFDerivAt.comp (t • u) (hdF.sub_const (X p))).comp t
        lineMap.hasFDerivAt
      simpa only [Function.comp_def, lineMap, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul,
        innerSL_apply_apply] using hcomp.hasDerivAt
    have hγ'_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt γ' ⟪N p, fderiv ℝ (fderiv ℝ F) (t • u) u u⟫ t := by
      intro t ht
      have hsm : ContDiffAt ℝ 2 F (t • u) :=
        (G.smooth (t • u) (htu_mem t ht)).of_le (by norm_num)
      have hddF : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (t • u)) (t • u) :=
        ((hsm.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      let lineMap : ℝ →L[ℝ] normalReferencePlane (N p) :=
        (ContinuousLinearMap.id ℝ ℝ).smulRight u
      have heval : HasFDerivAt (fun z => fderiv ℝ F z u)
          ((fderiv ℝ (fderiv ℝ F) (t • u)).flip u) (t • u) := by
        have h1 := hddF.clm_apply (hasFDerivAt_const u (t • u))
        convert h1 using 1
        ext v
        simp
      have hcomp := ((innerSL ℝ (N p)).hasFDerivAt.comp (t • u) heval).comp t lineMap.hasFDerivAt
      simpa only [Function.comp_def, lineMap, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul,
        ContinuousLinearMap.flip_apply, innerSL_apply_apply] using hcomp.hasDerivAt
    have hγ'_bound : ∀ t ∈ Icc (0 : ℝ) 1, |γ' t| ≤ 8 * B * ‖u‖ ^ 2 := by
      intro t ht
      have hdiff' : ∀ τ ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ γ' τ := fun τ hτ =>
        (hγ'_deriv τ hτ).differentiableAt
      have hnorm' : ∀ τ ∈ Icc (0 : ℝ) 1, ‖deriv γ' τ‖ ≤ 8 * B * ‖u‖ ^ 2 := by
        intro τ hτ
        rw [(hγ'_deriv τ hτ).deriv, Real.norm_eq_abs]
        calc |⟪N p, fderiv ℝ (fderiv ℝ F) (τ • u) u u⟫|
            ≤ ‖N p‖ * ‖fderiv ℝ (fderiv ℝ F) (τ • u) u u‖ := abs_real_inner_le_norm _ _
          _ ≤ 1 * (8 * B * ‖u‖ * ‖u‖) := by
              rw [hNp]
              exact mul_le_mul_of_nonneg_left (G.hessian (τ • u) (htu_mem τ hτ) u u) zero_le_one
          _ = 8 * B * ‖u‖ ^ 2 := by ring
      have hmvt' := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le hdiff' hnorm'
        ⟨le_rfl, zero_le_one⟩ ht
      have hγ'0 : γ' 0 = 0 := by
        dsimp only [γ']
        rw [zero_smul, real_inner_comm]
        exact perp0 u
      rw [hγ'0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_of_nonneg ht.1] at hmvt'
      exact hmvt'.trans (mul_le_of_le_one_right (by positivity) ht.2)
    have hdiff : ∀ τ ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ γ τ := fun τ hτ =>
      (hγ_deriv τ hτ).differentiableAt
    have hnorm : ∀ τ ∈ Icc (0 : ℝ) 1, ‖deriv γ τ‖ ≤ 8 * B * ‖u‖ ^ 2 := by
      intro τ hτ
      rw [(hγ_deriv τ hτ).deriv, Real.norm_eq_abs]
      exact hγ'_bound τ hτ
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le hdiff hnorm
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have hγ0 : γ 0 = 0 := by
      change ⟪N p, coordinateToEuclidean (Y (G.parameter ((0 : ℝ) • u))) -
        coordinateToEuclidean (Y p)⟫ = 0
      rw [zero_smul, G.center, sub_self, inner_zero_right]
    have hγ1 : γ 1 = ⟪F u - X p, N p⟫ := by
      dsimp only [γ]
      rw [one_smul, real_inner_comm]
    rw [hγ1, hγ0, sub_zero, sub_zero, Real.norm_eq_abs, norm_one, mul_one] at hmvt
    exact hmvt
  -- Step 2: Explicitly project `e` onto `normalReferencePlane (N p)` and prove `s ≤ bound`.
  have hv_in : e - ⟪e, N p⟫ • N p ∈ normalReferencePlane (N p) := by
    rw [normalReferencePlane_mem, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hNp]
    ring
  let v : normalReferencePlane (N p) := ⟨e - ⟪e, N p⟫ • N p, hv_in⟩
  have hv_mem : ⟪(v : SurfaceEuclideanSpace), N p⟫ = 0 := (normalReferencePlane_mem _ _).mp v.2
  have he_decomp : e = (v : SurfaceEuclideanSpace) + ⟪e, N p⟫ • N p := by
    change e = (e - ⟪e, N p⟫ • N p) + ⟪e, N p⟫ • N p
    abel
  have hv_norm_sq : ‖v‖ ^ 2 = 1 - ⟪e, N p⟫ ^ 2 := by
    have h1 : ‖e‖ ^ 2 = ‖(v : SurfaceEuclideanSpace)‖ ^ 2 + ⟪e, N p⟫ ^ 2 * ‖N p‖ ^ 2 := by
      calc ‖e‖ ^ 2 = ⟪e, e⟫ := (real_inner_self_eq_norm_sq e).symm
        _ = ⟪(v : SurfaceEuclideanSpace) + ⟪e, N p⟫ • N p,
              (v : SurfaceEuclideanSpace) + ⟪e, N p⟫ • N p⟫ := by rw [← he_decomp]
        _ = ⟪(v : SurfaceEuclideanSpace), (v : SurfaceEuclideanSpace)⟫ +
              2 * ⟪e, N p⟫ * ⟪(v : SurfaceEuclideanSpace), N p⟫ +
              ⟪e, N p⟫ ^ 2 * ⟪N p, N p⟫ := by
            rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_right,
              real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
              real_inner_comm (N p) (v : SurfaceEuclideanSpace)]
            ring
        _ = ‖(v : SurfaceEuclideanSpace)‖ ^ 2 + ⟪e, N p⟫ ^ 2 * ‖N p‖ ^ 2 := by
            rw [hv_mem, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
            ring
    rw [he, hNp] at h1
    change ‖(v : SurfaceEuclideanSpace)‖ ^ 2 = 1 - ⟪e, N p⟫ ^ 2
    linarith
  have hv_inner_e : ⟪(v : SurfaceEuclideanSpace), e⟫ = ‖v‖ ^ 2 := by
    conv_lhs => rw [he_decomp]
    rw [inner_add_right, real_inner_smul_right, hv_mem, mul_zero, add_zero,
      real_inner_self_eq_norm_sq]
    rfl
  have hs_eq : s = ‖v‖ := by
    dsimp only [s]
    rw [← hv_norm_sq, Real.sqrt_sq (norm_nonneg v)]
  have hs_le : s ≤ bound := by
    rw [hs_eq]
    by_cases hv0 : v = 0
    · rw [hv0, norm_zero]
      dsimp only [bound]
      have : 0 ≤ max (6 * Real.sqrt (B * W)) (4 * W / ρ) :=
        le_max_of_le_left (by positivity)
      linarith
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hstep : ∀ ℓ : ℝ, 0 < ℓ → ℓ < ρ → ‖v‖ ≤ W / ℓ + 8 * B * ℓ + 4 * ε' := by
      intro ℓ hℓpos hℓlt
      let u : normalReferencePlane (N p) := (ℓ / ‖v‖) • v
      have hunorm : ‖u‖ = ℓ := by
        rw [norm_smul, Real.norm_of_nonneg (div_pos hℓpos hvpos).le, div_mul_cancel₀ ℓ hvpos.ne']
      have huball : u ∈ ball (0 : normalReferencePlane (N p)) ρ := by
        rw [mem_ball_zero_iff, hunorm]
        exact hℓlt
      have hgraph := G.graph u huball
      have hdiff_eq : X (G.parameter u) - X p =
          (u : SurfaceEuclideanSpace) + ⟪F u - X p, N p⟫ • N p := by
        change coordinateToEuclidean (Y (G.parameter u)) - coordinateToEuclidean (Y p) = _
        rw [hgraph]
        abel
      have hproj_e : ⟪X (G.parameter u) - X p, e⟫ = ℓ * ‖v‖ + ⟪F u - X p, N p⟫ * ⟪N p, e⟫ := by
        rw [hdiff_eq, inner_add_left, real_inner_smul_left]
        have hu_e : ⟪(u : SurfaceEuclideanSpace), e⟫ = ℓ * ‖v‖ := by
          change ⟪(ℓ / ‖v‖) • (v : SurfaceEuclideanSpace), e⟫ = ℓ * ‖v‖
          rw [real_inner_smul_left, hv_inner_e]
          field_simp [hvpos.ne']
        rw [hu_e]
      have hNe : |⟪N p, e⟫| ≤ 1 := by
        have := abs_real_inner_le_norm (N p) e
        rwa [hNp, he, mul_one] at this
      have hhu := hh_bound u huball
      rw [hunorm] at hhu
      have hlow : ℓ * ‖v‖ - 8 * B * ℓ ^ 2 ≤ |⟪X (G.parameter u) - X p, e⟫| := by
        have hmul : |⟪F u - X p, N p⟫ * ⟪N p, e⟫| ≤ 8 * B * ℓ ^ 2 := by
          rw [abs_mul]
          calc |⟪F u - X p, N p⟫| * |⟪N p, e⟫| ≤ (8 * B * ℓ ^ 2) * 1 :=
                mul_le_mul hhu hNe (abs_nonneg _) (by positivity)
            _ = 8 * B * ℓ ^ 2 := mul_one _
        have h1 := (abs_le.mp hmul).1
        have h2 := le_abs_self (⟪X (G.parameter u) - X p, e⟫)
        linarith [hproj_e]
      have hup : |⟪X (G.parameter u) - X p, e⟫| ≤ W + 4 * ε' * ℓ := by
        have hw : |⟪X (G.parameter u) - X p, e⟫| ≤ W + ε' * dist (X (G.parameter u)) (X p) :=
          wedge u huball
        have ht : dist (X (G.parameter u)) (X p) ≤ 4 * ℓ := by
          have := G.travel u huball
          rwa [hunorm] at this
        have := mul_le_mul_of_nonneg_left ht hε
        linarith
      have hcomb : ‖v‖ * ℓ ≤ W + 8 * B * ℓ ^ 2 + 4 * ε' * ℓ := by linarith
      have hdiv : ‖v‖ ≤ (W + 8 * B * ℓ ^ 2 + 4 * ε' * ℓ) / ℓ := (le_div_iff₀ hℓpos).mpr hcomb
      calc ‖v‖ ≤ (W + 8 * B * ℓ ^ 2 + 4 * ε' * ℓ) / ℓ := hdiv
        _ = W / ℓ + 8 * B * ℓ + 4 * ε' := by field_simp [hℓpos.ne']
    rcases eq_or_lt_of_le hW with rfl | hWpos
    · by_contra hgt
      push Not at hgt
      dsimp only [bound] at hgt
      have hmax0 : max (6 * Real.sqrt (B * 0)) (4 * 0 / ρ) = 0 := by simp
      rw [hmax0, zero_add] at hgt
      set gap := ‖v‖ - 4 * ε'
      have hgap : 0 < gap := by linarith
      set ℓ := min (ρ / 2) (gap / (16 * B))
      have hℓpos : 0 < ℓ := lt_min (by positivity) (by positivity)
      have hℓlt : ℓ < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have h1 := hstep ℓ hℓpos hℓlt
      simp only [zero_div, zero_add] at h1
      have h2 : 8 * B * ℓ ≤ gap / 2 := by
        have hle : ℓ ≤ gap / (16 * B) := min_le_right _ _
        have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 8 * B)
        have hsimp : 8 * B * (gap / (16 * B)) = gap / 2 := by field_simp [hB.ne']; ring
        linarith
      linarith
    · by_cases hcase : Real.sqrt (W / (8 * B)) ≤ ρ / 2
      · set ℓ := Real.sqrt (W / (8 * B))
        have hℓpos : 0 < ℓ := Real.sqrt_pos.mpr (by positivity)
        have hℓlt : ℓ < ρ := lt_of_le_of_lt hcase (by linarith)
        have h1 := hstep ℓ hℓpos hℓlt
        have hsq1 : W / ℓ = Real.sqrt (8 * B * W) := by
          apply Eq.symm
          rw [eq_div_iff hℓpos.ne', ← Real.sqrt_mul (by positivity)]
          have hprod : 8 * B * W * (W / (8 * B)) = W ^ 2 := by field_simp [hB.ne']
          rw [hprod, Real.sqrt_sq hW]
        have hsq2 : 8 * B * ℓ = Real.sqrt (8 * B * W) := by
          dsimp only [ℓ]
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 8 * B), ← Real.sqrt_mul (by positivity)]
          congr 1
          field_simp [hB.ne']
          ring_nf
          exact (Real.sq_sqrt (by positivity)).symm
        rw [hsq1, hsq2] at h1
        have hconst : 2 * Real.sqrt (8 * B * W) ≤ 6 * Real.sqrt (B * W) := by
          have : 8 * B * W = 8 * (B * W) := by ring
          rw [this, Real.sqrt_mul (by norm_num)]
          have hnum : 2 * Real.sqrt 8 ≤ 6 := by
            have : (2 * Real.sqrt 8) ^ 2 ≤ (6 : ℝ) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
            nlinarith [Real.sqrt_nonneg 8]
          have := mul_le_mul_of_nonneg_right hnum (Real.sqrt_nonneg (B * W))
          linarith
        have hle_max : 6 * Real.sqrt (B * W) ≤ max (6 * Real.sqrt (B * W)) (4 * W / ρ) :=
          le_max_left _ _
        dsimp only [bound]
        linarith
      · push Not at hcase
        set ℓ := ρ / 2
        have hℓpos : 0 < ℓ := by positivity
        have hℓlt : ℓ < ρ := by dsimp only [ℓ]; linarith
        have h1 := hstep ℓ hℓpos hℓlt
        have hsq : ℓ ^ 2 < W / (8 * B) := (Real.lt_sqrt hℓpos.le).mp hcase
        have h8B : 8 * B * ℓ ≤ W / ℓ := by
          have hmul : 8 * B * ℓ ^ 2 ≤ W := by
            have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * B)).mp hsq
            linarith
          exact (le_div_iff₀ hℓpos).mpr (by linarith)
        have hWℓ : W / ℓ = 2 * W / ρ := by
          dsimp only [ℓ]
          field_simp [hρ.ne']
        have h2W : 2 * (2 * W / ρ) = 4 * W / ρ := by ring
        have hle_max : 4 * W / ρ ≤ max (6 * Real.sqrt (B * W)) (4 * W / ρ) := le_max_right _ _
        dsimp only [bound]
        linarith
  -- Step 3: Deduce `min ‖N p - e‖ ‖N p + e‖ ≤ √2 * bound` from `s ≤ bound`.
  refine ⟨hs_le, ?_⟩
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - ⟪e, N p⟫ ^ 2 := by
    dsimp only [s]
    rw [Real.sq_sqrt (by nlinarith [hv_norm_sq, sq_nonneg ‖v‖])]
  have hmin_le : min ‖N p - e‖ ‖N p + e‖ ≤ Real.sqrt 2 * s := by
    rcases le_or_gt 0 ⟪e, N p⟫ with hge | hlt
    · refine (min_le_left _ _).trans ?_
      have hsq : ‖N p - e‖ ^ 2 ≤ (Real.sqrt 2 * s) ^ 2 := by
        rw [norm_sub_sq_real, hNp, he, mul_pow, Real.sq_sqrt (by norm_num),
          real_inner_comm e (N p), hs_sq]
        have hle1 : ⟪e, N p⟫ ≤ 1 := by
          have := real_inner_le_norm e (N p)
          rwa [he, hNp, mul_one] at this
        nlinarith
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    · refine (min_le_right _ _).trans ?_
      have hsq : ‖N p + e‖ ^ 2 ≤ (Real.sqrt 2 * s) ^ 2 := by
        rw [norm_add_sq_real, hNp, he, mul_pow, Real.sq_sqrt (by norm_num),
          real_inner_comm e (N p), hs_sq]
        have hge_neg1 : -1 ≤ ⟪e, N p⟫ := by
          have := (abs_le.mp (abs_real_inner_le_norm e (N p))).1
          rwa [he, hNp, mul_one] at this
        nlinarith
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  exact hmin_le.trans (mul_le_mul_of_nonneg_left hs_le (Real.sqrt_nonneg 2))

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.norm_fderiv_le_norm_utsMgGrad
#print axioms TwoAxisHelicoid.tilt_from_thinness_gauss_bound
#print axioms TwoAxisHelicoid.tilt_from_thinness_graph_wedge
#print axioms TwoAxisHelicoid.tilt_from_thinness_between_graphs
#print axioms TwoAxisHelicoid.tilt_from_thinness_uniform_tangent_graph
