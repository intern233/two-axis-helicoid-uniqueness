import TwoAxisHelicoid.TubeOssermanClosing
import TwoAxisHelicoid.TubeSheetExchange
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.ConvexSourceLipschitz
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Measure.Area.OpenTarget
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.ContMDiff.OpenSubtype
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Fold rounding (study §4.16 (b))

Osserman's surgery at a true branch point leaves, after the V-slit exchange (§4.16 (a)), a
competitor that near a point of the double curve is a **fold**: two C² immersed half-sheets
`S₊` (upper half-plane) and `S₋` (lower half-plane) glued along the real axis, with conormal
angle at least `θ₀ > 0`. Review fix P10 asks to round the fold at a small scale `ρ`, saving
area `c₀ ρ²` with `c₀` independent of `ρ`, inside a ball of radius `C ρ` and within distance `ρ`.

## The Euclidean model: `fold_rounding_area_decrease`

At the origin write `T = ∂ₓS₊(0) = ∂ₓS₋(0)` (by `crease`), `n₊`, `n₋` for the conormals,
`μ± = ‖n±‖`, and `W = ½ (μ₊⁻¹ ∂_y S₊(0) − μ₋⁻¹ ∂_y S₋(0))`. The competitor is

`G = foldMap (S₊ + h₊ • W) (S₋ + h₋ • W)`,

where `h₊ = max (ε − a|x| − μ₊ y) 0` and `h₋ = max (ε − a|x| + μ₋ y) 0` are pyramid profiles
(`foldPyramid`). They agree on the crease, so `G` is again a fold.
* On each face of the pyramid the `y`-derivative of the rounded sheet is, to first order, the
  chord direction `½ (∂_y S₊ + (μ₊/μ₋) ∂_y S₋)` (respectively with `+` and `−` exchanged).
* Its part orthogonal to `T` is `(μ/2)(n̂₊ + n̂₋)`.
* Since the conormals make an angle `≥ θ₀`, `|n̂₊ + n̂₋| ≤ 2 · (3 + cos θ₀)/4`: the strict
  triangle inequality for the two tilted pieces (`fold_side_bound`).
* With the C² Taylor bounds this gives a **pointwise** density saving by the fixed factor
  `(7 + cos θ₀)/8` on the whole pyramid (`fold_face_bound`, `fold_half_density_le`).
* The saving is integrated over a ball of radius `∝ ρ` inside the pyramid. The pyramid edges are
  null lines (`fold_ae_ne_line`).

## The transfer: `fold_rounding_competitor`

This produces exactly the `rounding` input of `barrier_small_scale_rounding_contradiction`;
`fold_rounding_barrier_contradiction` checks the composition.
* The model competitor is pulled back through the bi-Lipschitz chart `ψ` on the region
  `D = B(p, ρ₀) ∩ ψ⁻¹ B(0, ρ₀/(2Kψ))`.
* Area is transported by `riemannianArea_precomp_on` (`fold_area_transport`).
* The values stay within `ρ` of the core, where `δ ≥ 1/2`, so the conformal distance is at most
  twice the Euclidean one (`fold_domain_edist_le_near_core`).
* The Lipschitz bound in the conformal metric is glued along segments
  (`fold_lipschitz_of_local`, built on `riemannian_unit_interval_bound` from TubeSheetExchange).
* `δ ≤ 1` makes the conformal distance dominate the Euclidean one (`fold_edist_le_domain`). This
  gives the integrability of the area densities.

## Interface notes

* `₊` and `₋` are not identifier characters in Lean. So the §4.16 names
  `S₊ S₋ smooth₊ second₊ immersion₊ …` are spelled `Spos Sneg smoothpos secondpos immersionpos …`.
  This is the convention of TubeOssermanExchange.
* The informal `model : …all hypotheses of fold_rounding_area_decrease with radius ρ₀ / Kψ…`
  is the structure `FoldModel Spos Sneg (ρ₀ / Kψ) θ₀ Λ`, whose fields are exactly those
  hypotheses.

Reused:
* `twoJacobian` and its lemmas, `euclideanAreaDensity`, `measurable_euclideanAreaDensity`;
* `riemannianArea_precomp_on`, `riemannianArea_congr_on_open`, `riemannianArea_closedBall_eq_ball`,
  `riemannianArea_restrictOpen`, `riemannianAreaDensity_restrictOpen`;
* `riemannian_edist_le_on_convex_source`, `edistOf_mono`, `riemannianEDistOf_le_restrictOpen`,
  `canonicalPositiveDomainMetric_inner`, `IsTubeRegionBarrier.near_core_lower`;
* `riemannian_unit_interval_bound` (TubeSheetExchange), and
  `barrier_small_scale_rounding_contradiction` (TubeOssermanClosing) for the composition check.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function MeasureTheory Topology InnerProductSpace Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open scoped Topology ContDiff RealInnerProductSpace NNReal ENNReal Real Manifold

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- The folded map: `Spos` on the closed upper half-plane, `Sneg` below. -/
def foldMap (Spos Sneg : ℂ → 𝔼) (z : ℂ) : 𝔼 := if 0 ≤ z.im then Spos z else Sneg z

/-- Conormal of the sheet `S` along the crease at `x` (component of `∂_y S` orthogonal to `∂_x S`). -/
def creaseConormal (S : ℂ → 𝔼) (x : ℝ) : 𝔼 :=
  fderiv ℝ S x I - (⟪fderiv ℝ S x I, fderiv ℝ S x 1⟫ / ‖fderiv ℝ S x 1‖ ^ 2) • fderiv ℝ S x 1

section TwoJacobian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem fold_twoJacobian_eq_of_orth {v w : E} {c : ℝ} (orth : ⟪v, w - c • v⟫ = 0) :
    twoJacobian v w = ‖v‖ * ‖w - c • v‖ := by
  rw [← twoJacobian_sub_smul v w c, twoJacobian_of_orthogonal orth]

theorem fold_exists_orth (v w : E) : ∃ c : ℝ, ⟪v, w - c • v⟫ = 0 := by
  by_cases hv : v = 0
  · exact ⟨0, by simp [hv]⟩
  refine ⟨⟪v, w⟫ / ⟪v, v⟫, ?_⟩
  have hvv : ⟪v, v⟫ ≠ 0 := (real_inner_self_pos.mpr hv).ne'
  rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ hvv, sub_self]

/-- `twoJacobian v ·` is subadditive. -/
theorem fold_twoJacobian_add_le (v w w' : E) :
    twoJacobian v (w + w') ≤ twoJacobian v w + twoJacobian v w' := by
  obtain ⟨c, hc⟩ := fold_exists_orth v w
  obtain ⟨c', hc'⟩ := fold_exists_orth v w'
  have split : w + w' - (c + c') • v = (w - c • v) + (w' - c' • v) := by
    rw [add_smul]; abel
  have hcc : ⟪v, w + w' - (c + c') • v⟫ = 0 := by
    rw [split, inner_add_right, hc, hc', add_zero]
  rw [fold_twoJacobian_eq_of_orth hc, fold_twoJacobian_eq_of_orth hc',
    fold_twoJacobian_eq_of_orth hcc, split, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)

theorem fold_twoJacobian_add_right_le (v w f : E) :
    twoJacobian v (w + f) ≤ twoJacobian v w + ‖v‖ * ‖f‖ := by
  have h1 := fold_twoJacobian_add_le v w f
  have h2 := twoJacobian_le_norm_mul v f
  linarith

theorem fold_twoJacobian_add_left_le (v e w : E) :
    twoJacobian (v + e) w ≤ twoJacobian v w + ‖e‖ * ‖w‖ := by
  have h1 := fold_twoJacobian_add_le w v e
  have h2 := twoJacobian_le_norm_mul w e
  rw [twoJacobian_comm (v + e) w, twoJacobian_comm v w, mul_comm]
  linarith

/-- Perturbation bound for the two-Jacobian. -/
theorem fold_twoJacobian_perturb_le (v e w f : E) :
    twoJacobian (v + e) (w + f) ≤ twoJacobian v w + ‖v‖ * ‖f‖ + ‖e‖ * (‖w‖ + ‖f‖) := by
  have h1 := fold_twoJacobian_add_left_le v e (w + f)
  have h2 := fold_twoJacobian_add_right_le v w f
  have h3 : ‖e‖ * ‖w + f‖ ≤ ‖e‖ * (‖w‖ + ‖f‖) :=
    mul_le_mul_of_nonneg_left (norm_add_le w f) (norm_nonneg e)
  linarith

theorem fold_twoJacobian_le_perturb (v e w f : E) :
    twoJacobian v w ≤ twoJacobian (v + e) (w + f) + ‖v + e‖ * ‖f‖ + ‖e‖ * (‖w + f‖ + ‖f‖) := by
  have h := fold_twoJacobian_perturb_le (v + e) (-e) (w + f) (-f)
  simp only [add_neg_cancel_right, norm_neg] at h
  exact h

/-- An immersion with lower bound `‖w‖ ≤ Λ ‖A w‖` has two-Jacobian at least `1/Λ²`. -/
theorem fold_twoJacobian_lower {A : ℂ →L[ℝ] E} {Λ : ℝ} (hΛ : 0 < Λ)
    (imm : ∀ w : ℂ, ‖w‖ ≤ Λ * ‖A w‖) : 1 / Λ ^ 2 ≤ twoJacobian (A 1) (A I) := by
  obtain ⟨c, hc⟩ := fold_exists_orth (A 1) (A I)
  rw [fold_twoJacobian_eq_of_orth hc]
  have e : A I - c • A 1 = A (I - (c : ℂ)) := by
    have hc' : ((c : ℝ) : ℂ) = c • (1 : ℂ) := by rw [Complex.real_smul, mul_one]
    rw [map_sub, hc', map_smul]
  have h1 : 1 ≤ Λ * ‖A 1‖ := by simpa using imm 1
  have hn : 1 ≤ ‖I - (c : ℂ)‖ := by
    have := Complex.abs_im_le_norm (I - (c : ℂ))
    simpa using this
  have h2 : 1 ≤ Λ * ‖A (I - (c : ℂ))‖ := le_trans hn (imm _)
  rw [e, div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (A 1), norm_nonneg (A (I - (c : ℂ))),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

/-- The half-sum of two conormals at angle `≥ θ₀`. -/
theorem fold_half_sum_norm_le {n n' : E} {μ μ' θ₀ : ℝ} (hμ : ‖n‖ = μ) (hμ' : ‖n'‖ = μ')
    (pos : 0 < μ) (pos' : 0 < μ') (folded : ⟪n, n'⟫ ≤ Real.cos θ₀ * (μ * μ')) :
    ‖(1 / 2 : ℝ) • n + (μ / (2 * μ')) • n'‖ ≤ (3 + Real.cos θ₀) / 4 * μ := by
  have hbpos : 0 < μ / (2 * μ') := by positivity
  have n1 : ‖(1 / 2 : ℝ) • n‖ = μ / 2 := by
    rw [norm_smul, hμ, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
  have n2 : ‖(μ / (2 * μ')) • n'‖ = μ / 2 := by
    rw [norm_smul, hμ', Real.norm_eq_abs, abs_of_pos hbpos]; field_simp
  have i12 : ⟪(1 / 2 : ℝ) • n, (μ / (2 * μ')) • n'⟫ = 1 / 2 * (μ / (2 * μ') * ⟪n, n'⟫) := by
    rw [real_inner_smul_left, real_inner_smul_right]
  have bfold : μ / (2 * μ') * ⟪n, n'⟫ ≤ μ / (2 * μ') * (Real.cos θ₀ * (μ * μ')) :=
    mul_le_mul_of_nonneg_left folded hbpos.le
  have bval : μ / (2 * μ') * (Real.cos θ₀ * (μ * μ')) = Real.cos θ₀ * μ ^ 2 / 2 := by
    field_simp
  have sq : ‖(1 / 2 : ℝ) • n + (μ / (2 * μ')) • n'‖ ^ 2 ≤ (1 + Real.cos θ₀) / 2 * μ ^ 2 := by
    rw [norm_add_sq_real, n1, n2, i12]
    nlinarith [bfold, bval]
  have cosLower := Real.neg_one_le_cos θ₀
  have q2 : (1 + Real.cos θ₀) / 2 * μ ^ 2 ≤ ((3 + Real.cos θ₀) / 4 * μ) ^ 2 := by
    nlinarith [sq_nonneg (1 - Real.cos θ₀), sq_nonneg μ, mul_nonneg (sq_nonneg (1 - Real.cos θ₀)) (sq_nonneg μ)]
  have qnn : 0 ≤ (3 + Real.cos θ₀) / 4 * μ := by
    have : 0 ≤ (3 + Real.cos θ₀) / 4 := by linarith
    exact mul_nonneg this pos.le
  have xnn := norm_nonneg ((1 / 2 : ℝ) • n + (μ / (2 * μ')) • n')
  nlinarith [sq.trans q2]

/-- One side of the fold: replacing `V` by the chord direction saves a fixed fraction. -/
theorem fold_side_bound {T V V' : E} {c c' μ μ' θ₀ : ℝ}
    (orth : ⟪T, V - c • T⟫ = 0) (orth' : ⟪T, V' - c' • T⟫ = 0)
    (hμ : ‖V - c • T‖ = μ) (hμ' : ‖V' - c' • T‖ = μ') (pos : 0 < μ) (pos' : 0 < μ')
    (folded : ⟪V - c • T, V' - c' • T⟫ ≤ Real.cos θ₀ * (μ * μ')) :
    twoJacobian T (V - μ • ((1 / 2 : ℝ) • (μ⁻¹ • V - μ'⁻¹ • V'))) ≤
      (3 + Real.cos θ₀) / 4 * twoJacobian T V := by
  have hμ0 : μ ≠ 0 := pos.ne'
  have hμ'0 : μ' ≠ 0 := pos'.ne'
  have ident : V - μ • ((1 / 2 : ℝ) • (μ⁻¹ • V - μ'⁻¹ • V')) - ((c + μ / μ' * c') / 2) • T =
      (1 / 2 : ℝ) • (V - c • T) + (μ / (2 * μ')) • (V' - c' • T) := by
    match_scalars <;> field_simp <;> ring
  have orthX : ⟪T, V - μ • ((1 / 2 : ℝ) • (μ⁻¹ • V - μ'⁻¹ • V')) -
      ((c + μ / μ' * c') / 2) • T⟫ = 0 := by
    rw [ident, inner_add_right, real_inner_smul_right, real_inner_smul_right, orth, orth']
    ring
  rw [fold_twoJacobian_eq_of_orth orthX, fold_twoJacobian_eq_of_orth orth, ident, hμ]
  have hb := fold_half_sum_norm_le (n := V - c • T) (n' := V' - c' • T) hμ hμ' pos pos' folded
  calc ‖T‖ * ‖(1 / 2 : ℝ) • (V - c • T) + (μ / (2 * μ')) • (V' - c' • T)‖
      ≤ ‖T‖ * ((3 + Real.cos θ₀) / 4 * μ) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = (3 + Real.cos θ₀) / 4 * (‖T‖ * μ) := by ring

/-- The pointwise saving on one face of the rounding pyramid. -/
theorem fold_face_bound {A D : ℂ →L[ℝ] E} {W M : E} {s t₀ q₀ B₀ m Λ : ℝ}
    (hq₀ : 0 ≤ q₀) (hq₁ : q₀ ≤ 1) (hΛ : 0 < Λ) (ht₀ : t₀ ≤ 1)
    (hJ : twoJacobian (A 1) M ≤ q₀ * twoJacobian (A 1) (A I))
    (hA : ‖A‖ ≤ B₀) (hM : ‖M‖ ≤ m)
    (hD : ‖D - A‖ ≤ t₀) (hs : |s| * ‖W‖ ≤ t₀)
    (imm : ∀ w : ℂ, ‖w‖ ≤ Λ * ‖D w‖)
    (small : t₀ * (3 * B₀ + 2 * m + 5) ≤ (1 - q₀) / (2 * Λ ^ 2)) :
    twoJacobian (D 1 + s • W) (D I + (M - A I)) ≤ (1 + q₀) / 2 * twoJacobian (D 1) (D I) := by
  have t0nn : 0 ≤ t₀ := le_trans (mul_nonneg (abs_nonneg s) (norm_nonneg W)) hs
  have B0nn : 0 ≤ B₀ := le_trans (norm_nonneg _) hA
  have nA1 : ‖A 1‖ ≤ B₀ := by
    have h := A.le_opNorm 1
    rw [norm_one, mul_one] at h
    exact h.trans hA
  have nAI : ‖A I‖ ≤ B₀ := by
    have h := A.le_opNorm I
    rw [Complex.norm_I, mul_one] at h
    exact h.trans hA
  have nE1 : ‖(D - A) 1‖ ≤ t₀ := by
    have h := (D - A).le_opNorm 1
    rw [norm_one, mul_one] at h
    exact h.trans hD
  have nEI : ‖(D - A) I‖ ≤ t₀ := by
    have h := (D - A).le_opNorm I
    rw [Complex.norm_I, mul_one] at h
    exact h.trans hD
  have eD1 : A 1 + (D - A) 1 = D 1 := by rw [sub_apply]; abel
  have eDI : A I + (D - A) I = D I := by rw [sub_apply]; abel
  have nD1 : ‖D 1‖ ≤ B₀ + 1 := by
    rw [← eD1]
    have h := norm_add_le (A 1) ((D - A) 1)
    linarith
  have nDI : ‖D I‖ ≤ B₀ + 1 := by
    rw [← eDI]
    have h := norm_add_le (A I) ((D - A) I)
    linarith
  have e1 : D 1 + s • W = A 1 + ((D - A) 1 + s • W) := by
    rw [sub_apply]; abel
  have e2 : D I + (M - A I) = M + (D - A) I := by
    rw [sub_apply]; abel
  have upper := fold_twoJacobian_perturb_le (A 1) ((D - A) 1 + s • W) M ((D - A) I)
  rw [← e1, ← e2] at upper
  have ne : ‖(D - A) 1 + s • W‖ ≤ 2 * t₀ := by
    have h := norm_add_le ((D - A) 1) (s • W)
    rw [norm_smul, Real.norm_eq_abs] at h
    linarith
  have lower := fold_twoJacobian_le_perturb (A 1) ((D - A) 1) (A I) ((D - A) I)
  rw [eD1, eDI] at lower
  have JF := fold_twoJacobian_lower hΛ imm
  have u1 : ‖A 1‖ * ‖(D - A) I‖ ≤ B₀ * t₀ := mul_le_mul nA1 nEI (norm_nonneg _) B0nn
  have u2 : ‖(D - A) 1 + s • W‖ * (‖M‖ + ‖(D - A) I‖) ≤ 2 * t₀ * (m + t₀) :=
    mul_le_mul ne (add_le_add hM nEI)
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (by norm_num) t0nn)
  have l1 : ‖D 1‖ * ‖(D - A) I‖ ≤ (B₀ + 1) * t₀ :=
    mul_le_mul nD1 nEI (norm_nonneg _) (by linarith)
  have l2 : ‖(D - A) 1‖ * (‖D I‖ + ‖(D - A) I‖) ≤ t₀ * (B₀ + 1 + t₀) :=
    mul_le_mul nE1 (add_le_add nDI nEI) (add_nonneg (norm_nonneg _) (norm_nonneg _)) t0nn
  have JAI : twoJacobian (A 1) (A I) ≤ twoJacobian (D 1) (D I) +
      ((B₀ + 1) * t₀ + t₀ * (B₀ + 1 + t₀)) := by linarith
  have JG : twoJacobian (D 1 + s • W) (D I + (M - A I)) ≤
      twoJacobian (A 1) M + (B₀ * t₀ + 2 * t₀ * (m + t₀)) := by linarith
  have Xnn : 0 ≤ (B₀ + 1) * t₀ + t₀ * (B₀ + 1 + t₀) :=
    add_nonneg (mul_nonneg (by linarith) t0nn) (mul_nonneg t0nn (by linarith))
  have qX : q₀ * ((B₀ + 1) * t₀ + t₀ * (B₀ + 1 + t₀)) ≤ (B₀ + 1) * t₀ + t₀ * (B₀ + 1 + t₀) :=
    mul_le_of_le_one_left Xnn hq₁
  have qJ : q₀ * twoJacobian (A 1) (A I) ≤ q₀ * (twoJacobian (D 1) (D I) +
      ((B₀ + 1) * t₀ + t₀ * (B₀ + 1 + t₀))) := mul_le_mul_of_nonneg_left JAI hq₀
  have tt : t₀ * t₀ ≤ t₀ := mul_le_of_le_one_left t0nn ht₀
  have XY : (B₀ + 1) * t₀ + t₀ * (B₀ + 1 + t₀) + (B₀ * t₀ + 2 * t₀ * (m + t₀)) ≤
      t₀ * (3 * B₀ + 2 * m + 5) := by linarith
  have JFsmall : (1 - q₀) / (2 * Λ ^ 2) ≤ (1 - q₀) / 2 * twoJacobian (D 1) (D I) := by
    have e : (1 - q₀) / (2 * Λ ^ 2) = (1 - q₀) / 2 * (1 / Λ ^ 2) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left JF (by linarith)
  have expand : q₀ * (twoJacobian (D 1) (D I) + ((B₀ + 1) * t₀ + t₀ * (B₀ + 1 + t₀))) =
      q₀ * twoJacobian (D 1) (D I) + q₀ * ((B₀ + 1) * t₀ + t₀ * (B₀ + 1 + t₀)) := by ring
  have final : (1 + q₀) / 2 * twoJacobian (D 1) (D I) =
      q₀ * twoJacobian (D 1) (D I) + (1 - q₀) / 2 * twoJacobian (D 1) (D I) := by ring
  rw [final]
  linarith

end TwoJacobian



section Analysis

/-- First-derivative Taylor bound from the second-derivative bound. -/
theorem fold_fderiv_sub_le {S : ℂ → 𝔼} {ρ₀ Λ : ℝ} (positive : 0 < ρ₀)
    (smooth : ContDiffOn ℝ 2 S (ball 0 ρ₀))
    (second : ∀ z ∈ ball (0 : ℂ) ρ₀, ‖iteratedFDeriv ℝ 2 S z‖ ≤ Λ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) ρ₀) :
    ‖fderiv ℝ S z - fderiv ℝ S 0‖ ≤ Λ * ‖z‖ := by
  have diff : ∀ w ∈ ball (0 : ℂ) ρ₀, DifferentiableAt ℝ (fderiv ℝ S) w := by
    intro w hw
    have hS : ContDiffAt ℝ 2 S w := smooth.contDiffAt (isOpen_ball.mem_nhds hw)
    exact (hS.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have bound : ∀ w ∈ ball (0 : ℂ) ρ₀, ‖fderiv ℝ (fderiv ℝ S) w‖ ≤ Λ := by
    intro w hw
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact second w hw
  have h := (convex_ball (0 : ℂ) ρ₀).norm_image_sub_le_of_norm_fderiv_le diff bound
    (mem_ball_self positive) hz
  simpa using h

theorem fold_second_nonneg {S : ℂ → 𝔼} {ρ₀ Λ : ℝ} (positive : 0 < ρ₀)
    (second : ∀ z ∈ ball (0 : ℂ) ρ₀, ‖iteratedFDeriv ℝ 2 S z‖ ≤ Λ) : 0 ≤ Λ :=
  le_trans (norm_nonneg _) (second 0 (mem_ball_self positive))

theorem fold_fderiv_norm_le {S : ℂ → 𝔼} {ρ₀ Λ : ℝ} (positive : 0 < ρ₀)
    (smooth : ContDiffOn ℝ 2 S (ball 0 ρ₀))
    (second : ∀ z ∈ ball (0 : ℂ) ρ₀, ‖iteratedFDeriv ℝ 2 S z‖ ≤ Λ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) ρ₀) :
    ‖fderiv ℝ S z‖ ≤ ‖fderiv ℝ S 0‖ + Λ * ρ₀ := by
  have h := fold_fderiv_sub_le positive smooth second hz
  have hΛ := fold_second_nonneg positive second
  have hzn : ‖z‖ < ρ₀ := mem_ball_zero_iff.mp hz
  have h2 : Λ * ‖z‖ ≤ Λ * ρ₀ := mul_le_mul_of_nonneg_left hzn.le hΛ
  calc ‖fderiv ℝ S z‖ = ‖fderiv ℝ S 0 + (fderiv ℝ S z - fderiv ℝ S 0)‖ := by
        rw [add_sub_cancel]
    _ ≤ ‖fderiv ℝ S 0‖ + ‖fderiv ℝ S z - fderiv ℝ S 0‖ := norm_add_le _ _
    _ ≤ ‖fderiv ℝ S 0‖ + Λ * ρ₀ := by linarith

theorem fold_lipschitzOn_ball {S : ℂ → 𝔼} {ρ₀ Λ : ℝ} (positive : 0 < ρ₀)
    (smooth : ContDiffOn ℝ 2 S (ball 0 ρ₀))
    (second : ∀ z ∈ ball (0 : ℂ) ρ₀, ‖iteratedFDeriv ℝ 2 S z‖ ≤ Λ) :
    LipschitzOnWith (Real.toNNReal (‖fderiv ℝ S 0‖ + Λ * ρ₀)) S (ball 0 ρ₀) := by
  have hΛ := fold_second_nonneg positive second
  have nn : 0 ≤ ‖fderiv ℝ S 0‖ + Λ * ρ₀ := add_nonneg (norm_nonneg _) (mul_nonneg hΛ positive.le)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have diff : ∀ w ∈ ball (0 : ℂ) ρ₀, DifferentiableAt ℝ S w := fun w hw =>
    (smooth.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by norm_num)
  have h := (convex_ball (0 : ℂ) ρ₀).norm_image_sub_le_of_norm_fderiv_le diff
    (fun w hw => fold_fderiv_norm_le positive smooth second hw) hy hx
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ nn]
  exact h

/-- Along a common crease the tangential derivatives agree. -/
theorem fold_crease_fderiv {Spos Sneg : ℂ → 𝔼} {ρ₀ : ℝ} (positive : 0 < ρ₀)
    (dp : DifferentiableAt ℝ Spos 0) (dm : DifferentiableAt ℝ Sneg 0)
    (crease : ∀ x : ℝ, |x| < ρ₀ → Spos x = Sneg x) :
    fderiv ℝ Spos 0 1 = fderiv ℝ Sneg 0 1 := by
  have hof := (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hp := dp.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hof (by simp)
  have hm := dm.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hof (by simp)
  have ev : (Sneg ∘ fun y : ℝ => ((id y : ℝ) : ℂ)) =ᶠ[𝓝 (0 : ℝ)]
      (Spos ∘ fun y : ℝ => ((id y : ℝ) : ℂ)) := by
    have hmem : Set.Ioo (-ρ₀) ρ₀ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) positive
    filter_upwards [hmem] with t ht
    simp only [Function.comp_apply, id]
    exact (crease t (abs_lt.mpr ⟨ht.1, ht.2⟩)).symm
  have hm' := hp.congr_of_eventuallyEq ev
  have := hm.unique hm'
  simpa using this.symm

/-- **Gluing along the crease.** Two Lipschitz sheets that agree on the real axis fold to a
Lipschitz map on any convex set. -/
theorem fold_foldMap_lipschitzOn {Spos Sneg : ℂ → 𝔼} {s : Set ℂ} (hs : Convex ℝ s) {K : ℝ≥0}
    (hp : LipschitzOnWith K Spos s) (hm : LipschitzOnWith K Sneg s)
    (crease : ∀ z ∈ s, z.im = 0 → Spos z = Sneg z) :
    LipschitzOnWith K (foldMap Spos Sneg) s := by
  have cross : ∀ x ∈ s, ∀ y ∈ s, 0 ≤ x.im → y.im < 0 →
      dist (Spos x) (Sneg y) ≤ K * dist x y := by
    intro x hx y hy hxi hyi
    have hden : 0 < x.im - y.im := by linarith
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = x.im / (x.im - y.im) := ⟨_, rfl⟩
    have t0 : 0 ≤ t := by rw [ht]; exact div_nonneg hxi hden.le
    have t1 : t ≤ 1 := by rw [ht, div_le_one hden]; linarith
    have hcs : x + t • (y - x) ∈ s := hs.add_smul_sub_mem hx hy ⟨t0, t1⟩
    have hcim : (x + t • (y - x)).im = 0 := by
      rw [Complex.add_im, Complex.smul_im, Complex.sub_im, smul_eq_mul, ht]
      field_simp
      ring
    have d1 : dist x (x + t • (y - x)) = t * dist x y := by
      rw [dist_eq_norm, dist_eq_norm, show x - (x + t • (y - x)) = -(t • (y - x)) by abel,
        norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg t0, norm_sub_rev]
    have d2 : dist (x + t • (y - x)) y = (1 - t) * dist x y := by
      rw [dist_eq_norm, dist_eq_norm,
        show x + t • (y - x) - y = (1 - t) • (x - y) by rw [sub_smul, one_smul, smul_sub, smul_sub]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    calc dist (Spos x) (Sneg y) ≤ dist (Spos x) (Spos (x + t • (y - x))) +
          dist (Spos (x + t • (y - x))) (Sneg y) := dist_triangle _ _ _
      _ = dist (Spos x) (Spos (x + t • (y - x))) + dist (Sneg (x + t • (y - x))) (Sneg y) := by
          rw [crease _ hcs hcim]
      _ ≤ K * dist x (x + t • (y - x)) + K * dist (x + t • (y - x)) y :=
          add_le_add (hp.dist_le_mul x hx _ hcs) (hm.dist_le_mul _ hcs y hy)
      _ = K * dist x y := by rw [d1, d2]; ring
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  by_cases hxi : 0 ≤ x.im
  · by_cases hyi : 0 ≤ y.im
    · have ex : foldMap Spos Sneg x = Spos x := ite_eq_left hxi
      have ey : foldMap Spos Sneg y = Spos y := ite_eq_left hyi
      rw [ex, ey]
      exact hp.dist_le_mul x hx y hy
    · have ex : foldMap Spos Sneg x = Spos x := ite_eq_left hxi
      have ey : foldMap Spos Sneg y = Sneg y := ite_eq_right hyi
      rw [ex, ey]
      exact cross x hx y hy hxi (not_le.mp hyi)
  · by_cases hyi : 0 ≤ y.im
    · have ex : foldMap Spos Sneg x = Sneg x := ite_eq_right hxi
      have ey : foldMap Spos Sneg y = Spos y := ite_eq_left hyi
      rw [ex, ey, dist_comm, dist_comm x y]
      exact cross y hy x hx hyi (not_le.mp hxi)
    · have ex : foldMap Spos Sneg x = Sneg x := ite_eq_right hxi
      have ey : foldMap Spos Sneg y = Sneg y := ite_eq_right hyi
      rw [ex, ey]
      exact hm.dist_le_mul x hx y hy

theorem foldMap_eventuallyEq_upper (Spos Sneg : ℂ → 𝔼) {z : ℂ} (hz : 0 < z.im) :
    foldMap Spos Sneg =ᶠ[𝓝 z] Spos := by
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with w hw
  exact ite_eq_left (le_of_lt hw)

theorem foldMap_eventuallyEq_lower (Spos Sneg : ℂ → 𝔼) {z : ℂ} (hz : z.im < 0) :
    foldMap Spos Sneg =ᶠ[𝓝 z] Sneg := by
  filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hz] with w hw
  exact ite_eq_right (not_le.mpr hw)

end Analysis

section Pyramid

/-- The rounding profile `max (ε - a |x| - μ y) 0` over one half-plane. -/
def foldPyramid (ε a μ : ℝ) (z : ℂ) : ℝ := max (ε - a * |z.re| - μ * z.im) 0

theorem foldPyramid_nonneg (ε a μ : ℝ) (z : ℂ) : 0 ≤ foldPyramid ε a μ z := le_max_right _ _

theorem foldPyramid_le {ε a μ : ℝ} (hε : 0 ≤ ε) (ha : 0 ≤ a) {z : ℂ} (side : 0 ≤ μ * z.im) :
    foldPyramid ε a μ z ≤ ε := by
  unfold foldPyramid
  apply max_le _ hε
  have := mul_nonneg ha (abs_nonneg z.re)
  linarith

theorem foldPyramid_real (ε a μ : ℝ) (x : ℝ) : foldPyramid ε a μ x = max (ε - a * |x|) 0 := by
  simp [foldPyramid]

theorem foldPyramid_sub_le {ε a μ : ℝ} (ha : 0 ≤ a) (z w : ℂ) :
    |foldPyramid ε a μ z - foldPyramid ε a μ w| ≤ (a + |μ|) * ‖z - w‖ := by
  unfold foldPyramid
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have e : (ε - a * |z.re| - μ * z.im) - (ε - a * |w.re| - μ * w.im) =
      a * (|w.re| - |z.re|) + μ * (w.im - z.im) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha]
  have h2 : |(|w.re| - |z.re|)| ≤ ‖z - w‖ := by
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [abs_sub_comm, ← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  have h3 : |w.im - z.im| ≤ ‖z - w‖ := by
    rw [abs_sub_comm, ← Complex.sub_im]
    exact Complex.abs_im_le_norm _
  have h4 := mul_le_mul_of_nonneg_left h2 ha
  have h5 := mul_le_mul_of_nonneg_left h3 (abs_nonneg μ)
  linarith

theorem foldPyramid_smul_lipschitzOn {ε a μ : ℝ} (ha : 0 ≤ a) (W : 𝔼) (s : Set ℂ) :
    LipschitzOnWith (Real.toNNReal ((a + |μ|) * ‖W‖)) (fun z => foldPyramid ε a μ z • W) s := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x _ y _
  have nn : 0 ≤ (a + |μ|) * ‖W‖ := mul_nonneg (add_nonneg ha (abs_nonneg μ)) (norm_nonneg W)
  rw [Real.coe_toNNReal _ nn, dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul,
    Real.norm_eq_abs]
  have := foldPyramid_sub_le (ε := ε) (μ := μ) ha x y
  calc |foldPyramid ε a μ x - foldPyramid ε a μ y| * ‖W‖ ≤ (a + |μ|) * ‖x - y‖ * ‖W‖ :=
        mul_le_mul_of_nonneg_right this (norm_nonneg W)
    _ = (a + |μ|) * ‖W‖ * ‖x - y‖ := by ring

theorem foldPyramid_support {ε a μ : ℝ} (ha : 0 < a) (hμ : μ ≠ 0) {z : ℂ}
    (side : 0 ≤ μ * z.im) (pos : 0 < foldPyramid ε a μ z) : ‖z‖ < ε / a + ε / |μ| := by
  unfold foldPyramid at pos
  have hpos : 0 < ε - a * |z.re| - μ * z.im := (lt_max_iff.mp pos).resolve_right (lt_irrefl 0)
  have h1 : |z.re| < ε / a := by
    rw [lt_div_iff₀ ha]
    nlinarith [abs_nonneg z.re]
  have h2 : |z.im| < ε / |μ| := by
    rw [lt_div_iff₀ (abs_pos.mpr hμ)]
    have e : |z.im| * |μ| = μ * z.im := by
      rw [← abs_mul, mul_comm, abs_of_nonneg side]
    rw [e]
    nlinarith [mul_nonneg ha.le (abs_nonneg z.re)]
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ < ε / a + ε / |μ| := add_lt_add h1 h2

theorem foldPyramid_eventually_zero {ε a μ : ℝ} {z : ℂ}
    (neg : ε - a * |z.re| - μ * z.im < 0) :
    foldPyramid ε a μ =ᶠ[𝓝 z] fun _ => 0 := by
  have hc : Continuous fun w : ℂ => ε - a * |w.re| - μ * w.im := by fun_prop
  filter_upwards [(isOpen_lt hc continuous_const).mem_nhds neg] with w hw
  exact max_eq_right (le_of_lt hw)

theorem foldPyramid_eventually_affine {ε a μ : ℝ} {z : ℂ}
    (pos : 0 < ε - a * |z.re| - μ * z.im) (hre : z.re ≠ 0) :
    ∃ σ : ℝ, |σ| = 1 ∧ foldPyramid ε a μ =ᶠ[𝓝 z]
      fun w => ε + ((-(a * σ)) • reCLM + (-μ) • imCLM : ℂ →L[ℝ] ℝ) w := by
  have hc : Continuous fun w : ℂ => ε - a * |w.re| - μ * w.im := by fun_prop
  rcases lt_or_gt_of_ne hre with hneg | hposre
  · refine ⟨-1, by simp, ?_⟩
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds pos,
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds hneg] with w hw hwre
    have hw' : 0 < ε - a * |w.re| - μ * w.im := hw
    have hwre' : w.re < 0 := hwre
    unfold foldPyramid
    rw [max_eq_left hw'.le, abs_of_neg hwre']
    simp only [_root_.add_apply, _root_.smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      smul_eq_mul]
    ring
  · refine ⟨1, by simp, ?_⟩
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds pos,
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hposre] with w hw hwre
    have hw' : 0 < ε - a * |w.re| - μ * w.im := hw
    have hwre' : 0 < w.re := hwre
    unfold foldPyramid
    rw [max_eq_left hw'.le, abs_of_pos hwre']
    simp only [_root_.add_apply, _root_.smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      smul_eq_mul]
    ring

end Pyramid

section Density

theorem fold_sheet_hasFDerivAt {S : ℂ → 𝔼} {h : ℂ → ℝ} {W : 𝔼} {z : ℂ} {α : ℝ}
    {ℓ : ℂ →L[ℝ] ℝ} (hS : DifferentiableAt ℝ S z) (hh : h =ᶠ[𝓝 z] fun w => α + ℓ w) :
    HasFDerivAt (fun w => S w + h w • W) (fderiv ℝ S z + ℓ.smulRight W) z := by
  have h1 : HasFDerivAt (fun w => α + ℓ w) ℓ z := (ℓ.hasFDerivAt).const_add α
  have h2 : HasFDerivAt (fun w => (α + ℓ w) • W) (ℓ.smulRight W) z := h1.smul_const W
  have h3 : HasFDerivAt (fun w => h w • W) (ℓ.smulRight W) z := by
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hh] with w hw
    rw [hw]
  exact hS.hasFDerivAt.add h3

theorem fold_sheet_density {S : ℂ → 𝔼} {h : ℂ → ℝ} {W : 𝔼} {z : ℂ} {α : ℝ}
    {ℓ : ℂ →L[ℝ] ℝ} (hS : DifferentiableAt ℝ S z) (hh : h =ᶠ[𝓝 z] fun w => α + ℓ w) :
    euclideanAreaDensity (fun w => S w + h w • W) z =
      twoJacobian (fderiv ℝ S z 1 + ℓ 1 • W) (fderiv ℝ S z I + ℓ I • W) := by
  unfold euclideanAreaDensity
  rw [(fold_sheet_hasFDerivAt hS hh).fderiv]
  simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply]

theorem fold_density_congr {u v : ℂ → 𝔼} {z : ℂ} (h : u =ᶠ[𝓝 z] v) :
    euclideanAreaDensity u z = euclideanAreaDensity v z := by
  unfold euclideanAreaDensity
  rw [h.fderiv_eq]

theorem fold_riemannianAreaDensity_euclidean (u : ℂ → 𝔼) (z : ℂ) :
    riemannianAreaDensity (euclideanMetric (E := 𝔼)) u z = euclideanAreaDensity u z := by
  simp only [riemannianAreaDensity, mfderiv_eq_fderiv]
  rfl

theorem fold_riemannianArea_euclidean (u : ℂ → 𝔼) (s : Set ℂ) :
    riemannianArea (euclideanMetric (E := 𝔼)) u s = ∫ z in s, euclideanAreaDensity u z := by
  unfold riemannianArea
  simp only [fold_riemannianAreaDensity_euclidean]

/-- Bounded density for maps that are Lipschitz on an open neighbourhood. -/
theorem fold_density_le_of_lipschitzOn {u : ℂ → 𝔼} {K : ℝ≥0} {U : Set ℂ} {z : ℂ}
    (hU : U ∈ 𝓝 z) (hlip : LipschitzOnWith K u U) : euclideanAreaDensity u z ≤ (K : ℝ) ^ 2 := by
  have hD := norm_fderiv_le_of_lipschitzOn ℝ hU hlip
  have h1 : ‖fderiv ℝ u z 1‖ ≤ K := by
    have := (fderiv ℝ u z).le_opNorm 1
    rw [norm_one, mul_one] at this
    exact this.trans hD
  have hI : ‖fderiv ℝ u z I‖ ≤ K := by
    have := (fderiv ℝ u z).le_opNorm I
    rw [Complex.norm_I, mul_one] at this
    exact this.trans hD
  calc euclideanAreaDensity u z ≤ ‖fderiv ℝ u z 1‖ * ‖fderiv ℝ u z I‖ :=
        twoJacobian_le_norm_mul _ _
    _ ≤ (K : ℝ) * K := mul_le_mul h1 hI (norm_nonneg _) K.coe_nonneg
    _ = (K : ℝ) ^ 2 := (pow_two _).symm

theorem fold_integrableOn_of_lipschitzOn {u : ℂ → 𝔼} {K : ℝ≥0} {U s : Set ℂ}
    (hU : IsOpen U) (hsU : s ⊆ U) (hs : MeasurableSet s) (hfin : volume s ≠ ⊤)
    (hlip : LipschitzOnWith K u U) : IntegrableOn (euclideanAreaDensity u) s := by
  refine Measure.integrableOn_of_bounded (M := (K : ℝ) ^ 2) hfin
    (measurable_euclideanAreaDensity u).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem hs fun z hz => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (euclideanAreaDensity_nonneg u z)]
  exact fold_density_le_of_lipschitzOn (hU.mem_nhds (hsU hz)) hlip

/-- Lines are null. -/
theorem fold_ae_ne_line {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    ∀ᵐ z : ℂ ∂volume, a * z.re + b * z.im ≠ c := by
  let ℓ : ℂ →L[ℝ] ℝ := a • Complex.reCLM + b • Complex.imCLM
  have hℓ : ∀ z : ℂ, ℓ z = a * z.re + b * z.im := by
    intro z
    simp only [ℓ, _root_.add_apply, _root_.smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      smul_eq_mul]
  have hker : LinearMap.ker (ℓ : ℂ →ₗ[ℝ] ℝ) ≠ ⊤ := by
    intro htop
    have h1 : ℓ 1 = 0 := by
      have hm : (1 : ℂ) ∈ LinearMap.ker (ℓ : ℂ →ₗ[ℝ] ℝ) := by rw [htop]; exact Submodule.mem_top
      simpa using LinearMap.mem_ker.mp hm
    have hI : ℓ I = 0 := by
      have hm : I ∈ LinearMap.ker (ℓ : ℂ →ₗ[ℝ] ℝ) := by rw [htop]; exact Submodule.mem_top
      simpa using LinearMap.mem_ker.mp hm
    rw [hℓ] at h1 hI
    simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
      add_zero, zero_add] at h1 hI
    rcases hab with h | h
    · exact h h1
    · exact h hI
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℂ, ℓ z₀ = c := by
    rcases hab with h | h
    · refine ⟨((c / a : ℝ) : ℂ), ?_⟩
      rw [hℓ, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero]
      field_simp
    · refine ⟨((c / b : ℝ) : ℂ) * I, ?_⟩
      rw [hℓ, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      field_simp
      ring
  have null := Measure.addHaar_submodule volume (LinearMap.ker (ℓ : ℂ →ₗ[ℝ] ℝ)) hker
  rw [ae_iff]
  have eq : {z : ℂ | ¬(a * z.re + b * z.im ≠ c)} =
      (fun z => -z₀ + z) ⁻¹' (LinearMap.ker (ℓ : ℂ →ₗ[ℝ] ℝ) : Set ℂ) := by
    ext z
    simp only [Set.mem_ofPred_eq, not_not, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, map_add, map_neg, hz₀]
    rw [hℓ]
    constructor <;> intro h <;> linarith
  rw [eq, measure_preimage_add]
  exact null

end Density

section Model

theorem fold_orth_of_proj {T : 𝔼} (V : 𝔼) (hT : T ≠ 0) :
    ⟪T, V - (⟪V, T⟫ / ‖T‖ ^ 2) • T⟫ = 0 := by
  have hT2 : ‖T‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hT)
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hT2,
    real_inner_comm, sub_self]

theorem fold_conormal_pos {A : ℂ →L[ℝ] 𝔼} {Λ : ℝ} (hΛ : 0 < Λ)
    (imm : ∀ w : ℂ, ‖w‖ ≤ Λ * ‖A w‖) (c : ℝ) : 0 < ‖A I - c • A 1‖ := by
  have e : A I - c • A 1 = A (I - (c : ℂ)) := by
    have hc' : ((c : ℝ) : ℂ) = c • (1 : ℂ) := by rw [Complex.real_smul, mul_one]
    rw [map_sub, hc', map_smul]
  have hn : 1 ≤ ‖I - (c : ℂ)‖ := by
    have := Complex.abs_im_le_norm (I - (c : ℂ))
    simpa using this
  have h := imm (I - (c : ℂ))
  rw [e]
  by_contra hle
  have h0 : ‖A (I - (c : ℂ))‖ ≤ 0 := not_lt.mp hle
  nlinarith [norm_nonneg (A (I - (c : ℂ)))]

theorem fold_line_ne {ε a μ : ℝ} {z : ℂ} (hre : z.re ≠ 0) (h1 : a * z.re + μ * z.im ≠ ε)
    (h2 : (-a) * z.re + μ * z.im ≠ ε) : ε - a * |z.re| - μ * z.im ≠ 0 := by
  rcases lt_or_gt_of_ne hre with hneg | hpos
  · rw [abs_of_neg hneg]
    intro h
    apply h2
    linarith
  · rw [abs_of_pos hpos]
    intro h
    apply h1
    linarith

/-- The density bound on one half of the rounding pyramid: unchanged outside the pyramid, a
fixed fraction smaller inside it. -/
theorem fold_half_density_le {S : ℂ → 𝔼} {W : 𝔼} {ρ₀ Λ ε a μ t₀ q₀ B₀ m r : ℝ}
    (positive : 0 < ρ₀) (hΛ : 0 < Λ) (ha : 0 < a) (hμ : μ ≠ 0)
    (hq₀ : 0 ≤ q₀) (hq₁ : q₀ ≤ 1) (ht₀ : t₀ ≤ 1)
    (smooth : ContDiffOn ℝ 2 S (ball 0 ρ₀))
    (second : ∀ z ∈ ball (0 : ℂ) ρ₀, ‖iteratedFDeriv ℝ 2 S z‖ ≤ Λ)
    (immersion : ∀ z ∈ ball (0 : ℂ) ρ₀, ∀ w : ℂ, ‖w‖ ≤ Λ * ‖fderiv ℝ S z w‖)
    (hJ : twoJacobian (fderiv ℝ S 0 1) (fderiv ℝ S 0 I - μ • W) ≤
      q₀ * twoJacobian (fderiv ℝ S 0 1) (fderiv ℝ S 0 I))
    (hA : ‖fderiv ℝ S 0‖ ≤ B₀) (hM : ‖fderiv ℝ S 0 I - μ • W‖ ≤ m)
    (hs : a * ‖W‖ ≤ t₀)
    (small : t₀ * (3 * B₀ + 2 * m + 5) ≤ (1 - q₀) / (2 * Λ ^ 2))
    (support : Λ * (ε / a + ε / |μ|) ≤ t₀)
    (saving : r * (a + |μ|) ≤ ε)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) ρ₀) (side : 0 ≤ μ * z.im) (hre : z.re ≠ 0)
    (hline : ε - a * |z.re| - μ * z.im ≠ 0) :
    euclideanAreaDensity (fun w => S w + foldPyramid ε a μ w • W) z ≤
      euclideanAreaDensity S z - (1 - (1 + q₀) / 2) / Λ ^ 2 * (ball (0 : ℂ) r).indicator 1 z := by
  have diffS : DifferentiableAt ℝ S z :=
    (smooth.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
  have JF : 1 / Λ ^ 2 ≤ euclideanAreaDensity S z := fold_twoJacobian_lower hΛ (immersion z hz)
  have knn : 0 ≤ 1 - (1 + q₀) / 2 := by linarith
  have kpos : 0 ≤ (1 - (1 + q₀) / 2) / Λ ^ 2 := div_nonneg knn (sq_nonneg Λ)
  rcases lt_or_gt_of_ne hline with hneg | hpos
  · have ev := foldPyramid_eventually_zero hneg
    have evS : (fun w => S w + foldPyramid ε a μ w • W) =ᶠ[𝓝 z] S := by
      filter_upwards [ev] with w hw
      rw [hw, zero_smul, add_zero]
    rw [fold_density_congr evS]
    have notin : z ∉ ball (0 : ℂ) r := by
      intro hzr
      have hzr' : ‖z‖ < r := mem_ball_zero_iff.mp hzr
      have h1 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
      have h2 : μ * z.im ≤ |μ| * ‖z‖ := by
        calc μ * z.im ≤ |μ * z.im| := le_abs_self _
          _ = |μ| * |z.im| := abs_mul _ _
          _ ≤ |μ| * ‖z‖ := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) (abs_nonneg μ)
      have h3 : a * |z.re| ≤ a * ‖z‖ := mul_le_mul_of_nonneg_left h1 ha.le
      have h4 : (a + |μ|) * ‖z‖ < (a + |μ|) * r :=
        mul_lt_mul_of_pos_left hzr' (add_pos_of_pos_of_nonneg ha (abs_nonneg μ))
      linarith
    rw [Set.indicator_of_notMem notin]
    simp
  · obtain ⟨σ, hσ, ev⟩ := foldPyramid_eventually_affine hpos hre
    rw [fold_sheet_density diffS ev]
    have posPyr : 0 < foldPyramid ε a μ z := lt_max_of_lt_left hpos
    have hsupp := foldPyramid_support ha hμ side posPyr
    have hTaylor : ‖fderiv ℝ S z - fderiv ℝ S 0‖ ≤ t₀ := by
      have h1 := fold_fderiv_sub_le positive smooth second hz
      have h2 : Λ * ‖z‖ ≤ Λ * (ε / a + ε / |μ|) := mul_le_mul_of_nonneg_left hsupp.le hΛ.le
      linarith
    have hs' : |(-(a * σ))| * ‖W‖ ≤ t₀ := by
      rw [abs_neg, abs_mul, hσ, abs_of_pos ha, mul_one]
      exact hs
    have face := fold_face_bound (A := fderiv ℝ S 0) (D := fderiv ℝ S z) (W := W)
      (M := fderiv ℝ S 0 I - μ • W) (s := -(a * σ)) hq₀ hq₁ hΛ ht₀ hJ hA hM hTaylor hs'
      (immersion z hz) small
    have e1 : ((-(a * σ)) • reCLM + (-μ) • imCLM : ℂ →L[ℝ] ℝ) 1 = -(a * σ) := by
      simp only [_root_.add_apply, _root_.smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
        Complex.one_re, Complex.one_im, smul_eq_mul, mul_one, mul_zero, add_zero]
    have eI : ((-(a * σ)) • reCLM + (-μ) • imCLM : ℂ →L[ℝ] ℝ) I = -μ := by
      simp only [_root_.add_apply, _root_.smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
        Complex.I_re, Complex.I_im, smul_eq_mul, mul_one, mul_zero, zero_add]
    rw [e1, eI]
    have eM : fderiv ℝ S z I + (fderiv ℝ S 0 I - μ • W - fderiv ℝ S 0 I) =
        fderiv ℝ S z I + (-μ) • W := by
      rw [neg_smul]
      abel
    rw [eM] at face
    have JFz : 1 / Λ ^ 2 ≤ twoJacobian (fderiv ℝ S z 1) (fderiv ℝ S z I) := JF
    have hind : (ball (0 : ℂ) r).indicator (1 : ℂ → ℝ) z ≤ 1 := by
      by_cases hzr : z ∈ ball (0 : ℂ) r
      · rw [Set.indicator_of_mem hzr]
        simp
      · rw [Set.indicator_of_notMem hzr]
        norm_num
    have k1 : (1 - (1 + q₀) / 2) / Λ ^ 2 * (ball (0 : ℂ) r).indicator 1 z ≤
        (1 - (1 + q₀) / 2) / Λ ^ 2 := mul_le_of_le_one_right kpos hind
    have k2 : (1 - (1 + q₀) / 2) / Λ ^ 2 ≤
        (1 - (1 + q₀) / 2) * twoJacobian (fderiv ℝ S z 1) (fderiv ℝ S z I) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left JFz knn
    have unfoldS : euclideanAreaDensity S z =
        twoJacobian (fderiv ℝ S z 1) (fderiv ℝ S z I) := rfl
    rw [unfoldS]
    linarith

theorem fold_crease_of_im {Spos Sneg : ℂ → 𝔼} {ρ₀ : ℝ} (crease : ∀ x : ℝ, |x| < ρ₀ → Spos x = Sneg x)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) ρ₀) (him : z.im = 0) : Spos z = Sneg z := by
  have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
  have hre : |z.re| < ρ₀ :=
    lt_of_le_of_lt (Complex.abs_re_le_norm z) (mem_ball_zero_iff.mp hz)
  rw [hz']
  exact crease z.re hre

/-- The rounded fold and the fold are Lipschitz on the parameter ball. -/
theorem fold_scale_lipschitz {Spos Sneg : ℂ → 𝔼} {ρ₀ Λ ε a μp μm : ℝ} {W : 𝔼}
    (positiveρ₀ : 0 < ρ₀) (ha : 0 ≤ a)
    (smoothpos : ContDiffOn ℝ 2 Spos (ball 0 ρ₀)) (smoothneg : ContDiffOn ℝ 2 Sneg (ball 0 ρ₀))
    (secondpos : ∀ z ∈ ball (0 : ℂ) ρ₀, ‖iteratedFDeriv ℝ 2 Spos z‖ ≤ Λ)
    (secondneg : ∀ z ∈ ball (0 : ℂ) ρ₀, ‖iteratedFDeriv ℝ 2 Sneg z‖ ≤ Λ)
    (crease : ∀ x : ℝ, |x| < ρ₀ → Spos x = Sneg x) :
    ∃ L : ℝ≥0, LipschitzOnWith L (foldMap (fun z => Spos z + foldPyramid ε a μp z • W)
      (fun z => Sneg z + foldPyramid ε a μm z • W)) (ball 0 ρ₀) ∧
      LipschitzOnWith L (foldMap Spos Sneg) (ball 0 ρ₀) := by
  have lp := fold_lipschitzOn_ball positiveρ₀ smoothpos secondpos
  have lm := fold_lipschitzOn_ball positiveρ₀ smoothneg secondneg
  have lp' := lp.add (foldPyramid_smul_lipschitzOn (ε := ε) (μ := μp) ha W (ball 0 ρ₀))
  have lm' := lm.add (foldPyramid_smul_lipschitzOn (ε := ε) (μ := μm) ha W (ball 0 ρ₀))
  refine ⟨Real.toNNReal (‖fderiv ℝ Spos 0‖ + Λ * ρ₀) + Real.toNNReal ((a + |μp|) * ‖W‖) +
    (Real.toNNReal (‖fderiv ℝ Sneg 0‖ + Λ * ρ₀) + Real.toNNReal ((a + |μm|) * ‖W‖)), ?_, ?_⟩
  · refine fold_foldMap_lipschitzOn (convex_ball 0 ρ₀) (lp'.weaken le_self_add)
      (lm'.weaken le_add_self) ?_
    intro z hz him
    have hpyr : foldPyramid ε a μp z = foldPyramid ε a μm z := by
      simp only [foldPyramid, him, mul_zero]
    rw [fold_crease_of_im crease hz him, hpyr]
  · refine fold_foldMap_lipschitzOn (convex_ball 0 ρ₀) (lp.weaken (le_self_add.trans le_self_add))
      (lm.weaken (le_self_add.trans le_add_self)) ?_
    intro z hz him
    exact fold_crease_of_im crease hz him

/-- Outside the support of the pyramid the rounding changes nothing. -/
theorem fold_scale_outside {Spos Sneg : ℂ → 𝔼} {ε a μp μm : ℝ} {W : 𝔼}
    (ha : 0 < a) (hμp : 0 < μp) (hμm : 0 < μm) (hε : 0 ≤ ε) {z : ℂ}
    (far : ε / a + ε / μp + ε / μm ≤ ‖z‖) :
    foldMap (fun z => Spos z + foldPyramid ε a μp z • W)
      (fun z => Sneg z + foldPyramid ε a (-μm) z • W) z = foldMap Spos Sneg z := by
  have hpm : 0 ≤ ε / μm := div_nonneg hε hμm.le
  have hpp : 0 ≤ ε / μp := div_nonneg hε hμp.le
  by_cases him : 0 ≤ z.im
  · have side : 0 ≤ μp * z.im := mul_nonneg hμp.le him
    have zero : foldPyramid ε a μp z = 0 := by
      rcases (foldPyramid_nonneg ε a μp z).lt_or_eq with hpos | heq
      · have h := foldPyramid_support ha hμp.ne' side hpos
        rw [abs_of_pos hμp] at h
        linarith
      · exact heq.symm
    have e1 : foldMap (fun z => Spos z + foldPyramid ε a μp z • W)
        (fun z => Sneg z + foldPyramid ε a (-μm) z • W) z = Spos z + foldPyramid ε a μp z • W :=
      ite_eq_left him
    have e2 : foldMap Spos Sneg z = Spos z := ite_eq_left him
    rw [e1, e2, zero, zero_smul, add_zero]
  · have hneg : z.im < 0 := not_le.mp him
    have side : 0 ≤ (-μm) * z.im := mul_nonneg_of_nonpos_of_nonpos (by linarith) hneg.le
    have zero : foldPyramid ε a (-μm) z = 0 := by
      rcases (foldPyramid_nonneg ε a (-μm) z).lt_or_eq with hpos | heq
      · have h := foldPyramid_support ha (neg_ne_zero.mpr hμm.ne') side hpos
        rw [abs_neg, abs_of_pos hμm] at h
        linarith
      · exact heq.symm
    have e1 : foldMap (fun z => Spos z + foldPyramid ε a μp z • W)
        (fun z => Sneg z + foldPyramid ε a (-μm) z • W) z = Sneg z + foldPyramid ε a (-μm) z • W :=
      ite_eq_right him
    have e2 : foldMap Spos Sneg z = Sneg z := ite_eq_right him
    rw [e1, e2, zero, zero_smul, add_zero]

/-- The rounding moves points by at most `ε ‖W‖`. -/
theorem fold_scale_near {Spos Sneg : ℂ → 𝔼} {ε a μp μm : ℝ} {W : 𝔼}
    (hε : 0 ≤ ε) (ha : 0 ≤ a) (hμp : 0 ≤ μp) (hμm : 0 ≤ μm) (z : ℂ) :
    ‖foldMap (fun z => Spos z + foldPyramid ε a μp z • W)
      (fun z => Sneg z + foldPyramid ε a (-μm) z • W) z - foldMap Spos Sneg z‖ ≤ ε * ‖W‖ := by
  by_cases him : 0 ≤ z.im
  · have e1 : foldMap (fun z => Spos z + foldPyramid ε a μp z • W)
        (fun z => Sneg z + foldPyramid ε a (-μm) z • W) z = Spos z + foldPyramid ε a μp z • W :=
      ite_eq_left him
    have e2 : foldMap Spos Sneg z = Spos z := ite_eq_left him
    rw [e1, e2, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (foldPyramid_nonneg _ _ _ _)]
    exact mul_le_mul_of_nonneg_right (foldPyramid_le hε ha (mul_nonneg hμp him)) (norm_nonneg W)
  · have hneg : z.im < 0 := not_le.mp him
    have e1 : foldMap (fun z => Spos z + foldPyramid ε a μp z • W)
        (fun z => Sneg z + foldPyramid ε a (-μm) z • W) z = Sneg z + foldPyramid ε a (-μm) z • W :=
      ite_eq_right him
    have e2 : foldMap Spos Sneg z = Sneg z := ite_eq_right him
    rw [e1, e2, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (foldPyramid_nonneg _ _ _ _)]
    exact mul_le_mul_of_nonneg_right
      (foldPyramid_le hε ha (mul_nonneg_of_nonpos_of_nonpos (by linarith) hneg.le)) (norm_nonneg W)

end Model

section ModelArea

/-- **The area saving at one scale**: the rounded fold has at most the area of the fold minus
the fixed fraction `1 - (1 + q₀)/2` of `π r² / Λ²`. -/
theorem fold_scale_area {Spos Sneg : ℂ → 𝔼} {ρ₀ Λ ε a μp μm t₀ q₀ B₀ m r : ℝ} {W : 𝔼} {L : ℝ≥0}
    (positiveρ₀ : 0 < ρ₀) (positiveΛ : 0 < Λ)
    (smoothpos : ContDiffOn ℝ 2 Spos (ball 0 ρ₀)) (smoothneg : ContDiffOn ℝ 2 Sneg (ball 0 ρ₀))
    (secondpos : ∀ z ∈ ball (0 : ℂ) ρ₀, ‖iteratedFDeriv ℝ 2 Spos z‖ ≤ Λ)
    (secondneg : ∀ z ∈ ball (0 : ℂ) ρ₀, ‖iteratedFDeriv ℝ 2 Sneg z‖ ≤ Λ)
    (immersionpos : ∀ z ∈ ball (0 : ℂ) ρ₀, ∀ w : ℂ, ‖w‖ ≤ Λ * ‖fderiv ℝ Spos z w‖)
    (immersionneg : ∀ z ∈ ball (0 : ℂ) ρ₀, ∀ w : ℂ, ‖w‖ ≤ Λ * ‖fderiv ℝ Sneg z w‖)
    (ha : 0 < a) (hμp : 0 < μp) (hμm : 0 < μm) (hr : 0 < r)
    (hq₀ : 0 ≤ q₀) (hq₁ : q₀ ≤ 1) (ht₀ : t₀ ≤ 1)
    (hJp : twoJacobian (fderiv ℝ Spos 0 1) (fderiv ℝ Spos 0 I - μp • W) ≤
      q₀ * twoJacobian (fderiv ℝ Spos 0 1) (fderiv ℝ Spos 0 I))
    (hJm : twoJacobian (fderiv ℝ Sneg 0 1) (fderiv ℝ Sneg 0 I - (-μm) • W) ≤
      q₀ * twoJacobian (fderiv ℝ Sneg 0 1) (fderiv ℝ Sneg 0 I))
    (hAp : ‖fderiv ℝ Spos 0‖ ≤ B₀) (hAm : ‖fderiv ℝ Sneg 0‖ ≤ B₀)
    (hMp : ‖fderiv ℝ Spos 0 I - μp • W‖ ≤ m) (hMm : ‖fderiv ℝ Sneg 0 I - (-μm) • W‖ ≤ m)
    (hs : a * ‖W‖ ≤ t₀)
    (small : t₀ * (3 * B₀ + 2 * m + 5) ≤ (1 - q₀) / (2 * Λ ^ 2))
    (supportT : Λ * (ε / a + ε / μp + ε / μm) ≤ t₀) (hε : 0 ≤ ε)
    (savingR : r * (a + μp + μm) ≤ ε) (inside : r ≤ ρ₀ / 2)
    (lipG : LipschitzOnWith L (foldMap (fun z => Spos z + foldPyramid ε a μp z • W)
      (fun z => Sneg z + foldPyramid ε a (-μm) z • W)) (ball 0 ρ₀))
    (lipF : LipschitzOnWith L (foldMap Spos Sneg) (ball 0 ρ₀)) :
    riemannianArea (euclideanMetric (E := 𝔼)) (foldMap (fun z => Spos z + foldPyramid ε a μp z • W)
      (fun z => Sneg z + foldPyramid ε a (-μm) z • W)) (closedBall 0 (ρ₀ / 2)) ≤
      riemannianArea (euclideanMetric (E := 𝔼)) (foldMap Spos Sneg) (closedBall 0 (ρ₀ / 2)) -
        (1 - (1 + q₀) / 2) / Λ ^ 2 * (π * r ^ 2) := by
  have hBsub : closedBall (0 : ℂ) (ρ₀ / 2) ⊆ ball (0 : ℂ) ρ₀ :=
    closedBall_subset_ball (half_lt_self positiveρ₀)
  have hfin : volume (closedBall (0 : ℂ) (ρ₀ / 2)) ≠ ⊤ := measure_closedBall_lt_top.ne
  have intG := fold_integrableOn_of_lipschitzOn isOpen_ball hBsub measurableSet_closedBall hfin lipG
  have intF := fold_integrableOn_of_lipschitzOn isOpen_ball hBsub measurableSet_closedBall hfin lipF
  have intInd : IntegrableOn ((ball (0 : ℂ) r).indicator (1 : ℂ → ℝ))
      (closedBall (0 : ℂ) (ρ₀ / 2)) := by
    refine Measure.integrableOn_of_bounded (M := 1) hfin
      ((measurable_const.indicator measurableSet_ball).aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ ball (0 : ℂ) r
    · rw [Set.indicator_of_mem hz]
      simp
    · rw [Set.indicator_of_notMem hz]
      simp
  have abs_p : |μp| = μp := abs_of_pos hμp
  have abs_m : |(-μm)| = μm := by rw [abs_neg, abs_of_pos hμm]
  have hεm : 0 ≤ ε / μm := div_nonneg hε hμm.le
  have hεp : 0 ≤ ε / μp := div_nonneg hε hμp.le
  have supportP : Λ * (ε / a + ε / |μp|) ≤ t₀ := by
    rw [abs_p]
    have : Λ * (ε / a + ε / μp) ≤ Λ * (ε / a + ε / μp + ε / μm) :=
      mul_le_mul_of_nonneg_left (by linarith) positiveΛ.le
    linarith
  have supportM : Λ * (ε / a + ε / |(-μm)|) ≤ t₀ := by
    rw [abs_m]
    have : Λ * (ε / a + ε / μm) ≤ Λ * (ε / a + ε / μp + ε / μm) :=
      mul_le_mul_of_nonneg_left (by linarith) positiveΛ.le
    linarith
  have savingP : r * (a + |μp|) ≤ ε := by
    rw [abs_p]
    nlinarith [mul_nonneg hr.le hμm.le]
  have savingM : r * (a + |(-μm)|) ≤ ε := by
    rw [abs_m]
    nlinarith [mul_nonneg hr.le hμp.le]
  have pointwise : ∀ᵐ z ∂(volume.restrict (closedBall (0 : ℂ) (ρ₀ / 2))),
      euclideanAreaDensity (foldMap (fun z => Spos z + foldPyramid ε a μp z • W)
        (fun z => Sneg z + foldPyramid ε a (-μm) z • W)) z ≤
      euclideanAreaDensity (foldMap Spos Sneg) z -
        (1 - (1 + q₀) / 2) / Λ ^ 2 * (ball (0 : ℂ) r).indicator 1 z := by
    rw [ae_restrict_iff' measurableSet_closedBall]
    filter_upwards [fold_ae_ne_line (a := 0) (b := 1) (c := 0) (Or.inr one_ne_zero),
      fold_ae_ne_line (a := 1) (b := 0) (c := 0) (Or.inl one_ne_zero),
      fold_ae_ne_line (a := a) (b := μp) (c := ε) (Or.inl ha.ne'),
      fold_ae_ne_line (a := -a) (b := μp) (c := ε) (Or.inl (neg_ne_zero.mpr ha.ne')),
      fold_ae_ne_line (a := a) (b := -μm) (c := ε) (Or.inl ha.ne'),
      fold_ae_ne_line (a := -a) (b := -μm) (c := ε) (Or.inl (neg_ne_zero.mpr ha.ne'))]
      with z l1 l2 l3 l4 l5 l6 hzB
    have him : z.im ≠ 0 := by simpa using l1
    have hre : z.re ≠ 0 := by simpa using l2
    have hz : z ∈ ball (0 : ℂ) ρ₀ := hBsub hzB
    rcases lt_or_gt_of_ne him with hneg | hpos
    · rw [fold_density_congr (foldMap_eventuallyEq_lower _ _ hneg),
        fold_density_congr (foldMap_eventuallyEq_lower _ _ hneg)]
      have side : 0 ≤ (-μm) * z.im := mul_nonneg_of_nonpos_of_nonpos (by linarith) hneg.le
      exact fold_half_density_le positiveρ₀ positiveΛ ha (neg_ne_zero.mpr hμm.ne') hq₀ hq₁ ht₀
        smoothneg secondneg immersionneg hJm hAm hMm hs small supportM savingM hz side hre
        (fold_line_ne hre l5 l6)
    · rw [fold_density_congr (foldMap_eventuallyEq_upper _ _ hpos),
        fold_density_congr (foldMap_eventuallyEq_upper _ _ hpos)]
      have side : 0 ≤ μp * z.im := mul_nonneg hμp.le hpos.le
      exact fold_half_density_le positiveρ₀ positiveΛ ha hμp.ne' hq₀ hq₁ ht₀
        smoothpos secondpos immersionpos hJp hAp hMp hs small supportP savingP hz side hre
        (fold_line_ne hre l3 l4)
  have intH : IntegrableOn (fun z => euclideanAreaDensity (foldMap Spos Sneg) z -
      (1 - (1 + q₀) / 2) / Λ ^ 2 * (ball (0 : ℂ) r).indicator 1 z)
      (closedBall (0 : ℂ) (ρ₀ / 2)) := intF.sub (intInd.const_mul _)
  rw [fold_riemannianArea_euclidean, fold_riemannianArea_euclidean]
  have mono := integral_mono_ae intG intH pointwise
  rw [integral_sub intF (intInd.const_mul _), integral_const_mul,
    integral_indicator_one measurableSet_ball] at mono
  have hsub : ball (0 : ℂ) r ⊆ closedBall (0 : ℂ) (ρ₀ / 2) :=
    (ball_subset_ball inside).trans ball_subset_closedBall
  have hvol : (volume.restrict (closedBall (0 : ℂ) (ρ₀ / 2))).real (ball (0 : ℂ) r) =
      π * r ^ 2 := by
    rw [measureReal_def, Measure.restrict_apply measurableSet_ball, Set.inter_eq_left.mpr hsub,
      Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
      ENNReal.coe_toReal, NNReal.coe_real_pi]
    ring
  rw [hvol] at mono
  exact mono

/-- The first-order data of the fold at the origin: the chord vector `W` and the two conormal
lengths, with the fixed-fraction saving on each side. -/
theorem fold_crease_data {Spos Sneg : ℂ → 𝔼} {ρ₀ θ₀ Λ : ℝ}
    (positiveρ₀ : 0 < ρ₀) (positiveΛ : 0 < Λ)
    (dp : DifferentiableAt ℝ Spos 0) (dm : DifferentiableAt ℝ Sneg 0)
    (immersionpos : ∀ z ∈ ball (0 : ℂ) ρ₀, ∀ w : ℂ, ‖w‖ ≤ Λ * ‖fderiv ℝ Spos z w‖)
    (immersionneg : ∀ z ∈ ball (0 : ℂ) ρ₀, ∀ w : ℂ, ‖w‖ ≤ Λ * ‖fderiv ℝ Sneg z w‖)
    (crease : ∀ x : ℝ, |x| < ρ₀ → Spos x = Sneg x)
    (folded : ∀ x : ℝ, |x| < ρ₀ →
      ⟪creaseConormal Spos x, creaseConormal Sneg x⟫ ≤
        Real.cos θ₀ * (‖creaseConormal Spos x‖ * ‖creaseConormal Sneg x‖)) :
    ∃ (W : 𝔼) (μp μm : ℝ), 0 < μp ∧ 0 < μm ∧
      twoJacobian (fderiv ℝ Spos 0 1) (fderiv ℝ Spos 0 I - μp • W) ≤
        (3 + Real.cos θ₀) / 4 * twoJacobian (fderiv ℝ Spos 0 1) (fderiv ℝ Spos 0 I) ∧
      twoJacobian (fderiv ℝ Sneg 0 1) (fderiv ℝ Sneg 0 I - (-μm) • W) ≤
        (3 + Real.cos θ₀) / 4 * twoJacobian (fderiv ℝ Sneg 0 1) (fderiv ℝ Sneg 0 I) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ₀ := mem_ball_self positiveρ₀
  have tangent := fold_crease_fderiv positiveρ₀ dp dm crease
  obtain ⟨T, hT⟩ : ∃ T : 𝔼, T = fderiv ℝ Spos 0 1 := ⟨_, rfl⟩
  have hTm : fderiv ℝ Sneg 0 1 = T := by rw [hT, tangent]
  have Tne : T ≠ 0 := by
    intro hT0
    have h := immersionpos 0 h0 1
    rw [← hT, hT0, norm_zero, mul_zero, norm_one] at h
    linarith
  obtain ⟨cp, hcp⟩ : ∃ c : ℝ, c = ⟪fderiv ℝ Spos 0 I, T⟫ / ‖T‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨cm, hcm⟩ : ∃ c : ℝ, c = ⟪fderiv ℝ Sneg 0 I, T⟫ / ‖T‖ ^ 2 := ⟨_, rfl⟩
  have np : creaseConormal Spos 0 = fderiv ℝ Spos 0 I - cp • T := by
    rw [creaseConormal, Complex.ofReal_zero, ← hT, hcp]
  have nm : creaseConormal Sneg 0 = fderiv ℝ Sneg 0 I - cm • T := by
    rw [creaseConormal, Complex.ofReal_zero, hTm, hcm]
  have orthp : ⟪T, fderiv ℝ Spos 0 I - cp • T⟫ = 0 := by
    rw [hcp]
    exact fold_orth_of_proj _ Tne
  have orthm : ⟪T, fderiv ℝ Sneg 0 I - cm • T⟫ = 0 := by
    rw [hcm]
    exact fold_orth_of_proj _ Tne
  obtain ⟨μp, hμp⟩ : ∃ μ : ℝ, μ = ‖fderiv ℝ Spos 0 I - cp • T‖ := ⟨_, rfl⟩
  obtain ⟨μm, hμm⟩ : ∃ μ : ℝ, μ = ‖fderiv ℝ Sneg 0 I - cm • T‖ := ⟨_, rfl⟩
  have μp_pos : 0 < μp := by
    rw [hμp, hT]
    exact fold_conormal_pos positiveΛ (immersionpos 0 h0) cp
  have μm_pos : 0 < μm := by
    rw [hμm, ← hTm]
    exact fold_conormal_pos positiveΛ (immersionneg 0 h0) cm
  have fold0 := folded 0 (by simpa using positiveρ₀)
  rw [np, nm, ← hμp, ← hμm] at fold0
  have sideP := fold_side_bound orthp orthm hμp.symm hμm.symm μp_pos μm_pos fold0
  have fold0' : ⟪fderiv ℝ Sneg 0 I - cm • T, fderiv ℝ Spos 0 I - cp • T⟫ ≤
      Real.cos θ₀ * (μm * μp) := by
    rw [real_inner_comm, mul_comm μm μp]
    exact fold0
  have sideM := fold_side_bound orthm orthp hμm.symm hμp.symm μm_pos μp_pos fold0'
  refine ⟨(1 / 2 : ℝ) • (μp⁻¹ • fderiv ℝ Spos 0 I - μm⁻¹ • fderiv ℝ Sneg 0 I), μp, μm, μp_pos,
    μm_pos, ?_, ?_⟩
  · rw [← hT]
    exact sideP
  · rw [hTm]
    have hW' : (-μm) • ((1 / 2 : ℝ) • (μp⁻¹ • fderiv ℝ Spos 0 I - μm⁻¹ • fderiv ℝ Sneg 0 I)) =
        μm • ((1 / 2 : ℝ) • (μm⁻¹ • fderiv ℝ Sneg 0 I - μp⁻¹ • fderiv ℝ Spos 0 I)) := by
      rw [neg_smul, ← smul_neg, ← smul_neg, neg_sub]
    rw [hW']
    exact sideM

end ModelArea

section ModelTheorem

/-- The rounding at one scale `ρ`, with all constants fixed in advance. -/
theorem fold_rounding_at_scale {Spos Sneg : ℂ → 𝔼} {ρ₀ Λ : ℝ} {W : 𝔼}
    {μp μm q₀ B₀ m t₀ a κ R k ρ : ℝ}
    (positiveρ₀ : 0 < ρ₀) (positiveΛ : 0 < Λ)
    (smoothpos : ContDiffOn ℝ 2 Spos (ball 0 ρ₀)) (smoothneg : ContDiffOn ℝ 2 Sneg (ball 0 ρ₀))
    (secondpos : ∀ z ∈ ball (0 : ℂ) ρ₀, ‖iteratedFDeriv ℝ 2 Spos z‖ ≤ Λ)
    (secondneg : ∀ z ∈ ball (0 : ℂ) ρ₀, ‖iteratedFDeriv ℝ 2 Sneg z‖ ≤ Λ)
    (immersionpos : ∀ z ∈ ball (0 : ℂ) ρ₀, ∀ w : ℂ, ‖w‖ ≤ Λ * ‖fderiv ℝ Spos z w‖)
    (immersionneg : ∀ z ∈ ball (0 : ℂ) ρ₀, ∀ w : ℂ, ‖w‖ ≤ Λ * ‖fderiv ℝ Sneg z w‖)
    (crease : ∀ x : ℝ, |x| < ρ₀ → Spos x = Sneg x)
    (μp_pos : 0 < μp) (μm_pos : 0 < μm) (apos : 0 < a)
    (q0nn : 0 ≤ q₀) (q0le : q₀ ≤ 1) (t0le : t₀ ≤ 1)
    (hJp : twoJacobian (fderiv ℝ Spos 0 1) (fderiv ℝ Spos 0 I - μp • W) ≤
      q₀ * twoJacobian (fderiv ℝ Spos 0 1) (fderiv ℝ Spos 0 I))
    (hJm : twoJacobian (fderiv ℝ Sneg 0 1) (fderiv ℝ Sneg 0 I - (-μm) • W) ≤
      q₀ * twoJacobian (fderiv ℝ Sneg 0 1) (fderiv ℝ Sneg 0 I))
    (hAp : ‖fderiv ℝ Spos 0‖ ≤ B₀) (hAm : ‖fderiv ℝ Sneg 0‖ ≤ B₀)
    (hMp : ‖fderiv ℝ Spos 0 I - μp • W‖ ≤ m) (hMm : ‖fderiv ℝ Sneg 0 I - (-μm) • W‖ ≤ m)
    (hs : a * ‖W‖ ≤ t₀)
    (small : t₀ * (3 * B₀ + 2 * m + 5) ≤ (1 - q₀) / (2 * Λ ^ 2))
    (hκ : κ = 1 / a + 1 / μp + 1 / μm) (κpos : 0 < κ)
    (hRT : R ≤ t₀ / Λ) (hRB : R ≤ ρ₀ / 2) (hk : k = (1 - (1 + q₀) / 2) / Λ ^ 2)
    (ρpos : 0 < ρ) (ρle : ρ ≤ R * (‖W‖ + 1) / κ) :
    ∃ (G : ℂ → 𝔼) (L : ℝ≥0),
      LipschitzOnWith L G (closedBall 0 (ρ₀ / 2)) ∧
      (∀ z ∈ closedBall (0 : ℂ) (ρ₀ / 2), κ / (‖W‖ + 1) * ρ ≤ ‖z‖ → G z = foldMap Spos Sneg z) ∧
      (∀ z ∈ closedBall (0 : ℂ) (ρ₀ / 2), ‖G z - foldMap Spos Sneg z‖ ≤ ρ) ∧
      riemannianArea (euclideanMetric (E := 𝔼)) G (closedBall 0 (ρ₀ / 2)) ≤
        riemannianArea (euclideanMetric (E := 𝔼)) (foldMap Spos Sneg) (closedBall 0 (ρ₀ / 2)) -
          k * π / ((‖W‖ + 1) * (a + μp + μm)) ^ 2 * ρ ^ 2 := by
  have Wpos : 0 < ‖W‖ + 1 := by linarith [norm_nonneg W]
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = ρ / (‖W‖ + 1) := ⟨_, rfl⟩
  have sumpos : 0 < a + μp + μm := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ε / (a + μp + μm) := ⟨_, rfl⟩
  have εpos : 0 < ε := by rw [hε]; exact div_pos ρpos Wpos
  have rpos : 0 < r := by rw [hr]; exact div_pos εpos sumpos
  have εW : ε * (‖W‖ + 1) = ρ := by rw [hε]; field_simp
  have εκ : ε / a + ε / μp + ε / μm = ε * κ := by rw [hκ]; ring
  have εκR : ε * κ ≤ R := by
    rw [le_div_iff₀ κpos] at ρle
    have h1 : ε * κ * (‖W‖ + 1) = ρ * κ := by rw [← εW]; ring
    have h2 : ε * κ * (‖W‖ + 1) ≤ R * (‖W‖ + 1) := by linarith
    exact le_of_mul_le_mul_right h2 Wpos
  have εκT : Λ * (ε / a + ε / μp + ε / μm) ≤ t₀ := by
    rw [εκ]
    have h2 : ε * κ ≤ t₀ / Λ := εκR.trans hRT
    rw [le_div_iff₀ positiveΛ] at h2
    linarith
  have savingR : r * (a + μp + μm) ≤ ε := by
    rw [hr, div_mul_cancel₀ ε sumpos.ne']
  have inside : r ≤ ρ₀ / 2 := by
    have h1 : r * a ≤ ε := by
      have : r * a ≤ r * (a + μp + μm) := mul_le_mul_of_nonneg_left (by linarith) rpos.le
      linarith
    have h2 : r ≤ ε / a := by rw [le_div_iff₀ apos]; exact h1
    have h3 : 0 ≤ ε / μp := div_nonneg εpos.le μp_pos.le
    have h4 : 0 ≤ ε / μm := div_nonneg εpos.le μm_pos.le
    have h5 : ε / a + ε / μp + ε / μm ≤ ρ₀ / 2 := by rw [εκ]; exact εκR.trans hRB
    linarith
  obtain ⟨L, lipG, lipF⟩ := fold_scale_lipschitz (ε := ε) (a := a) (μp := μp) (μm := -μm)
    (W := W) positiveρ₀ apos.le smoothpos smoothneg secondpos secondneg crease
  have hBsub : closedBall (0 : ℂ) (ρ₀ / 2) ⊆ ball (0 : ℂ) ρ₀ :=
    closedBall_subset_ball (half_lt_self positiveρ₀)
  refine ⟨_, L, lipG.mono hBsub, ?_, ?_, ?_⟩
  · intro z _ hz
    apply fold_scale_outside apos μp_pos μm_pos εpos.le
    have e : ε / a + ε / μp + ε / μm = κ / (‖W‖ + 1) * ρ := by
      rw [εκ, ← εW]
      field_simp
    rw [e]
    exact hz
  · intro z _
    have h := fold_scale_near (Spos := Spos) (Sneg := Sneg) (W := W) εpos.le apos.le μp_pos.le
      μm_pos.le z
    have h2 : ε * ‖W‖ ≤ ρ := by
      rw [← εW]
      exact mul_le_mul_of_nonneg_left (by linarith) εpos.le
    linarith
  · have area := fold_scale_area positiveρ₀ positiveΛ smoothpos smoothneg secondpos secondneg immersionpos
      immersionneg apos μp_pos μm_pos rpos q0nn q0le t0le hJp hJm hAp hAm hMp hMm hs small εκT
      εpos.le savingR inside lipG lipF
    rw [← hk] at area
    have e : k * (π * r ^ 2) = k * π / ((‖W‖ + 1) * (a + μp + μm)) ^ 2 * ρ ^ 2 := by
      rw [hr, ← εW]
      field_simp
    rw [e] at area
    exact area

/-- **Fold rounding, Euclidean model** (study §4.16 (b)). Two C² immersed half-sheets meeting
along the real axis with conormal angle at least `θ₀` can be rounded at every small scale `ρ`:
the competitor agrees with the fold outside the ball of radius `C ρ`, moves points by at most
`ρ`, and saves Euclidean area at least `c₀ ρ²`. -/
theorem fold_rounding_area_decrease {Spos Sneg : ℂ → 𝔼} {ρ₀ θ₀ Λ : ℝ}
    (positiveρ₀ : 0 < ρ₀) (positiveθ₀ : 0 < θ₀) (rightAngle : θ₀ ≤ π / 2) (positiveΛ : 0 < Λ)
    (smoothpos : ContDiffOn ℝ 2 Spos (ball 0 ρ₀)) (smoothneg : ContDiffOn ℝ 2 Sneg (ball 0 ρ₀))
    (secondpos : ∀ z ∈ ball (0 : ℂ) ρ₀, ‖iteratedFDeriv ℝ 2 Spos z‖ ≤ Λ)
    (secondneg : ∀ z ∈ ball (0 : ℂ) ρ₀, ‖iteratedFDeriv ℝ 2 Sneg z‖ ≤ Λ)
    (immersionpos : ∀ z ∈ ball (0 : ℂ) ρ₀, ∀ w : ℂ, ‖w‖ ≤ Λ * ‖fderiv ℝ Spos z w‖)
    (immersionneg : ∀ z ∈ ball (0 : ℂ) ρ₀, ∀ w : ℂ, ‖w‖ ≤ Λ * ‖fderiv ℝ Sneg z w‖)
    (crease : ∀ x : ℝ, |x| < ρ₀ → Spos x = Sneg x)
    (folded : ∀ x : ℝ, |x| < ρ₀ →
      ⟪creaseConormal Spos x, creaseConormal Sneg x⟫ ≤
        Real.cos θ₀ * (‖creaseConormal Spos x‖ * ‖creaseConormal Sneg x‖)) :
    ∃ c₀ > 0, ∃ C ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ ρ ∈ Ioc (0 : ℝ) ρ₁, ∃ (G : ℂ → 𝔼) (L : ℝ≥0),
      LipschitzOnWith L G (closedBall 0 (ρ₀ / 2)) ∧
      (∀ z ∈ closedBall (0 : ℂ) (ρ₀ / 2), C * ρ ≤ ‖z‖ → G z = foldMap Spos Sneg z) ∧
      (∀ z ∈ closedBall (0 : ℂ) (ρ₀ / 2), ‖G z - foldMap Spos Sneg z‖ ≤ ρ) ∧
      riemannianArea (euclideanMetric (E := 𝔼)) G (closedBall 0 (ρ₀ / 2)) ≤
        riemannianArea (euclideanMetric (E := 𝔼)) (foldMap Spos Sneg) (closedBall 0 (ρ₀ / 2)) -
          c₀ * ρ ^ 2 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ₀ := mem_ball_self positiveρ₀
  have dp : DifferentiableAt ℝ Spos 0 :=
    (smoothpos.contDiffAt (isOpen_ball.mem_nhds h0)).differentiableAt (by norm_num)
  have dm : DifferentiableAt ℝ Sneg 0 :=
    (smoothneg.contDiffAt (isOpen_ball.mem_nhds h0)).differentiableAt (by norm_num)
  obtain ⟨W, μp, μm, μp_pos, μm_pos, hJp, hJm⟩ :=
    fold_crease_data positiveρ₀ positiveΛ dp dm immersionpos immersionneg crease folded
  -- the fold angle gives a fixed fraction `q₀ < 1`
  have cos1 : Real.cos θ₀ < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ))
      (by linarith [Real.pi_pos]) positiveθ₀
    rwa [Real.cos_zero] at h
  have cosm1 := Real.neg_one_le_cos θ₀
  obtain ⟨q₀, hq₀⟩ : ∃ q : ℝ, q = (3 + Real.cos θ₀) / 4 := ⟨_, rfl⟩
  rw [← hq₀] at hJp hJm
  have q0nn : 0 ≤ q₀ := by rw [hq₀]; linarith
  have q0le : q₀ ≤ 1 := by rw [hq₀]; linarith
  have q0lt : q₀ < 1 := by rw [hq₀]; linarith
  -- bounds on the first-order data
  obtain ⟨B₀, hB₀⟩ : ∃ B : ℝ, B = ‖fderiv ℝ Spos 0‖ + ‖fderiv ℝ Sneg 0‖ := ⟨_, rfl⟩
  have hAp : ‖fderiv ℝ Spos 0‖ ≤ B₀ := by rw [hB₀]; linarith [norm_nonneg (fderiv ℝ Sneg 0)]
  have hAm : ‖fderiv ℝ Sneg 0‖ ≤ B₀ := by rw [hB₀]; linarith [norm_nonneg (fderiv ℝ Spos 0)]
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = B₀ + μp * ‖W‖ + μm * ‖W‖ := ⟨_, rfl⟩
  have nVp : ‖fderiv ℝ Spos 0 I‖ ≤ ‖fderiv ℝ Spos 0‖ := by
    have h := (fderiv ℝ Spos 0).le_opNorm I
    rwa [Complex.norm_I, mul_one] at h
  have nVm : ‖fderiv ℝ Sneg 0 I‖ ≤ ‖fderiv ℝ Sneg 0‖ := by
    have h := (fderiv ℝ Sneg 0).le_opNorm I
    rwa [Complex.norm_I, mul_one] at h
  have hMp : ‖fderiv ℝ Spos 0 I - μp • W‖ ≤ m := by
    have h1 := norm_sub_le (fderiv ℝ Spos 0 I) (μp • W)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos μp_pos] at h1
    have h2 : 0 ≤ μm * ‖W‖ := mul_nonneg μm_pos.le (norm_nonneg W)
    rw [hm]
    linarith
  have hMm : ‖fderiv ℝ Sneg 0 I - (-μm) • W‖ ≤ m := by
    have h1 := norm_sub_le (fderiv ℝ Sneg 0 I) ((-μm) • W)
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos μm_pos] at h1
    have h2 : 0 ≤ μp * ‖W‖ := mul_nonneg μp_pos.le (norm_nonneg W)
    rw [hm]
    linarith
  have mnn : 0 ≤ m := le_trans (norm_nonneg _) hMp
  have B0nn : 0 ≤ B₀ := le_trans (norm_nonneg _) hAp
  have den : 0 < 3 * B₀ + 2 * m + 5 := by linarith
  -- the smallness parameter
  have gap : 0 < 1 - q₀ := by linarith
  obtain ⟨t₀, ht₀⟩ : ∃ t : ℝ, t = min 1 ((1 - q₀) / (2 * Λ ^ 2) / (3 * B₀ + 2 * m + 5)) :=
    ⟨_, rfl⟩
  have t0pos : 0 < t₀ := by
    rw [ht₀]
    exact lt_min one_pos (by positivity)
  have t0le : t₀ ≤ 1 := by rw [ht₀]; exact min_le_left _ _
  have small : t₀ * (3 * B₀ + 2 * m + 5) ≤ (1 - q₀) / (2 * Λ ^ 2) := by
    have h := min_le_right 1 ((1 - q₀) / (2 * Λ ^ 2) / (3 * B₀ + 2 * m + 5))
    rw [← ht₀, le_div_iff₀ den] at h
    exact h
  have Wpos : 0 < ‖W‖ + 1 := by linarith [norm_nonneg W]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = t₀ / (‖W‖ + 1) := ⟨_, rfl⟩
  have apos : 0 < a := by rw [ha]; exact div_pos t0pos Wpos
  have hs : a * ‖W‖ ≤ t₀ := by
    have e : a * (‖W‖ + 1) = t₀ := by rw [ha]; field_simp
    have : a * ‖W‖ ≤ a * (‖W‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) apos.le
    linarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 1 / a + 1 / μp + 1 / μm := ⟨_, rfl⟩
  have κpos : 0 < κ := by rw [hκ]; positivity
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = min (t₀ / Λ) (ρ₀ / 2) := ⟨_, rfl⟩
  have Rpos : 0 < R := by rw [hR]; exact lt_min (div_pos t0pos positiveΛ) (half_pos positiveρ₀)
  have hRT : R ≤ t₀ / Λ := by rw [hR]; exact min_le_left _ _
  have hRB : R ≤ ρ₀ / 2 := by rw [hR]; exact min_le_right _ _
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (1 - (1 + q₀) / 2) / Λ ^ 2 := ⟨_, rfl⟩
  have kpos : 0 < k := by
    rw [hk]
    have : 0 < 1 - (1 + q₀) / 2 := by linarith
    positivity
  refine ⟨k * π / ((‖W‖ + 1) * (a + μp + μm)) ^ 2, by positivity, κ / (‖W‖ + 1),
    R * (‖W‖ + 1) / κ, by positivity, ?_⟩
  rintro ρ ⟨ρpos, ρle⟩
  exact fold_rounding_at_scale positiveρ₀ positiveΛ smoothpos smoothneg secondpos secondneg immersionpos
    immersionneg crease μp_pos μm_pos apos q0nn q0le t0le hJp hJm hAp hAm hMp hMm hs small hκ κpos
    hRT hRB hk ρpos ρle

end ModelTheorem

section Bundled

/-- The hypotheses of `fold_rounding_area_decrease` at radius `ρ₀`, bundled: this is the `model`
input of `fold_rounding_competitor`. -/
structure FoldModel (Spos Sneg : ℂ → 𝔼) (ρ₀ θ₀ Λ : ℝ) : Prop where
  positiveρ₀ : 0 < ρ₀
  positiveθ₀ : 0 < θ₀
  rightAngle : θ₀ ≤ π / 2
  positiveΛ : 0 < Λ
  smoothpos : ContDiffOn ℝ 2 Spos (ball 0 ρ₀)
  smoothneg : ContDiffOn ℝ 2 Sneg (ball 0 ρ₀)
  secondpos : ∀ z ∈ ball (0 : ℂ) ρ₀, ‖iteratedFDeriv ℝ 2 Spos z‖ ≤ Λ
  secondneg : ∀ z ∈ ball (0 : ℂ) ρ₀, ‖iteratedFDeriv ℝ 2 Sneg z‖ ≤ Λ
  immersionpos : ∀ z ∈ ball (0 : ℂ) ρ₀, ∀ w : ℂ, ‖w‖ ≤ Λ * ‖fderiv ℝ Spos z w‖
  immersionneg : ∀ z ∈ ball (0 : ℂ) ρ₀, ∀ w : ℂ, ‖w‖ ≤ Λ * ‖fderiv ℝ Sneg z w‖
  crease : ∀ x : ℝ, |x| < ρ₀ → Spos x = Sneg x
  folded : ∀ x : ℝ, |x| < ρ₀ →
    ⟪creaseConormal Spos x, creaseConormal Sneg x⟫ ≤
      Real.cos θ₀ * (‖creaseConormal Spos x‖ * ‖creaseConormal Sneg x‖)

theorem FoldModel.area_decrease {Spos Sneg : ℂ → 𝔼} {ρ₀ θ₀ Λ : ℝ}
    (model : FoldModel Spos Sneg ρ₀ θ₀ Λ) :
    ∃ c₀ > 0, ∃ C ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ ρ ∈ Ioc (0 : ℝ) ρ₁, ∃ (G : ℂ → 𝔼) (L : ℝ≥0),
      LipschitzOnWith L G (closedBall 0 (ρ₀ / 2)) ∧
      (∀ z ∈ closedBall (0 : ℂ) (ρ₀ / 2), C * ρ ≤ ‖z‖ → G z = foldMap Spos Sneg z) ∧
      (∀ z ∈ closedBall (0 : ℂ) (ρ₀ / 2), ‖G z - foldMap Spos Sneg z‖ ≤ ρ) ∧
      riemannianArea (euclideanMetric (E := 𝔼)) G (closedBall 0 (ρ₀ / 2)) ≤
        riemannianArea (euclideanMetric (E := 𝔼)) (foldMap Spos Sneg) (closedBall 0 (ρ₀ / 2)) -
          c₀ * ρ ^ 2 :=
  fold_rounding_area_decrease model.positiveρ₀ model.positiveθ₀ model.rightAngle
    model.positiveΛ model.smoothpos model.smoothneg model.secondpos model.secondneg model.immersionpos
    model.immersionneg model.crease model.folded

theorem FoldModel.foldMap_lipschitzOn {Spos Sneg : ℂ → 𝔼} {ρ₀ θ₀ Λ : ℝ}
    (model : FoldModel Spos Sneg ρ₀ θ₀ Λ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (foldMap Spos Sneg) (ball 0 ρ₀) := by
  obtain ⟨L, _, hF⟩ := fold_scale_lipschitz (ε := 0) (a := 0) (μp := 0) (μm := 0) (W := 0)
    model.positiveρ₀ le_rfl model.smoothpos model.smoothneg model.secondpos model.secondneg model.crease
  exact ⟨L, hF⟩

end Bundled

section Transfer

/-- The conformal domain metric dominates the Euclidean distance (`δ ≤ 1`). -/
theorem fold_edist_le_domain {S Ω : Set 𝔼} {x₀ : 𝔼} {R c : ℝ} {δ : 𝔼 → ℝ}
    (h : IsTubeRegionBarrier S Ω x₀ R c δ) (u u' : h.positive) :
    edist (u : 𝔼) (u' : 𝔼) ≤ riemannianEDistOf (canonicalPositiveDomainMetric
      (euclideanMetric (E := 𝔼)) h.smooth h.positive h.mem_positive) u u' := by
  have e1 : edist (u : 𝔼) (u' : 𝔼) =
      riemannianEDistOf (euclideanMetric (E := 𝔼)) (u : 𝔼) (u' : 𝔼) :=
    (riemannianEDistOf_standardEuclideanMetric (u : 𝔼) (u' : 𝔼)).symm
  rw [e1]
  refine (DifferentialGeometry.riemannianEDistOf_le_restrictOpen _ h.positive u u').trans ?_
  apply DifferentialGeometry.edistOf_mono
  intro x w
  rw [canonicalPositiveDomainMetric_inner]
  have hδ : 0 < δ (x : 𝔼) := (h.mem_positive _).mp x.2
  have hδ1 : δ (x : 𝔼) ≤ 1 := h.atMostOne _
  have hinv : 1 ≤ (δ (x : 𝔼))⁻¹ ^ 2 := by
    have h1 : 1 ≤ (δ (x : 𝔼))⁻¹ := by
      rw [le_inv_comm₀ one_pos hδ, inv_one]
      exact hδ1
    nlinarith
  have hnn : 0 ≤ ((euclideanMetric (E := 𝔼)).restrictOpen h.positive).inner x w w := by
    change 0 ≤ @inner ℝ 𝔼 _ w w
    exact real_inner_self_nonneg
  nlinarith

/-- A map that is Lipschitz on a closed disk has integrable area density there. -/
theorem fold_integrableOn_closedBall {u : ℂ → 𝔼} {K : ℝ≥0} {b : ℂ} {r : ℝ}
    (hlip : LipschitzOnWith K u (closedBall b r)) :
    IntegrableOn (euclideanAreaDensity u) (closedBall b r) := by
  refine Measure.integrableOn_of_bounded (M := (K : ℝ) ^ 2) measure_closedBall_lt_top.ne
    (measurable_euclideanAreaDensity u).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_closedBall]
  have hs : ∀ᵐ z : ℂ ∂volume, z ∉ sphere b r :=
    measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume b r)
  filter_upwards [hs] with z hz hzB
  have hball : z ∈ ball b r :=
    Metric.mem_ball.mpr (lt_of_le_of_ne (Metric.mem_closedBall.mp hzB) hz)
  rw [Real.norm_eq_abs, abs_of_nonneg (euclideanAreaDensity_nonneg u z)]
  exact fold_density_le_of_lipschitzOn (isOpen_ball.mem_nhds hball)
    (hlip.mono ball_subset_closedBall)

/-- Near the core the conformal distance is at most twice the Euclidean distance. -/
theorem fold_domain_edist_le_near_core {S Ω : Set 𝔼} {x₀ : 𝔼} {R c : ℝ} {δ : 𝔼 → ℝ}
    (h : IsTubeRegionBarrier S Ω x₀ R c δ) {x : 𝔼} {s : ℝ}
    (half : ∀ y ∈ closedBall x s, 1 / 2 ≤ δ y) {u u' : h.positive}
    (hu : (u : 𝔼) ∈ closedBall x s) (hu' : (u' : 𝔼) ∈ closedBall x s) :
    riemannianEDistOf (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
      h.positive h.mem_positive) u u' ≤ 2 * edist (u : 𝔼) (u' : 𝔼) := by
  classical
  let f : 𝔼 → h.positive := fun y => if hy : y ∈ h.positive then ⟨y, hy⟩ else u
  have fval : ∀ y (hy : y ∈ h.positive), f y = ⟨y, hy⟩ := fun y hy => dite_eq_left hy
  have hsub : closedBall x s ⊆ (h.positive : Set 𝔼) := fun y hy =>
    (h.mem_positive y).mpr (by linarith [half y hy])
  have hval : ∀ y ∈ (h.positive : Set 𝔼), ((f y : h.positive) : 𝔼) = y := fun y hy => by
    rw [fval y hy]
  have smooth : ContMDiffOn 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) 1 f (h.positive : Set 𝔼) := by
    rw [← DifferentialGeometry.Manifold.contMDiffOn_subtypeVal_comp_iff h.positive f]
    exact contMDiffOn_id.congr (fun y hy => hval y hy)
  have deriv : ∀ p ∈ (h.positive : Set 𝔼), ∀ w : 𝔼,
      (mfderiv 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) f p w : 𝔼) = w := by
    intro p hp w
    have e1 := DifferentialGeometry.Topology.mfderiv_subtypeVal_comp (I := 𝓘(ℝ, 𝔼))
      (J := 𝓘(ℝ, 𝔼)) h.positive f p
    have ev : (Subtype.val ∘ f) =ᶠ[𝓝 p] id := by
      filter_upwards [h.positive.isOpen.mem_nhds hp] with y hy
      exact hval y hy
    rw [← e1, ev.mfderiv_eq, mfderiv_id]
    rfl
  have speed : ∀ p ∈ closedBall x s, ∀ w : 𝔼,
      Real.sqrt ((canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth h.positive
        h.mem_positive).inner (f p) (mfderiv 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) f p w)
          (mfderiv 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) f p w)) ≤ ((2 : ℝ≥0) : ℝ) * ‖w‖ := by
    intro p hp w
    have hfp : ((f p : h.positive) : 𝔼) = p := hval p (hsub hp)
    have e : (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth h.positive
        h.mem_positive).inner (f p) (mfderiv 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) f p w)
          (mfderiv 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) f p w) = (δ p)⁻¹ ^ 2 * ‖w‖ ^ 2 := by
      rw [canonicalPositiveDomainMetric_inner, hfp]
      have h1 : ((euclideanMetric (E := 𝔼)).restrictOpen h.positive).inner (f p)
          (mfderiv 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) f p w) (mfderiv 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) f p w) =
          @inner ℝ 𝔼 _ (mfderiv 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) f p w : 𝔼)
            (mfderiv 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) f p w : 𝔼) := rfl
      rw [h1, deriv p (hsub hp) w, real_inner_self_eq_norm_sq]
    rw [e]
    have hδ := half p hp
    have hδpos : 0 < δ p := by linarith
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_sq (norm_nonneg w)]
    have hle : (δ p)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hδpos (by norm_num)]
      linarith
    push_cast
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg w)
  have key := riemannian_edist_le_on_convex_source _ h.positive.isOpen smooth hsub
    (convex_closedBall x s) speed hu hu'
  have fu : f (u : 𝔼) = u := by rw [fval _ u.2]
  have fu' : f (u' : 𝔼) = u' := by rw [fval _ u'.2]
  rw [fu, fu'] at key
  simpa using key

/-- **Gluing along segments.** A map that agrees with a Lipschitz map off a closed set `K`, and
satisfies local Lipschitz bounds at the points of `K` (towards points of an open `D ⊇ K`), is
Lipschitz on every convex set. -/
theorem fold_lipschitz_of_local {M : Type*} [TopologicalSpace M] [ChartedSpace 𝔼 M]
    [IsManifold 𝓘(ℝ, 𝔼) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, 𝔼) M) {B K D : Set ℂ}
    (hB : Convex ℝ B) (hK : IsClosed K) (hD : IsOpen D) (hKD : K ⊆ D) {v v' : ℂ → M}
    {L₀ L₁ : ℝ≥0} (agree : ∀ z, z ∉ K → v' z = v z)
    (hv : ∀ z ∈ B, ∀ z' ∈ B, riemannianEDistOf g (v z) (v z') ≤ (L₀ : ℝ≥0∞) * edist z z')
    (near : ∀ z₁ ∈ K, ∃ η > 0, ∀ z₂ ∈ D, dist z₁ z₂ < η →
      riemannianEDistOf g (v' z₁) (v' z₂) ≤ (L₁ : ℝ≥0∞) * edist z₁ z₂) :
    ∀ z ∈ B, ∀ z' ∈ B,
      riemannianEDistOf g (v' z) (v' z') ≤ ((max L₀ L₁ : ℝ≥0) : ℝ≥0∞) * edist z z' := by
  intro z hz z' hz'
  set p : ℝ → ℂ := fun t => z + (t : ℂ) * (z' - z) with hp
  have pcont : Continuous p := by
    rw [hp]
    fun_prop
  have pB : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ B := by
    intro t ht
    have := hB.add_smul_sub_mem hz hz' ht
    simpa [hp, Complex.real_smul] using this
  have hpd : ∀ s t : ℝ, edist (p s) (p t) = ENNReal.ofReal |s - t| * edist z z' := by
    intro s t
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1
    have e : p s - p t = ((s - t : ℝ) : ℂ) * (z' - z) := by
      simp only [hp]
      push_cast
      ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev z' z]
  have loc : ∀ t₀ ∈ Icc (0 : ℝ) 1, ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, |t - t₀| < δ →
      riemannianEDistOf g (v' (p t₀)) (v' (p t)) ≤
        ENNReal.ofReal |t - t₀| * (((max L₀ L₁ : ℝ≥0) : ℝ≥0∞) * edist z z') := by
    intro t₀ ht₀
    by_cases hK₀ : p t₀ ∈ K
    · obtain ⟨η, ηpos, hη⟩ := near (p t₀) hK₀
      have hDnhds : ∀ᶠ t in 𝓝 t₀, p t ∈ D :=
        pcont.continuousAt.preimage_mem_nhds (hD.mem_nhds (hKD hK₀))
      have hηnhds : ∀ᶠ t in 𝓝 t₀, dist (p t₀) (p t) < η := by
        have hc := pcont.continuousAt (x := t₀)
        filter_upwards [(Metric.tendsto_nhds.mp hc) η ηpos] with t ht
        rw [dist_comm]
        exact ht
      obtain ⟨δ, δpos, hδ⟩ := Metric.eventually_nhds_iff.mp (hDnhds.and hηnhds)
      refine ⟨δ, δpos, fun t _ ht => ?_⟩
      obtain ⟨hD', hη'⟩ := hδ (show dist t t₀ < δ by rwa [Real.dist_eq])
      calc riemannianEDistOf g (v' (p t₀)) (v' (p t)) ≤ (L₁ : ℝ≥0∞) * edist (p t₀) (p t) :=
            hη _ hD' hη'
        _ ≤ ((max L₀ L₁ : ℝ≥0) : ℝ≥0∞) * edist (p t₀) (p t) := by
            gcongr
            exact le_max_right _ _
        _ = ENNReal.ofReal |t - t₀| * (((max L₀ L₁ : ℝ≥0) : ℝ≥0∞) * edist z z') := by
            rw [hpd, abs_sub_comm]
            ring
    · have hKnhds : ∀ᶠ t in 𝓝 t₀, p t ∉ K :=
        pcont.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hK₀)
      obtain ⟨δ, δpos, hδ⟩ := Metric.eventually_nhds_iff.mp hKnhds
      refine ⟨δ, δpos, fun t ht hlt => ?_⟩
      have hKt := hδ (show dist t t₀ < δ by rwa [Real.dist_eq])
      rw [agree _ hK₀, agree _ hKt]
      calc riemannianEDistOf g (v (p t₀)) (v (p t)) ≤ (L₀ : ℝ≥0∞) * edist (p t₀) (p t) :=
            hv _ (pB t₀ ht₀) _ (pB t ht)
        _ ≤ ((max L₀ L₁ : ℝ≥0) : ℝ≥0∞) * edist (p t₀) (p t) := by
            gcongr
            exact le_max_left _ _
        _ = ENNReal.ofReal |t - t₀| * (((max L₀ L₁ : ℝ≥0) : ℝ≥0∞) * edist z z') := by
            rw [hpd, abs_sub_comm]
            ring
  have key := riemannian_unit_interval_bound g (F := fun t => v' (p t)) loc 1
    ⟨zero_le_one, le_rfl⟩
  have e0 : p 0 = z := by simp [hp]
  have e1 : p 1 = z' := by simp [hp]
  simp only [e0, e1, ENNReal.ofReal_one, one_mul] at key
  exact key

/-- Area is transported through a bi-Lipschitz chart onto a ball. -/
theorem fold_area_transport {u : ℂ → 𝔼} {K : ℝ≥0} {s : ℝ}
    (hu : LipschitzOnWith K u (closedBall 0 s)) {ψ φ : ℂ → ℂ} {Kψ : ℝ≥0}
    (ψLip : LipschitzWith Kψ ψ) (φLip : LipschitzWith Kψ φ) {D : Set ℂ} (hD : IsOpen D)
    (inv : ∀ z ∈ D, φ (ψ z) = z) (image : ψ '' D = ball 0 s) :
    riemannianArea (euclideanMetric (E := 𝔼)) (u ∘ ψ) D =
      riemannianArea (euclideanMetric (E := 𝔼)) u (closedBall 0 s) := by
  obtain ⟨û, hû, hEq⟩ := hu.extend_finite_dimension
  have mapsD : ∀ z ∈ D, ψ z ∈ closedBall (0 : ℂ) s := fun z hz =>
    ball_subset_closedBall (image ▸ mem_image_of_mem ψ hz)
  have e1 : riemannianArea (euclideanMetric (E := 𝔼)) (u ∘ ψ) D =
      riemannianArea (euclideanMetric (E := 𝔼)) (û ∘ ψ) D :=
    riemannianArea_congr_on_open _ hD (fun z hz => hEq (mapsD z hz))
  have hûR : ∀ x y, riemannianEDistOf (euclideanMetric (E := 𝔼)) (û x) (û y) ≤
      ((lipschitzExtensionConstant 𝔼 * K : ℝ≥0) : ℝ≥0∞) * edist x y := by
    intro x y
    have hd : riemannianEDistOf (euclideanMetric (E := 𝔼)) (û x) (û y) = edist (û x) (û y) :=
      riemannianEDistOf_standardEuclideanMetric (û x) (û y)
    rw [hd]
    exact hû x y
  have hL : ∀ x ∈ D, ∀ y ∈ D, edist x y ≤ (Kψ : ℝ≥0∞) * edist (ψ x) (ψ y) := by
    intro x hx y hy
    have := φLip (ψ x) (ψ y)
    rwa [inv x hx, inv y hy] at this
  rw [e1, riemannianArea_precomp_on _ hûR hD ψLip.lipschitzOnWith hL, image,
    riemannianArea_closedBall_eq_ball]
  exact riemannianArea_congr_on_open _ isOpen_ball
    (fun z hz => (hEq (ball_subset_closedBall hz)).symm)

end Transfer

section Competitor

/-- **Fold rounding as a barrier competitor** (study §4.16 (b), transfer). If a Lipschitz
competitor `v` of an F6 Morrey disk on `B̄(b, r)` (same sphere values, image in the disk's image,
same area) is, near `p`, a fold `foldMap Spos Sneg ∘ ψ` in a bi-Lipschitz chart `ψ`, then rounding the
fold at every small scale `ρ` produces exactly the `rounding` input of
`barrier_small_scale_rounding_contradiction`. -/
theorem fold_rounding_competitor {S Ω : Set 𝔼} {x₀ : 𝔼} {R c : ℝ} {δ : 𝔼 → ℝ}
    (h : IsTubeRegionBarrier S Ω x₀ R c δ) {γU : freeLoop h.positive}
    {q : C(closedDisk, h.positive)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
      h.positive h.mem_positive) γU q)
    {b : ℂ} {r : ℝ} (hbr : ‖b‖ + r < 1)
    (core : ∀ z ∈ closedBall b r, δ ((diskExtension q z : h.positive) : 𝔼) = 1)
    {v : ℂ → h.positive} {L₀ : ℝ≥0}
    (hvL : ∀ z ∈ closedBall b r, ∀ z' ∈ closedBall b r,
      riemannianEDistOf (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
        h.positive h.mem_positive) (v z) (v z') ≤ (L₀ : ℝ≥0∞) * edist z z')
    (heq : ∀ z ∈ sphere b r, v z = diskExtension q z)
    (image : ∀ z ∈ closedBall b r, ∃ w ∈ closedBall b r, v z = diskExtension q w)
    (sameArea : riemannianArea ((euclideanMetric (E := 𝔼)).restrictOpen h.positive) v
      (closedBall b r) = riemannianArea ((euclideanMetric (E := 𝔼)).restrictOpen h.positive)
        (diskExtension q) (closedBall b r))
    {p : ℂ} {ρ₀ : ℝ} (inside : closedBall p ρ₀ ⊆ ball b r) {ψ φ : ℂ → ℂ} {Kψ : ℝ≥0}
    (chart : LipschitzWith Kψ ψ ∧ LipschitzWith Kψ φ ∧ ψ p = 0 ∧
      (∀ z ∈ closedBall p ρ₀, φ (ψ z) = z) ∧ ball (0 : ℂ) (ρ₀ / Kψ) ⊆ ψ '' ball p ρ₀)
    {Spos Sneg : ℂ → 𝔼} {θ₀ Λ : ℝ}
    (model : FoldModel Spos Sneg (ρ₀ / Kψ) θ₀ Λ)
    (fold : ∀ z ∈ closedBall p ρ₀, (v z : 𝔼) = foldMap Spos Sneg (ψ z)) :
    ∃ c₀ > 0, ∃ ρ₁ > 0, ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₁ → ∃ (v' : ℂ → h.positive) (L : ℝ≥0),
      (∀ z ∈ closedBall b r, ∀ z' ∈ closedBall b r,
        riemannianEDistOf (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
          h.positive h.mem_positive) (v' z) (v' z') ≤ (L : ℝ≥0∞) * edist z z') ∧
      (∀ z ∈ sphere b r, v' z = diskExtension q z) ∧
      (∀ z ∈ closedBall b r, ∃ x, δ x = 1 ∧ ‖(v' z : 𝔼) - x‖ ≤ ρ) ∧
      IntegrableOn (riemannianAreaDensity ((euclideanMetric (E := 𝔼)).restrictOpen h.positive) v')
        (closedBall b r) ∧
      riemannianArea ((euclideanMetric (E := 𝔼)).restrictOpen h.positive) v' (closedBall b r) ≤
        riemannianArea ((euclideanMetric (E := 𝔼)).restrictOpen h.positive) (diskExtension q)
          (closedBall b r) - c₀ * ρ ^ 2 := by
  classical
  -- The Morrey property and `‖b‖ + r < 1` are used only by the closing step.
  have _ := hq
  have _ := hbr
  obtain ⟨ψLip, φLip, ψp, φψ, ψsurj⟩ := chart
  have ρ'pos : 0 < ρ₀ / Kψ := model.positiveρ₀
  have Kpos : 0 < (Kψ : ℝ) := by
    rcases (NNReal.coe_nonneg Kψ).lt_or_eq with hK | hK
    · exact hK
    · rw [← hK, div_zero] at ρ'pos
      exact absurd ρ'pos (lt_irrefl 0)
  have ρ₀pos : 0 < ρ₀ := by
    have := mul_pos ρ'pos Kpos
    rwa [div_mul_cancel₀ _ Kpos.ne'] at this
  have back0 : ∀ z ∈ closedBall p ρ₀, dist z p ≤ Kψ * ‖ψ z‖ := by
    intro z hz
    have h1 := φLip.dist_le_mul (ψ z) (ψ p)
    rwa [φψ z hz, φψ p (mem_closedBall_self ρ₀pos.le), ψp, dist_zero_right] at h1
  have vcore : ∀ z ∈ closedBall b r, δ (v z : 𝔼) = 1 := by
    intro z hz
    obtain ⟨w, hw, hvw⟩ := image z hz
    rw [hvw]
    exact core w hw
  -- the Euclidean model and the Lipschitz bound of the fold
  obtain ⟨c₀, c₀pos, C, ρ₁', ρ₁'pos, rounding⟩ := model.area_decrease
  obtain ⟨LF, lipF⟩ := model.foldMap_lipschitzOn
  have lipF' : LipschitzOnWith LF (foldMap Spos Sneg) (closedBall 0 (ρ₀ / Kψ / 2)) :=
    lipF.mono (closedBall_subset_ball (half_lt_self ρ'pos))
  -- near the core the barrier is at least `1/2`
  obtain ⟨Cf, ρf, Cfnn, ρfpos, lowerFlat⟩ := h.near_core_lower
  obtain ⟨ρh, hρh⟩ : ∃ s : ℝ, s = min ρf (min 1 (1 / (2 * (Cf + 1)))) := ⟨_, rfl⟩
  have ρhpos : 0 < ρh := by rw [hρh]; positivity
  have halfδ : ∀ x y : 𝔼, δ x = 1 → ‖y - x‖ ≤ ρh → 1 / 2 ≤ δ y := by
    intro x y hx hy
    have h1 : ρh ≤ ρf := by rw [hρh]; exact min_le_left _ _
    have h2 : ρh ≤ 1 := by rw [hρh]; exact (min_le_right _ _).trans (min_le_left _ _)
    have h3 : ρh ≤ 1 / (2 * (Cf + 1)) := by
      rw [hρh]; exact (min_le_right _ _).trans (min_le_right _ _)
    have hlow := lowerFlat y ρh h1 ⟨x, hx, hy⟩
    have fourth : ρh ^ 4 ≤ ρh := by
      have h3' : ρh ^ 3 ≤ 1 := pow_le_one₀ ρhpos.le h2
      have : ρh ^ 4 = ρh * ρh ^ 3 := by ring
      rw [this]
      exact mul_le_of_le_one_right ρhpos.le h3'
    have hC : Cf * ρh ^ 4 ≤ Cf * (1 / (2 * (Cf + 1))) :=
      mul_le_mul_of_nonneg_left (fourth.trans h3) Cfnn
    have hC2 : Cf * (1 / (2 * (Cf + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    linarith
  -- the admissible scales
  obtain ⟨ρ₁, hρ₁⟩ : ∃ s : ℝ, s = min ρ₁' (min (ρh / 2) (ρ₀ / Kψ / (4 * (|C| + 1)))) :=
    ⟨_, rfl⟩
  have ρ₁pos : 0 < ρ₁ := by rw [hρ₁]; positivity
  refine ⟨c₀, c₀pos, ρ₁, ρ₁pos, fun ρ ρpos ρle => ?_⟩
  have ρle₁ : ρ ≤ ρ₁' := ρle.trans (by rw [hρ₁]; exact min_le_left _ _)
  have ρleh : 2 * ρ ≤ ρh := by
    have : ρ ≤ ρh / 2 := ρle.trans (by rw [hρ₁]; exact (min_le_right _ _).trans (min_le_left _ _))
    linarith
  have ρleC : C * ρ < ρ₀ / Kψ / 2 := by
    have h1 : ρ ≤ ρ₀ / Kψ / (4 * (|C| + 1)) :=
      ρle.trans (by rw [hρ₁]; exact (min_le_right _ _).trans (min_le_right _ _))
    have h2 : C * ρ ≤ |C| * ρ := mul_le_mul_of_nonneg_right (le_abs_self C) ρpos.le
    have h3 : |C| * ρ ≤ |C| * (ρ₀ / Kψ / (4 * (|C| + 1))) :=
      mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
    have h4 : |C| * (ρ₀ / Kψ / (4 * (|C| + 1))) < ρ₀ / Kψ / 2 := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      have : 0 ≤ |C| * (ρ₀ / Kψ) := mul_nonneg (abs_nonneg C) ρ'pos.le
      linarith
    linarith
  obtain ⟨G, LG, lipG, outside, near, area⟩ := rounding ρ ⟨ρpos, ρle₁⟩
  -- the regions of the surgery
  obtain ⟨D, hD⟩ : ∃ D : Set ℂ, D = ball p ρ₀ ∩ ψ ⁻¹' ball 0 (ρ₀ / Kψ / 2) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Set ℂ, K = closedBall p ρ₀ ∩ ψ ⁻¹' closedBall 0 (C * ρ) := ⟨_, rfl⟩
  have Dopen : IsOpen D := by
    rw [hD]; exact isOpen_ball.inter (isOpen_ball.preimage ψLip.continuous)
  have Kclosed : IsClosed K := by
    rw [hK]; exact isClosed_closedBall.inter (isClosed_closedBall.preimage ψLip.continuous)
  have Dcl : ∀ z ∈ D, z ∈ closedBall p ρ₀ := fun z hz => by
    rw [hD] at hz; exact ball_subset_closedBall hz.1
  have DB : D ⊆ closedBall b r := fun z hz =>
    ball_subset_closedBall (inside (Dcl z hz))
  have Dψ : ∀ z ∈ D, ψ z ∈ closedBall (0 : ℂ) (ρ₀ / Kψ / 2) := fun z hz => by
    rw [hD] at hz; exact ball_subset_closedBall hz.2
  have KD : K ⊆ D := by
    intro z hz
    rw [hK] at hz
    obtain ⟨hz1, hz2⟩ := hz
    have hψ : ‖ψ z‖ ≤ C * ρ := mem_closedBall_zero_iff.mp hz2
    rw [hD]
    refine ⟨?_, ?_⟩
    · have h1 := back0 z hz1
      have h2 : (Kψ : ℝ) * ‖ψ z‖ < Kψ * (ρ₀ / Kψ / 2) :=
        mul_lt_mul_of_pos_left (lt_of_le_of_lt hψ ρleC) Kpos
      have h3 : (Kψ : ℝ) * (ρ₀ / Kψ / 2) = ρ₀ / 2 := by field_simp
      rw [Metric.mem_ball]
      linarith
    · show ψ z ∈ ball (0 : ℂ) (ρ₀ / Kψ / 2)
      rw [mem_ball_zero_iff]
      exact lt_of_le_of_lt hψ ρleC
  have imageD : ψ '' D = ball (0 : ℂ) (ρ₀ / Kψ / 2) := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hD] at hz
      exact hz.2
    · intro hw
      have hw' : w ∈ ball (0 : ℂ) (ρ₀ / Kψ) := ball_subset_ball (half_le_self ρ'pos.le) hw
      obtain ⟨z, hz, hzw⟩ := ψsurj hw'
      refine ⟨z, ?_, hzw⟩
      rw [hD]
      exact ⟨hz, show ψ z ∈ ball (0 : ℂ) (ρ₀ / Kψ / 2) by rw [hzw]; exact hw⟩
  -- the rounded competitor
  have Gpos : ∀ z ∈ D, G (ψ z) ∈ h.positive := by
    intro z hz
    have hnear := near (ψ z) (Dψ z hz)
    rw [← fold z (Dcl z hz)] at hnear
    have := halfδ (v z : 𝔼) (G (ψ z)) (vcore z (DB hz)) (hnear.trans (by linarith))
    exact (h.mem_positive _).mpr (by linarith)
  obtain ⟨v', hv'⟩ : ∃ f : ℂ → h.positive, f = fun z =>
      if z ∈ D then (if hy : G (ψ z) ∈ h.positive then ⟨G (ψ z), hy⟩ else v z) else v z :=
    ⟨_, rfl⟩
  have v'D : ∀ z ∈ D, ((v' z : h.positive) : 𝔼) = G (ψ z) := by
    intro z hz
    rw [hv']
    dsimp only
    rw [ite_eq_left hz, dite_eq_left (Gpos z hz)]
  have v'out : ∀ z, z ∉ D → v' z = v z := by
    intro z hz
    rw [hv']
    exact ite_eq_right hz
  have agree : ∀ z, z ∉ K → v' z = v z := by
    intro z hz
    by_cases hzD : z ∈ D
    · apply Subtype.ext
      rw [v'D z hzD]
      have hfar : C * ρ ≤ ‖ψ z‖ := by
        by_contra hlt
        apply hz
        rw [hK]
        exact ⟨Dcl z hzD, mem_closedBall_zero_iff.mpr (le_of_lt (not_le.mp hlt))⟩
      rw [outside (ψ z) (Dψ z hzD) hfar, ← fold z (Dcl z hzD)]
    · exact v'out z hzD
  -- the local conformal Lipschitz bound inside the surgery region
  obtain ⟨L₁, hL₁⟩ : ∃ L : ℝ≥0, L = 2 * LG * Kψ := ⟨_, rfl⟩
  have nearLip : ∀ z₁ ∈ K, ∃ η > 0, ∀ z₂ ∈ D, dist z₁ z₂ < η →
      riemannianEDistOf (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
        h.positive h.mem_positive) (v' z₁) (v' z₂) ≤ (L₁ : ℝ≥0∞) * edist z₁ z₂ := by
    intro z₁ hz₁
    have hz₁D := KD hz₁
    refine ⟨ρ / ((LG : ℝ) * Kψ + 1), by positivity, fun z₂ hz₂ hdist => ?_⟩
    have hGd : dist (G (ψ z₁)) (G (ψ z₂)) ≤ LG * Kψ * dist z₁ z₂ := by
      have h1 := lipG.dist_le_mul (ψ z₁) (Dψ z₁ hz₁D) (ψ z₂) (Dψ z₂ hz₂)
      have h2 := ψLip.dist_le_mul z₁ z₂
      calc dist (G (ψ z₁)) (G (ψ z₂)) ≤ LG * dist (ψ z₁) (ψ z₂) := h1
        _ ≤ LG * (Kψ * dist z₁ z₂) := mul_le_mul_of_nonneg_left h2 LG.coe_nonneg
        _ = LG * Kψ * dist z₁ z₂ := by ring
    have hsmall : (LG : ℝ) * Kψ * dist z₁ z₂ ≤ ρ := by
      have h1 : dist z₁ z₂ * ((LG : ℝ) * Kψ + 1) < ρ := by
        rwa [lt_div_iff₀ (by positivity)] at hdist
      have h2 : 0 ≤ dist z₁ z₂ := dist_nonneg
      linarith
    have hxc : δ (v z₁ : 𝔼) = 1 := vcore z₁ (DB hz₁D)
    have near₁ : ‖G (ψ z₁) - (v z₁ : 𝔼)‖ ≤ ρ := by
      have := near (ψ z₁) (Dψ z₁ hz₁D)
      rwa [← fold z₁ (Dcl z₁ hz₁D)] at this
    have mem₁ : ((v' z₁ : h.positive) : 𝔼) ∈ closedBall (v z₁ : 𝔼) (2 * ρ) := by
      rw [v'D z₁ hz₁D, mem_closedBall, dist_eq_norm]
      linarith
    have mem₂ : ((v' z₂ : h.positive) : 𝔼) ∈ closedBall (v z₁ : 𝔼) (2 * ρ) := by
      rw [v'D z₂ hz₂, mem_closedBall]
      have t := dist_triangle (G (ψ z₂)) (G (ψ z₁)) (v z₁ : 𝔼)
      have t1 : dist (G (ψ z₂)) (G (ψ z₁)) ≤ ρ := by
        rw [dist_comm]
        linarith
      have t2 : dist (G (ψ z₁)) (v z₁ : 𝔼) ≤ ρ := by
        rw [dist_eq_norm]
        exact near₁
      linarith
    have halfBall : ∀ y ∈ closedBall (v z₁ : 𝔼) (2 * ρ), 1 / 2 ≤ δ y := fun y hy =>
      halfδ (v z₁ : 𝔼) y hxc ((mem_closedBall_iff_norm.mp hy).trans ρleh)
    have key := fold_domain_edist_le_near_core h halfBall mem₁ mem₂
    rw [v'D z₁ hz₁D, v'D z₂ hz₂] at key
    have hGe : edist (G (ψ z₁)) (G (ψ z₂)) ≤ (LG : ℝ≥0∞) * ((Kψ : ℝ≥0∞) * edist z₁ z₂) :=
      (lipG (Dψ z₁ hz₁D) (Dψ z₂ hz₂)).trans (mul_le_mul_of_nonneg_left (ψLip z₁ z₂) zero_le)
    calc riemannianEDistOf (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
          h.positive h.mem_positive) (v' z₁) (v' z₂) ≤ 2 * edist (G (ψ z₁)) (G (ψ z₂)) := key
      _ ≤ 2 * ((LG : ℝ≥0∞) * ((Kψ : ℝ≥0∞) * edist z₁ z₂)) :=
          mul_le_mul_of_nonneg_left hGe zero_le
      _ = (L₁ : ℝ≥0∞) * edist z₁ z₂ := by
          rw [hL₁]
          push_cast
          ring
  -- the competitor is Lipschitz on the parameter disk
  have lipV' := fold_lipschitz_of_local _ (convex_closedBall b r) Kclosed Dopen KD agree hvL
    nearLip
  -- areas
  have euclidLipV' : LipschitzOnWith (max L₀ L₁) (Subtype.val ∘ v') (closedBall b r) := by
    intro z hz z' hz'
    exact (fold_edist_le_domain h (v' z) (v' z')).trans (lipV' z hz z' hz')
  have euclidLipV : LipschitzOnWith L₀ (Subtype.val ∘ v) (closedBall b r) := by
    intro z hz z' hz'
    exact (fold_edist_le_domain h (v z) (v z')).trans (hvL z hz z' hz')
  have intV' := fold_integrableOn_closedBall euclidLipV'
  have intV := fold_integrableOn_closedBall euclidLipV
  have densEq : ∀ u : ℂ → h.positive,
      riemannianAreaDensity ((euclideanMetric (E := 𝔼)).restrictOpen h.positive) u =
        euclideanAreaDensity (Subtype.val ∘ u) := by
    intro u
    funext z
    rw [riemannianAreaDensity_restrictOpen, fold_riemannianAreaDensity_euclidean]
  have areaV' : riemannianArea ((euclideanMetric (E := 𝔼)).restrictOpen h.positive) v'
      (closedBall b r) = ∫ z in closedBall b r, euclideanAreaDensity (Subtype.val ∘ v') z := by
    rw [riemannianArea_restrictOpen, fold_riemannianArea_euclidean]
  have areaV : riemannianArea ((euclideanMetric (E := 𝔼)).restrictOpen h.positive) v
      (closedBall b r) = ∫ z in closedBall b r, euclideanAreaDensity (Subtype.val ∘ v) z := by
    rw [riemannianArea_restrictOpen, fold_riemannianArea_euclidean]
  have splitV' := setIntegral_sdiff Dopen.measurableSet intV' DB
  have splitV := setIntegral_sdiff Dopen.measurableSet intV DB
  have same : ∫ z in closedBall b r \ D, euclideanAreaDensity (Subtype.val ∘ v') z =
      ∫ z in closedBall b r \ D, euclideanAreaDensity (Subtype.val ∘ v) z := by
    apply setIntegral_congr_fun (measurableSet_closedBall.diff Dopen.measurableSet)
    intro z hz
    have hzK : z ∉ K := fun hzK => hz.2 (KD hzK)
    apply fold_density_congr
    filter_upwards [Kclosed.isOpen_compl.mem_nhds hzK] with w hw
    simp only [Function.comp_apply, agree w hw]
  have onD' : ∫ z in D, euclideanAreaDensity (Subtype.val ∘ v') z =
      riemannianArea (euclideanMetric (E := 𝔼)) G (closedBall 0 (ρ₀ / Kψ / 2)) := by
    rw [← fold_riemannianArea_euclidean,
      riemannianArea_congr_on_open _ Dopen (u := Subtype.val ∘ v') (v := G ∘ ψ)
        (fun z hz => v'D z hz)]
    exact fold_area_transport lipG ψLip φLip Dopen (fun z hz => φψ z (Dcl z hz)) imageD
  have onD : ∫ z in D, euclideanAreaDensity (Subtype.val ∘ v) z =
      riemannianArea (euclideanMetric (E := 𝔼)) (foldMap Spos Sneg) (closedBall 0 (ρ₀ / Kψ / 2)) := by
    rw [← fold_riemannianArea_euclidean,
      riemannianArea_congr_on_open _ Dopen (u := Subtype.val ∘ v) (v := foldMap Spos Sneg ∘ ψ)
        (fun z hz => fold z (Dcl z hz))]
    exact fold_area_transport lipF' ψLip φLip Dopen (fun z hz => φψ z (Dcl z hz)) imageD
  refine ⟨v', max L₀ L₁, lipV', ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hzD : z ∉ D := by
      intro hzD
      have hb : z ∈ ball b r := inside (Dcl z hzD)
      rw [Metric.mem_ball] at hb
      rw [Metric.mem_sphere] at hz
      linarith
    rw [v'out z hzD]
    exact heq z hz
  · intro z hz
    refine ⟨(v z : 𝔼), vcore z hz, ?_⟩
    by_cases hzD : z ∈ D
    · rw [v'D z hzD]
      have := near (ψ z) (Dψ z hzD)
      rwa [← fold z (Dcl z hzD)] at this
    · rw [v'out z hzD, sub_self, norm_zero]
      exact ρpos.le
  · rw [densEq]
    exact intV'
  · rw [← sameArea, areaV', areaV]
    rw [onD'] at splitV'
    rw [onD] at splitV
    rw [same] at splitV'
    linarith

end Competitor

section Closing

/-- **Composition check with the closing step.** The output of `fold_rounding_competitor` is
verbatim the `rounding` input of `barrier_small_scale_rounding_contradiction`, so a globally
Lipschitz F6 Morrey disk admits no Lipschitz competitor of this fold form. -/
theorem fold_rounding_barrier_contradiction {S Ω : Set 𝔼} {x₀ : 𝔼} {R c : ℝ} {δ : 𝔼 → ℝ}
    (h : IsTubeRegionBarrier S Ω x₀ R c δ) {γU : freeLoop h.positive}
    {q : C(closedDisk, h.positive)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
      h.positive h.mem_positive) γU q) {K : ℝ≥0}
    (huLip : ∀ z z', riemannianEDistOf (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼))
      h.smooth h.positive h.mem_positive) (q z) (q z') ≤ (K : ℝ≥0∞) * edist z z')
    {b : ℂ} {r : ℝ} (hbr : ‖b‖ + r < 1)
    (core : ∀ z ∈ closedBall b r, δ ((diskExtension q z : h.positive) : 𝔼) = 1)
    {v : ℂ → h.positive} {L₀ : ℝ≥0}
    (hvL : ∀ z ∈ closedBall b r, ∀ z' ∈ closedBall b r,
      riemannianEDistOf (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
        h.positive h.mem_positive) (v z) (v z') ≤ (L₀ : ℝ≥0∞) * edist z z')
    (heq : ∀ z ∈ sphere b r, v z = diskExtension q z)
    (image : ∀ z ∈ closedBall b r, ∃ w ∈ closedBall b r, v z = diskExtension q w)
    (sameArea : riemannianArea ((euclideanMetric (E := 𝔼)).restrictOpen h.positive) v
      (closedBall b r) = riemannianArea ((euclideanMetric (E := 𝔼)).restrictOpen h.positive)
        (diskExtension q) (closedBall b r))
    {p : ℂ} {ρ₀ : ℝ} (inside : closedBall p ρ₀ ⊆ ball b r) {ψ φ : ℂ → ℂ} {Kψ : ℝ≥0}
    (chart : LipschitzWith Kψ ψ ∧ LipschitzWith Kψ φ ∧ ψ p = 0 ∧
      (∀ z ∈ closedBall p ρ₀, φ (ψ z) = z) ∧ ball (0 : ℂ) (ρ₀ / Kψ) ⊆ ψ '' ball p ρ₀)
    {Spos Sneg : ℂ → 𝔼} {θ₀ Λ : ℝ}
    (model : FoldModel Spos Sneg (ρ₀ / Kψ) θ₀ Λ)
    (fold : ∀ z ∈ closedBall p ρ₀, (v z : 𝔼) = foldMap Spos Sneg (ψ z)) : False := by
  obtain ⟨c₀, c₀pos, ρ₁, ρ₁pos, rounding⟩ := fold_rounding_competitor h hq hbr core hvL heq image
    sameArea inside chart model fold
  exact barrier_small_scale_rounding_contradiction h hq huLip hbr core c₀pos ρ₁pos le_rfl rounding

end Closing

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.fold_rounding_area_decrease
#print axioms TwoAxisHelicoid.FoldModel.area_decrease
#print axioms TwoAxisHelicoid.fold_rounding_competitor
#print axioms TwoAxisHelicoid.fold_rounding_barrier_contradiction
#print axioms TwoAxisHelicoid.fold_face_bound
#print axioms TwoAxisHelicoid.fold_side_bound
#print axioms TwoAxisHelicoid.fold_half_density_le
#print axioms TwoAxisHelicoid.fold_scale_area
#print axioms TwoAxisHelicoid.fold_domain_edist_le_near_core
#print axioms TwoAxisHelicoid.fold_lipschitz_of_local
#print axioms TwoAxisHelicoid.fold_area_transport
