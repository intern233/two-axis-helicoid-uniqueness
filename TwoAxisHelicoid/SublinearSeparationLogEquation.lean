import TwoAxisHelicoid.SublinearSeparationLogFlux

/-!
# The separation equation of a multivalued minimal graph in log-polar coordinates

For two log-polar minimal graphs `u₁, u₂` (each solving
`div_z (∇_z u / W) = 0`, `SublinearSepLogMinimal`), the difference of the area
fluxes is a matrix times the gradient difference,
`∇u₂ / W₂ - ∇u₁ / W₁ = M (∇u₂ - ∇u₁)`, with the explicit coefficient
`M = minimalGraphDifferenceCoefficient` evaluated at the Cartesian slopes
`e^{-Re z} ∇_z uᵢ` (`sublinearSepLogCoefficient`,
`sublinear_sep_log_flux_difference`). Hence `w = u₂ - u₁` is a weak solution of
`div_z (M ∇_z w) = 0` without lower-order terms
(`sublinear_sep_log_difference_weak`), and for Cartesian slopes at most `1/2`
the coefficient is continuous, uniformly elliptic with `λ = 1/2` and bounded by
`Λ = 2` (`sublinear_sep_log_coefficient_coercive`, `_bounded`,
`_continuousOn`).

The separation of a multivalued graph, `w z = u (z + 2πi) - u z`, is the case
`u₁ = u`, `u₂ = u (· + 2πi)`; rotations `z ↦ z + c` with `Re c = 0` preserve
the log-polar equation (`sublinear_sep_log_minimal_translate`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter MeasureTheory Metric Topology Complex
open scoped ContDiff Topology Matrix

/-- The separation coefficient in log-polar coordinates. -/
def sublinearSepLogCoefficient (u₁ u₂ : ℂ → ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  minimalGraphDifferenceCoefficient (Real.exp (-z.re) * fderiv ℝ u₁ z 1)
    (Real.exp (-z.re) * fderiv ℝ u₁ z I) (Real.exp (-z.re) * fderiv ℝ u₂ z 1)
    (Real.exp (-z.re) * fderiv ℝ u₂ z I)

/-- The flux difference is the coefficient times the gradient difference. -/
theorem sublinear_sep_log_flux_difference (u₁ u₂ : ℂ → ℝ) (z : ℂ) :
    sublinearSepLogCoefficient u₁ u₂ z *ᵥ
        ![fderiv ℝ u₂ z 1 - fderiv ℝ u₁ z 1, fderiv ℝ u₂ z I - fderiv ℝ u₁ z I] =
      ![sublinearSepLogFluxX u₂ z - sublinearSepLogFluxX u₁ z,
        sublinearSepLogFluxY u₂ z - sublinearSepLogFluxY u₁ z] := by
  have he : Real.exp (-z.re) ≠ 0 := (Real.exp_pos _).ne'
  have key := minimalGraph_flux_difference (Real.exp (-z.re) * fderiv ℝ u₁ z 1)
    (Real.exp (-z.re) * fderiv ℝ u₁ z I) (Real.exp (-z.re) * fderiv ℝ u₂ z 1)
    (Real.exp (-z.re) * fderiv ℝ u₂ z I)
  have k0 := congrFun key 0
  have k1 := congrFun key 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at k0 k1
  ext i
  fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, sublinearSepLogCoefficient, sublinearSepLogFluxX,
      sublinearSepLogWeight, Fin.zero_eta]
    apply mul_left_cancel₀ he
    linear_combination k0
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, sublinearSepLogCoefficient, sublinearSepLogFluxY,
      sublinearSepLogWeight, Fin.mk_one]
    apply mul_left_cancel₀ he
    linear_combination k1

theorem sublinear_sep_exp_neg_re_contDiff : ContDiff ℝ ∞ (fun y : ℂ => Real.exp (-y.re)) :=
  Real.contDiff_exp.comp reCLM.contDiff.neg

/-- The log-polar flux is `C¹` where the graph is `C²`. -/
theorem sublinear_sep_log_flux_contDiffAt {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    ContDiffAt ℝ 1 (sublinearSepLogFluxX u) z ∧ ContDiffAt ℝ 1 (sublinearSepLogFluxY u) z := by
  have hp := graphSlope_smooth hu 1
  have hq := graphSlope_smooth hu I
  have he : ContDiffAt ℝ 1 (fun y : ℂ => Real.exp (-y.re)) z :=
    (sublinear_sep_exp_neg_re_contDiff.of_le (by simp)).contDiffAt
  have hW : ContDiffAt ℝ 1 (sublinearSepLogWeight u) z :=
    ((contDiffAt_const.add ((he.mul hp).pow 2)).add ((he.mul hq).pow 2)).sqrt
      (ne_of_gt (by positivity))
  exact ⟨hp.div hW (graphAreaWeight_pos _ _).ne', hq.div hW (graphAreaWeight_pos _ _).ne'⟩

/-- **The separation equation in log-polar coordinates.** For two classical
log-polar minimal graphs on an open set, `w = u₂ - u₁` solves
`div_z (M ∇_z w) = 0` weakly with `M = sublinearSepLogCoefficient u₁ u₂`. -/
theorem sublinear_sep_log_difference_weak {u₁ u₂ : ℂ → ℝ} {U : Set ℂ} (openU : IsOpen U)
    (smooth₁ : ∀ z ∈ U, ContDiffAt ℝ 2 u₁ z) (smooth₂ : ∀ z ∈ U, ContDiffAt ℝ 2 u₂ z)
    (minimal₁ : ∀ z ∈ U, SublinearSepLogMinimal u₁ z)
    (minimal₂ : ∀ z ∈ U, SublinearSepLogMinimal u₂ z) :
    IsPlanarDivergenceWeakSolution (sublinearSepLogCoefficient u₁ u₂)
      (fun z => u₂ z - u₁ z) U := by
  intro φ hφ compact support
  have hG₀ : ContDiffOn ℝ 1
      (fun z => sublinearSepLogFluxX u₂ z - sublinearSepLogFluxX u₁ z) U :=
    fun z hz => ((sublinear_sep_log_flux_contDiffAt (smooth₂ z hz)).1.sub
      (sublinear_sep_log_flux_contDiffAt (smooth₁ z hz)).1).contDiffWithinAt
  have hG₁ : ContDiffOn ℝ 1
      (fun z => sublinearSepLogFluxY u₂ z - sublinearSepLogFluxY u₁ z) U :=
    fun z hz => ((sublinear_sep_log_flux_contDiffAt (smooth₂ z hz)).2.sub
      (sublinear_sep_log_flux_contDiffAt (smooth₁ z hz)).2).contDiffWithinAt
  have divergence : ∀ z ∈ U,
      fderiv ℝ (fun z => sublinearSepLogFluxX u₂ z - sublinearSepLogFluxX u₁ z) z 1 +
        fderiv ℝ (fun z => sublinearSepLogFluxY u₂ z - sublinearSepLogFluxY u₁ z) z I = 0 := by
    intro z hz
    obtain ⟨hX₁, hY₁⟩ := sublinear_sep_log_flux_contDiffAt (smooth₁ z hz)
    obtain ⟨hX₂, hY₂⟩ := sublinear_sep_log_flux_contDiffAt (smooth₂ z hz)
    rw [fderiv_fun_sub (hX₂.differentiableAt one_ne_zero) (hX₁.differentiableAt one_ne_zero),
      fderiv_fun_sub (hY₂.differentiableAt one_ne_zero) (hY₁.differentiableAt one_ne_zero)]
    have h₁ : fderiv ℝ (sublinearSepLogFluxX u₁) z 1 +
        fderiv ℝ (sublinearSepLogFluxY u₁) z I = 0 := minimal₁ z hz
    have h₂ : fderiv ℝ (sublinearSepLogFluxX u₂) z 1 +
        fderiv ℝ (sublinearSepLogFluxY u₂) z I = 0 := minimal₂ z hz
    simp only [_root_.sub_apply]
    linarith
  refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans
    (planar_weak_of_classical_divergence openU hG₀ hG₁ divergence hφ compact support)
  by_cases hz : z ∈ U
  · have hd₁ := (smooth₁ z hz).differentiableAt two_ne_zero
    have hd₂ := (smooth₂ z hz).differentiableAt two_ne_zero
    have grad : planarLiftGradient (fun z => u₂ z - u₁ z) z =
        ![fderiv ℝ u₂ z 1 - fderiv ℝ u₁ z 1, fderiv ℝ u₂ z I - fderiv ℝ u₁ z I] := by
      simp only [planarLiftGradient, fderiv_fun_sub hd₂ hd₁, _root_.sub_apply]
    rw [grad, sublinear_sep_log_flux_difference]
    simp [dotProduct, Fin.sum_univ_two, planarLiftGradient]
  · have h0 : fderiv ℝ φ z = 0 := by
      by_contra hne
      exact hz (support (support_fderiv_subset ℝ hne))
    simp [planarLiftGradient, h0]

/-- Cartesian slope at most `1/2`: `|∇_z u|² ≤ e^{2 Re z} / 4` gives
`|e^{-Re z} ∇_z u|² ≤ 1/4`. -/
theorem sublinear_sep_log_slope_small {u : ℂ → ℝ} {z : ℂ}
    (gradient : fderiv ℝ u z 1 ^ 2 + fderiv ℝ u z I ^ 2 ≤ Real.exp (2 * z.re) / 4) :
    (Real.exp (-z.re) * fderiv ℝ u z 1) ^ 2 + (Real.exp (-z.re) * fderiv ℝ u z I) ^ 2 ≤
      1 / 4 := by
  have he := sublinear_sep_exp_neg_sq z.re
  calc (Real.exp (-z.re) * fderiv ℝ u z 1) ^ 2 + (Real.exp (-z.re) * fderiv ℝ u z I) ^ 2
      = Real.exp (-z.re) ^ 2 * (fderiv ℝ u z 1 ^ 2 + fderiv ℝ u z I ^ 2) := by ring
    _ ≤ Real.exp (-z.re) ^ 2 * (Real.exp (2 * z.re) / 4) :=
        mul_le_mul_of_nonneg_left gradient (sq_nonneg _)
    _ = 1 / 4 := by rw [mul_div_assoc', he]

/-- Uniform ellipticity `λ = 1/2` for Cartesian slopes at most `1/2`. -/
theorem sublinear_sep_log_coefficient_coercive {u₁ u₂ : ℂ → ℝ} {z : ℂ}
    (gradient₁ : fderiv ℝ u₁ z 1 ^ 2 + fderiv ℝ u₁ z I ^ 2 ≤ Real.exp (2 * z.re) / 4)
    (gradient₂ : fderiv ℝ u₂ z 1 ^ 2 + fderiv ℝ u₂ z I ^ 2 ≤ Real.exp (2 * z.re) / 4)
    (ξ : Fin 2 → ℝ) :
    1 / 2 * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ (sublinearSepLogCoefficient u₁ u₂ z *ᵥ ξ) ⬝ᵥ ξ :=
  minimalGraphDifferenceCoefficient_coercive (sublinear_sep_log_slope_small gradient₁)
    (sublinear_sep_log_slope_small gradient₂) ξ

/-- Entries bounded by `Λ = 2` for Cartesian slopes at most `1/2`. -/
theorem sublinear_sep_log_coefficient_bounded {u₁ u₂ : ℂ → ℝ} {z : ℂ}
    (gradient₁ : fderiv ℝ u₁ z 1 ^ 2 + fderiv ℝ u₁ z I ^ 2 ≤ Real.exp (2 * z.re) / 4)
    (gradient₂ : fderiv ℝ u₂ z 1 ^ 2 + fderiv ℝ u₂ z I ^ 2 ≤ Real.exp (2 * z.re) / 4)
    (i j : Fin 2) : |sublinearSepLogCoefficient u₁ u₂ z i j| ≤ 2 :=
  minimalGraphDifferenceCoefficient_bounded (sublinear_sep_log_slope_small gradient₁)
    (sublinear_sep_log_slope_small gradient₂) i j

/-- The coefficient is continuous where both graphs are `C²`. -/
theorem sublinear_sep_log_coefficient_continuousOn {u₁ u₂ : ℂ → ℝ} {U : Set ℂ}
    (smooth₁ : ∀ z ∈ U, ContDiffAt ℝ 2 u₁ z) (smooth₂ : ∀ z ∈ U, ContDiffAt ℝ 2 u₂ z)
    (i j : Fin 2) : ContinuousOn (fun z => sublinearSepLogCoefficient u₁ u₂ z i j) U := by
  have he : Continuous (fun y : ℂ => Real.exp (-y.re)) :=
    sublinear_sep_exp_neg_re_contDiff.continuous
  have slope (u : ℂ → ℝ) (hu : ∀ z ∈ U, ContDiffAt ℝ 2 u z) (d : ℂ) :
      ContinuousOn (fun z => Real.exp (-z.re) * fderiv ℝ u z d) U := fun z hz =>
    (he.continuousAt.mul ((graphSlope_smooth (hu z hz) d).continuousAt)).continuousWithinAt
  have P₁ := slope u₁ smooth₁ 1
  have Q₁ := slope u₁ smooth₁ I
  have P₂ := slope u₂ smooth₂ 1
  have Q₂ := slope u₂ smooth₂ I
  have hW (p q : ℂ → ℝ) (hp : ContinuousOn p U) (hq : ContinuousOn q U) :
      ContinuousOn (fun z => graphAreaWeight (p z) (q z)) U :=
    ((continuousOn_const.add (hp.pow 2)).add (hq.pow 2)).sqrt
  have hD : ContinuousOn (fun z => minimalGraphDifferenceDenominator
      (Real.exp (-z.re) * fderiv ℝ u₁ z 1) (Real.exp (-z.re) * fderiv ℝ u₁ z I)
      (Real.exp (-z.re) * fderiv ℝ u₂ z 1) (Real.exp (-z.re) * fderiv ℝ u₂ z I)) U :=
    ((hW _ _ P₁ Q₁).mul (hW _ _ P₂ Q₂)).mul ((hW _ _ P₁ Q₁).add (hW _ _ P₂ Q₂))
  have hD0 : ∀ z ∈ U, minimalGraphDifferenceDenominator
      (Real.exp (-z.re) * fderiv ℝ u₁ z 1) (Real.exp (-z.re) * fderiv ℝ u₁ z I)
      (Real.exp (-z.re) * fderiv ℝ u₂ z 1) (Real.exp (-z.re) * fderiv ℝ u₂ z I) ≠ 0 :=
    fun z _ => ne_of_gt (lt_of_lt_of_le two_pos (minimalGraphDifferenceDenominator_ge_two _ _ _ _))
  have hW0 : ∀ z ∈ U, graphAreaWeight (Real.exp (-z.re) * fderiv ℝ u₂ z 1)
      (Real.exp (-z.re) * fderiv ℝ u₂ z I) ≠ 0 := fun z _ => (graphAreaWeight_pos _ _).ne'
  fin_cases i <;> fin_cases j
  · exact (continuousOn_const.div (hW _ _ P₂ Q₂) hW0).sub ((P₁.mul (P₁.add P₂)).div hD hD0)
  · exact ((P₁.mul (Q₁.add Q₂)).div hD hD0).neg
  · exact ((Q₁.mul (P₁.add P₂)).div hD hD0).neg
  · exact (continuousOn_const.div (hW _ _ P₂ Q₂) hW0).sub ((Q₁.mul (Q₁.add Q₂)).div hD hD0)

/-- Rotations `z ↦ z + c` with `Re c = 0` preserve the log-polar flux. -/
theorem sublinear_sep_log_flux_translate (u : ℂ → ℝ) {c : ℂ} (hc : c.re = 0) :
    sublinearSepLogFluxX (fun y => u (y + c)) = (fun y => sublinearSepLogFluxX u (y + c)) ∧
      sublinearSepLogFluxY (fun y => u (y + c)) = (fun y => sublinearSepLogFluxY u (y + c)) := by
  have hre : ∀ y : ℂ, (y + c).re = y.re := fun y => by rw [add_re, hc, add_zero]
  constructor <;> funext y <;>
    simp only [sublinearSepLogFluxX, sublinearSepLogFluxY, sublinearSepLogWeight,
      fderiv_comp_add_right, hre]

/-- Rotations `z ↦ z + c` with `Re c = 0` preserve the log-polar equation. -/
theorem sublinear_sep_log_minimal_translate {u : ℂ → ℝ} {c z : ℂ} (hc : c.re = 0)
    (minimal : SublinearSepLogMinimal u (z + c)) :
    SublinearSepLogMinimal (fun y => u (y + c)) z := by
  obtain ⟨hX, hY⟩ := sublinear_sep_log_flux_translate u hc
  unfold SublinearSepLogMinimal at minimal ⊢
  rw [hX, hY, fderiv_comp_add_right, fderiv_comp_add_right]
  exact minimal

theorem sublinear_sep_step_re : logarithmicGraphStep.re = 0 := by
  simp [logarithmicGraphStep]

/-- **The separation of a multivalued minimal graph.** If `u` is `C²` and
solves the log-polar minimal graph equation at `z` and at `z + 2πi` for every
`z ∈ U`, the separation `w z = u (z + 2πi) - u z` is a weak solution of
`div_z (M ∇_z w) = 0` on `U` with `M = sublinearSepLogCoefficient u (u (· + 2πi))`. -/
theorem sublinear_sep_log_separation_weak {u : ℂ → ℝ} {U : Set ℂ} (openU : IsOpen U)
    (smooth : ∀ z ∈ U, ContDiffAt ℝ 2 u z ∧ ContDiffAt ℝ 2 u (z + logarithmicGraphStep))
    (minimal : ∀ z ∈ U,
      SublinearSepLogMinimal u z ∧ SublinearSepLogMinimal u (z + logarithmicGraphStep)) :
    IsPlanarDivergenceWeakSolution
      (sublinearSepLogCoefficient u (fun y => u (y + logarithmicGraphStep)))
      (fun z => u (z + logarithmicGraphStep) - u z) U := by
  have shifted : ∀ z ∈ U, ContDiffAt ℝ 2 (fun y => u (y + logarithmicGraphStep)) z :=
    fun z hz => (smooth z hz).2.comp z (contDiffAt_id.add contDiffAt_const)
  exact sublinear_sep_log_difference_weak openU (fun z hz => (smooth z hz).1) shifted
    (fun z hz => (minimal z hz).1)
    (fun z hz => sublinear_sep_log_minimal_translate sublinear_sep_step_re (minimal z hz).2)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.sublinear_sep_log_flux_difference
#print axioms TwoAxisHelicoid.sublinear_sep_log_difference_weak
#print axioms TwoAxisHelicoid.sublinear_sep_log_coefficient_coercive
#print axioms TwoAxisHelicoid.sublinear_sep_log_coefficient_bounded
#print axioms TwoAxisHelicoid.sublinear_sep_log_coefficient_continuousOn
#print axioms TwoAxisHelicoid.sublinear_sep_log_separation_weak
