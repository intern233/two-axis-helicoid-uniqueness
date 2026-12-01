import TwoAxisHelicoid.LocalFiniteGaussDevelopment

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology Matrix
open scoped Topology ContDiff ComplexConjugate

/-- Reversing the real parameter orientation reverses the computed
unit normal, with no change to the actual surface. -/
theorem euclideanUnitChartNormal_conj (X : ℂ → Fin 3 → ℝ) (z : ℂ) :
    euclideanUnitChartNormal (X ∘ conjCLE) z = -euclideanUnitChartNormal X (conj z) := by
  have first (v : ℂ) : fderiv ℝ (X ∘ conjCLE) z v = fderiv ℝ X (conj z) (conj v) := by
    rw [conjCLE.comp_right_fderiv (f := X) (x := z)]
    rfl
  have cross : surfaceTangentCross (X ∘ conjCLE) z = -surfaceTangentCross X (conj z) := by
    unfold surfaceTangentCross
    rw [first, first, map_one, conj_I, map_neg]
    simp only [map_neg]
  simp only [euclideanUnitChartNormal, cross, map_neg, norm_neg, smul_neg]

/-- A small variation of the actual normal admits a uniformly bounded
finite Gauss chart after choosing either orientation of the parameter disk. -/
theorem small_normal_variation_finite_chart {X : ℂ → Fin 3 → ℝ} {R : ℝ}
    (variation : ∀ z ∈ ball 0 R,
      ‖euclideanUnitChartNormal X z-euclideanUnitChartNormal X 0‖ ≤ 1/4) :
    ∃ e : ℂ ≃ₗᵢ[ℝ] ℂ, (e = LinearIsometryEquiv.refl ℝ ℂ ∨ e = conjLIE) ∧
      ∀ z ∈ ball 0 R,
        unitCrossNormal (fderiv ℝ (X ∘ e) z 1) (fderiv ℝ (X ∘ e) z I) 2 ≤ 15/16 := by
  have component (z : ℂ) (hz : z ∈ ball 0 R) :
      |(euclideanUnitChartNormal X z) 2-(euclideanUnitChartNormal X 0) 2| ≤ 1/4 := by
    have h := (PiLp.norm_apply_le (euclideanUnitChartNormal X z-euclideanUnitChartNormal X 0) 2).trans
      (variation z hz)
    exact h
  have identify (Y : ℂ → Fin 3 → ℝ) (z : ℂ) :
      (euclideanUnitChartNormal Y z) 2 = unitCrossNormal (fderiv ℝ Y z 1) (fderiv ℝ Y z I) 2 := by
    rw [euclidean_chart_normal_eq_unitCross]
    rfl
  by_cases sign : (euclideanUnitChartNormal X 0) 2 ≤ 0
  · refine ⟨LinearIsometryEquiv.refl ℝ ℂ, Or.inl rfl, ?_⟩
    intro z hz
    change unitCrossNormal (fderiv ℝ X z 1) (fderiv ℝ X z I) 2 ≤ _
    rw [← identify]
    have h := le_of_abs_le (component z hz)
    linarith
  · refine ⟨conjLIE, Or.inr rfl, ?_⟩
    intro z hz
    have hz' : conj z ∈ ball 0 R := by simpa only [mem_ball, dist_zero_right, norm_conj] using hz
    have h := neg_le_of_abs_le (component (conj z) hz')
    change unitCrossNormal (fderiv ℝ (X ∘ conjCLE) z 1) (fderiv ℝ (X ∘ conjCLE) z I) 2 ≤ _
    rw [← identify, euclideanUnitChartNormal_conj]
    change -(euclideanUnitChartNormal X (conj z)) 2 ≤ _
    linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.euclideanUnitChartNormal_conj
#print axioms TwoAxisHelicoid.small_normal_variation_finite_chart
