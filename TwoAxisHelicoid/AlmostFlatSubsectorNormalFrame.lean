import TwoAxisHelicoid.AlmostFlatSubsectorNormalOscillation

/-!
# CM I §II.1, step T8 (A7): the projected conormal turns with the level curvature

Fix an oriented orthonormal frame `u₁, u₂, ν = u₁ × u₂` of `ℝ³` and project to the plane of
`u₁, u₂`: `Π x = (x · u₁) + (x · u₂) i` (`almostFlatNormalProjection`). If the unit normal of a
Fermi-parametrized minimal strip is `δ`-close to `ν` at `z` (`δ ≤ 1/2`), then at `z`
* the projected conormal `P = Π X_t` has `1 - δ² ≤ |P|² ≤ 1`;
* the projection is orientation preserving: `Im (P̄ · Π X_s) > 0`;
* the projected conormal turns at least at the rate of the level geodesic curvature:
  `Im (Π X_ts / P) ≥ ∂_t J (1 - 2δ) - 2δ κ J` (`almost_flat_fermi_projection_turning`).

The proof is frame algebra (`almost_flat_normal_vector_turning`). With `C = X_t × X_s`,
`M̃ = X_ts · C` and `w = (X_t × C) · ν`, the Gram identity gives the scalar identity
`J² Im(P̄ Π X_ts) = M̃ w + J ∂_tJ (C · ν)`, and the estimates `|M̃| ≤ κ J²`
(`almost_flat_normal_scale_sq`), `|w| ≤ J δ`, `C · ν ≥ J (1 - δ²/2)` and `(X_t · ν)² ≤ δ²`
finish it (`almost_flat_normal_turning_algebra`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Matrix
open scoped ContDiff Topology

/-- The projection `x ↦ (x · u₁) + (x · u₂) i`, as a linear map. -/
def almostFlatNormalProjectionLinear (u₁ u₂ : Fin 3 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] ℂ where
  toFun x := ((x ⬝ᵥ u₁ : ℝ) : ℂ) + ((x ⬝ᵥ u₂ : ℝ) : ℂ) * I
  map_add' x y := by
    simp only [add_dotProduct]
    push_cast
    ring
  map_smul' c x := by
    simp only [smul_dotProduct, smul_eq_mul, RingHom.id_apply, Complex.real_smul]
    push_cast
    ring

/-- The projection `x ↦ (x · u₁) + (x · u₂) i` to the plane of `u₁, u₂`. -/
def almostFlatNormalProjection (u₁ u₂ : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (almostFlatNormalProjectionLinear u₁ u₂)

theorem almost_flat_normal_projection_apply (u₁ u₂ x : Fin 3 → ℝ) :
    almostFlatNormalProjection u₁ u₂ x = ((x ⬝ᵥ u₁ : ℝ) : ℂ) + ((x ⬝ᵥ u₂ : ℝ) : ℂ) * I := by
  simp only [almostFlatNormalProjection, LinearMap.coe_toContinuousLinearMap']
  rfl

theorem almost_flat_normal_projection_re (u₁ u₂ x : Fin 3 → ℝ) :
    (almostFlatNormalProjection u₁ u₂ x).re = x ⬝ᵥ u₁ := by
  simp [almost_flat_normal_projection_apply]

theorem almost_flat_normal_projection_im (u₁ u₂ x : Fin 3 → ℝ) :
    (almostFlatNormalProjection u₁ u₂ x).im = x ⬝ᵥ u₂ := by
  simp [almost_flat_normal_projection_apply]

/-- Parseval and the normal component of a cross product in an oriented orthonormal frame
`u₁, u₂, ν = u₁ × u₂`. -/
theorem almost_flat_normal_frame_algebra {u₁ u₂ : Fin 3 → ℝ} (h₁ : u₁ ⬝ᵥ u₁ = 1)
    (h₂ : u₂ ⬝ᵥ u₂ = 1) (h₁₂ : u₁ ⬝ᵥ u₂ = 0) :
    (u₁ ⨯₃ u₂) ⬝ᵥ (u₁ ⨯₃ u₂) = 1 ∧
    (∀ x y : Fin 3 → ℝ, x ⬝ᵥ y = (x ⬝ᵥ u₁) * (y ⬝ᵥ u₁) + (x ⬝ᵥ u₂) * (y ⬝ᵥ u₂) +
      (x ⬝ᵥ (u₁ ⨯₃ u₂)) * (y ⬝ᵥ (u₁ ⨯₃ u₂))) ∧
    (∀ x y : Fin 3 → ℝ,
      (x ⨯₃ y) ⬝ᵥ (u₁ ⨯₃ u₂) = (x ⬝ᵥ u₁) * (y ⬝ᵥ u₂) - (x ⬝ᵥ u₂) * (y ⬝ᵥ u₁)) := by
  have νν : (u₁ ⨯₃ u₂) ⬝ᵥ (u₁ ⨯₃ u₂) = 1 := by
    rw [cross_dot_cross, h₁, h₂, h₁₂, dotProduct_comm u₂ u₁, h₁₂]
    ring
  refine ⟨νν, ?_, ?_⟩
  · intro x y
    have g := almost_flat_gram_identity u₁ u₂ x y
    rw [νν, h₁, h₂, h₁₂] at g
    linear_combination g
  · intro x y
    rw [cross_dot_cross]

/-- Cauchy–Schwarz for the dot product. -/
theorem almost_flat_normal_dot_sq_le (x y : Fin 3 → ℝ) : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  have h := real_inner_mul_inner_self_le (coordinateToEuclidean x) (coordinateToEuclidean y)
  simp only [almost_flat_normal_inner_dot] at h
  rw [sq]
  exact h

/-- The projection is `1`-Lipschitz: `‖Π x‖ ≤ ‖x‖`. -/
theorem almost_flat_normal_projection_norm_le {u₁ u₂ : Fin 3 → ℝ} (h₁ : u₁ ⬝ᵥ u₁ = 1)
    (h₂ : u₂ ⬝ᵥ u₂ = 1) (h₁₂ : u₁ ⬝ᵥ u₂ = 0) (x : Fin 3 → ℝ) :
    ‖almostFlatNormalProjection u₁ u₂ x‖ ≤ ‖coordinateToEuclidean x‖ := by
  obtain ⟨-, parseval, -⟩ := almost_flat_normal_frame_algebra h₁ h₂ h₁₂
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [almost_flat_normal_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    almost_flat_normal_projection_re, almost_flat_normal_projection_im, parseval x x]
  nlinarith [sq_nonneg (x ⬝ᵥ (u₁ ⨯₃ u₂))]

/-- The Euclidean unit normal of a Fermi strip is `C / J`. -/
theorem almost_flat_normal_euclidean {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ} {L R : ℝ}
    (fermi : AlmostFlatFermiSurface X J W L R) {z : ℂ} (hz : z ∈ W) :
    euclideanUnitChartNormal X z =
      coordinateToEuclidean ((J z)⁻¹ • (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I)) := by
  have CC := almost_flat_normal_cross_sq fermi hz
  have Jpos := fermi.positiveJ z
  have normC : ‖coordinateToEuclidean (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I)‖ = J z := by
    have h := almost_flat_normal_norm_sq (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I)
    rw [CC] at h
    exact (sq_eq_sq₀ (norm_nonneg _) Jpos.le).mp h
  simp only [euclideanUnitChartNormal, surfaceTangentCross]
  rw [normC, map_smul]

/-- The scalar core of the turning estimate. -/
theorem almost_flat_normal_turning_algebra {j p κ δ m w c a num N2 : ℝ}
    (hj : 0 < j) (hp : 0 ≤ p) (hκ : 0 ≤ κ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2)
    (hm : m ^ 2 ≤ κ ^ 2 * j ^ 4) (hw : w ^ 2 ≤ j ^ 2 * δ ^ 2)
    (hc : j * (1 - δ ^ 2 / 2) ≤ c) (hN : N2 = 1 - a ^ 2) (ha : a ^ 2 ≤ δ ^ 2)
    (hnum : j ^ 2 * num = m * w + j * p * c) :
    p * (1 - 2 * δ) - 2 * δ * (κ * j) ≤ num / N2 := by
  have j2 : 0 < j ^ 2 := by positivity
  have δsq : δ ^ 2 ≤ 1 / 4 := by nlinarith
  have N2low : 3 / 4 ≤ N2 := by rw [hN]; linarith
  have N2high : N2 ≤ 1 := by rw [hN]; nlinarith [sq_nonneg a]
  -- `|m w| ≤ κ j³ δ`
  have product : (m * w) ^ 2 ≤ (κ * j ^ 3 * δ) ^ 2 := by
    have h := mul_le_mul hm hw (sq_nonneg w) (by positivity)
    calc (m * w) ^ 2 = m ^ 2 * w ^ 2 := by ring
      _ ≤ κ ^ 2 * j ^ 4 * (j ^ 2 * δ ^ 2) := h
      _ = (κ * j ^ 3 * δ) ^ 2 := by ring
  have absBound : |m * w| ≤ κ * j ^ 3 * δ :=
    (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rw [sq_abs]; exact product)
  have mwLow : -(κ * j ^ 3 * δ) ≤ m * w := (neg_le_neg absBound).trans (neg_abs_le _)
  have pcLow : j * p * (j * (1 - δ ^ 2 / 2)) ≤ j * p * c :=
    mul_le_mul_of_nonneg_left hc (by positivity)
  have numLow : p * (1 - δ ^ 2 / 2) - κ * j * δ ≤ num := by
    have : j ^ 2 * (p * (1 - δ ^ 2 / 2) - κ * j * δ) ≤ j ^ 2 * num := by
      rw [hnum]
      nlinarith
    exact le_of_mul_le_mul_left this j2
  rw [le_div_iff₀ (by linarith)]
  have t1 : p * (1 - 2 * δ) * N2 ≤ p * (1 - 2 * δ) :=
    mul_le_of_le_one_right (mul_nonneg hp (by linarith)) N2high
  have t2 : 2 * δ * (κ * j) * (3 / 4) ≤ 2 * δ * (κ * j) * N2 :=
    mul_le_mul_of_nonneg_left N2low (by positivity)
  have t3 : p * (1 - 2 * δ) ≤ p * (1 - δ ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hp
  nlinarith [mul_nonneg hδ (mul_nonneg hκ hj.le)]

/-- **The projected conormal, vector form.** For an orthonormal pair `A = X_t`, `B = X_s / j`
scaled by `j`, an acceleration `S = X_ts` with `S · A = 0`, `S · B = j p` and `(S · C)² ≤ κ² j⁴`
(`C = A × B`), and a unit normal `C / j` that is `δ`-close to `ν = u₁ × u₂`, the projected
conormal satisfies `1 - δ² ≤ |Π A|² ≤ 1`, the projection preserves orientation, and
`Im (Π S / Π A) ≥ p (1 - 2δ) - 2δ κ j`. -/
theorem almost_flat_normal_vector_turning {A B S u₁ u₂ : Fin 3 → ℝ} {j p κ δ : ℝ}
    (h₁ : u₁ ⬝ᵥ u₁ = 1) (h₂ : u₂ ⬝ᵥ u₂ = 1) (h₁₂ : u₁ ⬝ᵥ u₂ = 0)
    (hj : 0 < j) (hp : 0 ≤ p) (hκ : 0 ≤ κ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2)
    (dAA : A ⬝ᵥ A = 1) (dAB : A ⬝ᵥ B = 0) (dBB : B ⬝ᵥ B = j ^ 2)
    (tsA : S ⬝ᵥ A = 0) (tsB : S ⬝ᵥ B = j * p)
    (scale : (S ⬝ᵥ (A ⨯₃ B)) ^ 2 ≤ κ ^ 2 * j ^ 4)
    (close : (j⁻¹ • (A ⨯₃ B) - u₁ ⨯₃ u₂) ⬝ᵥ (j⁻¹ • (A ⨯₃ B) - u₁ ⨯₃ u₂) ≤ δ ^ 2) :
    1 - δ ^ 2 ≤ (A ⬝ᵥ u₁) * (A ⬝ᵥ u₁) + (A ⬝ᵥ u₂) * (A ⬝ᵥ u₂) ∧
      (A ⬝ᵥ u₁) * (A ⬝ᵥ u₁) + (A ⬝ᵥ u₂) * (A ⬝ᵥ u₂) ≤ 1 ∧
      0 < (A ⬝ᵥ u₁) * (B ⬝ᵥ u₂) - (A ⬝ᵥ u₂) * (B ⬝ᵥ u₁) ∧
      p * (1 - 2 * δ) - 2 * δ * (κ * j) ≤
        ((S ⬝ᵥ u₂) * (A ⬝ᵥ u₁) - (S ⬝ᵥ u₁) * (A ⬝ᵥ u₂)) /
          ((A ⬝ᵥ u₁) * (A ⬝ᵥ u₁) + (A ⬝ᵥ u₂) * (A ⬝ᵥ u₂)) := by
  obtain ⟨νν, parseval, crossν⟩ := almost_flat_normal_frame_algebra h₁ h₂ h₁₂
  have CC : (A ⨯₃ B) ⬝ᵥ (A ⨯₃ B) = j ^ 2 := by
    rw [cross_dot_cross, dAA, dBB, dAB, dotProduct_comm B A, dAB]
    ring
  have AC : A ⬝ᵥ (A ⨯₃ B) = 0 := dot_self_cross _ _
  have jne : j ≠ 0 := hj.ne'
  -- `C · ν ≥ j (1 - δ²/2)`
  have ddExpand : (j⁻¹ • (A ⨯₃ B) - u₁ ⨯₃ u₂) ⬝ᵥ (j⁻¹ • (A ⨯₃ B) - u₁ ⨯₃ u₂) =
      2 - 2 * j⁻¹ * ((A ⨯₃ B) ⬝ᵥ (u₁ ⨯₃ u₂)) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, CC,
      νν, dotProduct_comm (u₁ ⨯₃ u₂) (A ⨯₃ B)]
    field_simp
    ring
  have cLow : j * (1 - δ ^ 2 / 2) ≤ (A ⨯₃ B) ⬝ᵥ (u₁ ⨯₃ u₂) := by
    rw [ddExpand] at close
    have scaled := mul_le_mul_of_nonneg_left close hj.le
    have cancel : j * (2 - 2 * j⁻¹ * ((A ⨯₃ B) ⬝ᵥ (u₁ ⨯₃ u₂))) =
        2 * j - 2 * ((A ⨯₃ B) ⬝ᵥ (u₁ ⨯₃ u₂)) := by
      field_simp
    rw [cancel] at scaled
    linarith
  -- `(A · ν)² ≤ δ²`
  have aBound : (A ⬝ᵥ (u₁ ⨯₃ u₂)) ^ 2 ≤ δ ^ 2 := by
    have cs := almost_flat_normal_dot_sq_le A (j⁻¹ • (A ⨯₃ B) - u₁ ⨯₃ u₂)
    have hAd : A ⬝ᵥ (j⁻¹ • (A ⨯₃ B) - u₁ ⨯₃ u₂) = -(A ⬝ᵥ (u₁ ⨯₃ u₂)) := by
      rw [dotProduct_sub, dotProduct_smul, AC, smul_zero, zero_sub]
    rw [hAd, neg_sq, dAA, one_mul] at cs
    exact cs.trans close
  -- `w = (A × C) · ν` has `w² ≤ j² δ²`
  have wBound : ((A ⨯₃ (A ⨯₃ B)) ⬝ᵥ (u₁ ⨯₃ u₂)) ^ 2 ≤ j ^ 2 * δ ^ 2 := by
    have cs := almost_flat_normal_dot_sq_le (A ⨯₃ (A ⨯₃ B)) (j⁻¹ • (A ⨯₃ B) - u₁ ⨯₃ u₂)
    have selfC : (A ⨯₃ (A ⨯₃ B)) ⬝ᵥ (A ⨯₃ B) = 0 := by
      rw [dotProduct_comm]
      exact dot_cross_self _ _
    have sqAC : (A ⨯₃ (A ⨯₃ B)) ⬝ᵥ (A ⨯₃ (A ⨯₃ B)) = j ^ 2 := by
      rw [cross_dot_cross, dAA, CC, AC]
      ring
    have hwd : (A ⨯₃ (A ⨯₃ B)) ⬝ᵥ (j⁻¹ • (A ⨯₃ B) - u₁ ⨯₃ u₂) =
        -((A ⨯₃ (A ⨯₃ B)) ⬝ᵥ (u₁ ⨯₃ u₂)) := by
      rw [dotProduct_sub, dotProduct_smul, selfC, smul_zero, zero_sub]
    rw [hwd, neg_sq, sqAC] at cs
    exact cs.trans (mul_le_mul_of_nonneg_left close (sq_nonneg _))
  -- the Gram identity for `S · u`
  have gram (u : Fin 3 → ℝ) :
      j ^ 2 * (S ⬝ᵥ u) = (S ⬝ᵥ (A ⨯₃ B)) * ((A ⨯₃ B) ⬝ᵥ u) + j * p * (B ⬝ᵥ u) := by
    have g := almost_flat_gram_identity A B S u
    rw [CC, dAA, dBB, dAB, tsA, tsB, dotProduct_comm u (A ⨯₃ B), dotProduct_comm u B] at g
    linear_combination g
  have g₁ := gram u₁
  have g₂ := gram u₂
  have wForm := crossν A (A ⨯₃ B)
  have cForm := crossν A B
  have aParseval := parseval A A
  rw [dAA] at aParseval
  have numId : j ^ 2 * ((S ⬝ᵥ u₂) * (A ⬝ᵥ u₁) - (S ⬝ᵥ u₁) * (A ⬝ᵥ u₂)) =
      (S ⬝ᵥ (A ⨯₃ B)) * ((A ⨯₃ (A ⨯₃ B)) ⬝ᵥ (u₁ ⨯₃ u₂)) +
        j * p * ((A ⨯₃ B) ⬝ᵥ (u₁ ⨯₃ u₂)) := by
    rw [wForm, cForm]
    linear_combination (A ⬝ᵥ u₁) * g₂ - (A ⬝ᵥ u₂) * g₁
  have N2 : (A ⬝ᵥ u₁) * (A ⬝ᵥ u₁) + (A ⬝ᵥ u₂) * (A ⬝ᵥ u₂) = 1 - (A ⬝ᵥ (u₁ ⨯₃ u₂)) ^ 2 := by
    linear_combination -aParseval
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [N2]
    linarith
  · rw [N2]
    linarith [sq_nonneg (A ⬝ᵥ (u₁ ⨯₃ u₂))]
  · rw [← cForm]
    have δsq : δ ^ 2 ≤ 1 / 4 := by
      have := mul_le_mul hδ' hδ' hδ (by norm_num : (0:ℝ) ≤ 1 / 2)
      linarith [sq δ]
    have : 0 < j * (1 - δ ^ 2 / 2) := mul_pos hj (by linarith)
    linarith
  · exact almost_flat_normal_turning_algebra hj hp hκ hδ hδ' scale wBound cLow N2 aBound numId

/-- **The projected conormal (A7).** If the unit normal at `z` is `δ`-close to `ν = u₁ × u₂`
(`δ ≤ 1/2`) and `∂_t J ≥ 0`, then the projected conormal `P = Π X_t` satisfies
`1 - δ² ≤ |P|² ≤ 1`, the projection is orientation preserving, and
`Im (Π X_ts / P) ≥ ∂_t J (1 - 2δ) - 2δ κ J`. -/
theorem almost_flat_fermi_projection_turning {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ}
    {L R : ℝ} (fermi : AlmostFlatFermiSurface X J W L R) {z : ℂ} (hz : z ∈ W)
    {u₁ u₂ : Fin 3 → ℝ} (h₁ : u₁ ⬝ᵥ u₁ = 1) (h₂ : u₂ ⬝ᵥ u₂ = 1) (h₁₂ : u₁ ⬝ᵥ u₂ = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2)
    (close : ‖euclideanUnitChartNormal X z - coordinateToEuclidean (u₁ ⨯₃ u₂)‖ ≤ δ)
    (convex : 0 ≤ radialPartial J z) :
    1 - δ ^ 2 ≤ Complex.normSq (almostFlatNormalProjection u₁ u₂ (fderiv ℝ X z 1)) ∧
      Complex.normSq (almostFlatNormalProjection u₁ u₂ (fderiv ℝ X z 1)) ≤ 1 ∧
      0 < (starRingEnd ℂ (almostFlatNormalProjection u₁ u₂ (fderiv ℝ X z 1)) *
        almostFlatNormalProjection u₁ u₂ (fderiv ℝ X z I)).im ∧
      radialPartial J z * (1 - 2 * δ) - 2 * δ * (chartCurvatureScale X z * J z) ≤
        (almostFlatNormalProjection u₁ u₂ (fderiv ℝ (fun w => fderiv ℝ X w 1) z I) /
          almostFlatNormalProjection u₁ u₂ (fderiv ℝ X z 1)).im := by
  obtain ⟨dAA, dAB, dBB⟩ := fermi.dot hz
  obtain ⟨-, -, tsA, tsB⟩ := almost_flat_normal_frame fermi hz
  have scaleEq := almost_flat_normal_scale_sq fermi hz
  have scale : (fderiv ℝ (fderiv ℝ X) z 1 I ⬝ᵥ (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I)) ^ 2 ≤
      chartCurvatureScale X z ^ 2 * J z ^ 4 := by
    rw [scaleEq]
    have := sq_nonneg (J z * (fderiv ℝ (fderiv ℝ X) z 1 1 ⬝ᵥ (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I)))
    linarith [mul_pow (J z) (fderiv ℝ (fderiv ℝ X) z 1 1 ⬝ᵥ (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I)) 2]
  have hX3 : ContDiffAt ℝ 3 X z :=
    (fermi.smoothX.contDiffAt (fermi.openW.mem_nhds hz)).of_le (by norm_num)
  have symm : fderiv ℝ (fderiv ℝ X) z I 1 = fderiv ℝ (fderiv ℝ X) z 1 I :=
    ((fermi.smoothX.contDiffAt (fermi.openW.mem_nhds hz)).isSymmSndFDerivAt (by simp)).eq I 1
  rw [almost_flat_normal_euclidean fermi hz, ← map_sub] at close
  have dd : ((J z)⁻¹ • (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I) - u₁ ⨯₃ u₂) ⬝ᵥ
      ((J z)⁻¹ • (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I) - u₁ ⨯₃ u₂) ≤ δ ^ 2 := by
    rw [← almost_flat_normal_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) close 2
  obtain ⟨low, high, orient, turn⟩ := almost_flat_normal_vector_turning h₁ h₂ h₁₂
    (fermi.positiveJ z) convex (almost_flat_normal_scale_nonneg X z) hδ hδ' dAA dAB dBB tsA tsB
    scale dd
  have nP : Complex.normSq (almostFlatNormalProjection u₁ u₂ (fderiv ℝ X z 1)) =
      (fderiv ℝ X z 1 ⬝ᵥ u₁) * (fderiv ℝ X z 1 ⬝ᵥ u₁) +
        (fderiv ℝ X z 1 ⬝ᵥ u₂) * (fderiv ℝ X z 1 ⬝ᵥ u₂) := by
    rw [Complex.normSq_apply, almost_flat_normal_projection_re, almost_flat_normal_projection_im]
  have oP : (starRingEnd ℂ (almostFlatNormalProjection u₁ u₂ (fderiv ℝ X z 1)) *
      almostFlatNormalProjection u₁ u₂ (fderiv ℝ X z I)).im =
      (fderiv ℝ X z 1 ⬝ᵥ u₁) * (fderiv ℝ X z I ⬝ᵥ u₂) -
        (fderiv ℝ X z 1 ⬝ᵥ u₂) * (fderiv ℝ X z I ⬝ᵥ u₁) := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, almost_flat_normal_projection_re,
      almost_flat_normal_projection_im]
    ring
  have dP : (almostFlatNormalProjection u₁ u₂ (fderiv ℝ (fun w => fderiv ℝ X w 1) z I) /
      almostFlatNormalProjection u₁ u₂ (fderiv ℝ X z 1)).im =
      ((fderiv ℝ (fderiv ℝ X) z 1 I ⬝ᵥ u₂) * (fderiv ℝ X z 1 ⬝ᵥ u₁) -
        (fderiv ℝ (fderiv ℝ X) z 1 I ⬝ᵥ u₁) * (fderiv ℝ X z 1 ⬝ᵥ u₂)) /
      ((fderiv ℝ X z 1 ⬝ᵥ u₁) * (fderiv ℝ X z 1 ⬝ᵥ u₁) +
        (fderiv ℝ X z 1 ⬝ᵥ u₂) * (fderiv ℝ X z 1 ⬝ᵥ u₂)) := by
    rw [almost_flat_normal_partial hX3 I 1, symm, Complex.div_im, nP]
    simp only [almost_flat_normal_projection_re, almost_flat_normal_projection_im]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [nP]
    exact low
  · rw [nP]
    exact high
  · rw [oP]
    exact orient
  · rw [dP]
    exact turn

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_normal_projection_apply
#print axioms TwoAxisHelicoid.almost_flat_normal_frame_algebra
#print axioms TwoAxisHelicoid.almost_flat_normal_dot_sq_le
#print axioms TwoAxisHelicoid.almost_flat_normal_projection_norm_le
#print axioms TwoAxisHelicoid.almost_flat_normal_euclidean
#print axioms TwoAxisHelicoid.almost_flat_normal_turning_algebra
#print axioms TwoAxisHelicoid.almost_flat_normal_vector_turning
#print axioms TwoAxisHelicoid.almost_flat_fermi_projection_turning
