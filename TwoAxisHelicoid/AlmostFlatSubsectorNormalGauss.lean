import TwoAxisHelicoid.AlmostFlatSubsectorGauss

/-!
# CM I §II.1, steps T7–T8 (A7): the Fermi frame identities, publicly

`TwoAxisHelicoid.AlmostFlatSubsectorGauss` proves the Gauss equation of a Fermi-parametrized minimal strip
(`AlmostFlatFermiSurface X J W L R`) through private helpers. The normal analysis of T7–T8 needs
those identities themselves, so they are restated here as public theorems (same proofs). With
`A = X_t`, `B = X_s`, `C = A × B`, `Q = D²X` and `L̃ = Q(1,1)·C`, `M̃ = Q(1,I)·C`, `Ñ = Q(I,I)·C`:
* `almost_flat_normal_first`: `Q(v,1)·A = 0`, `Q(v,1)·B + A·Q(v,I) = 0`, `Q(v,I)·B = J dJ(v)`;
* `almost_flat_normal_frame`: `X_tt ⊥ X_t, X_s`, `X_ts ⊥ X_t` and `X_ts·X_s = J ∂_t J`;
* `almost_flat_normal_key`: `J ∂_t²J · J² = M̃² - L̃ Ñ` (the Gauss equation);
* `almost_flat_normal_unit`: the unit normal is `C / J`;
* `almost_flat_normal_mean`: minimality, `J² L̃ + Ñ = 0`;
* `almost_flat_normal_curvature`: `K = (L̃ Ñ - M̃²) / J⁴`;
* `almost_flat_normal_scale_sq`: `κ² J⁴ = M̃² + J² L̃²` for `κ = chartCurvatureScale X`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Matrix
open scoped ContDiff Topology

/-- The Euclidean inner product of coordinate vectors is the dot product. -/
theorem almost_flat_normal_inner_dot (a b : Fin 3 → ℝ) :
    inner ℝ (coordinateToEuclidean a) (coordinateToEuclidean b) = a ⬝ᵥ b := by
  rw [coordinateToEuclidean_apply, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
    star_trivial, dotProduct_comm]

/-- The Euclidean norm of a coordinate vector, squared, is its dot square. -/
theorem almost_flat_normal_norm_sq (a : Fin 3 → ℝ) :
    ‖coordinateToEuclidean a‖ ^ 2 = a ⬝ᵥ a := by
  rw [← real_inner_self_eq_norm_sq, almost_flat_normal_inner_dot]

/-- The derivative of `G` along the parameter line `t ↦ z + t v`. -/
theorem almost_flat_normal_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : ℂ → F} {G' : ℂ →L[ℝ] F} {z : ℂ} (hG : HasFDerivAt G G' z) (v : ℂ) :
    HasDerivAt (fun t : ℝ => G (z + t • v)) (G' v) 0 := by
  have hl : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa only [Pi.add_apply, zero_add, one_smul] using!
      (hasDerivAt_const (0 : ℝ) z).add ((hasDerivAt_id 0).smul_const v)
  exact hG.comp_hasDerivAt_of_eq 0 hl (by simp)

/-- `∂_a (X_b) = D²X(a, b)`. -/
theorem almost_flat_normal_partial {X : ℂ → Fin 3 → ℝ} {w : ℂ} (hX : ContDiffAt ℝ 3 X w)
    (a b : ℂ) : fderiv ℝ (fun w' => fderiv ℝ X w' b) w a = fderiv ℝ (fderiv ℝ X) w a b := by
  have hY : ContDiffAt ℝ 2 (fun w' => fderiv ℝ X w' b) w :=
    (hX.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have l2 := almost_flat_normal_line ((hY.differentiableAt two_ne_zero).hasFDerivAt) a
  have l1 := coordinate_tangent_line_hasDerivAt (hX.of_le (by norm_num)) b a
  exact l2.unique l1

theorem almost_flat_normal_line_mem {W : Set ℂ} (openW : IsOpen W) {z : ℂ} (hz : z ∈ W)
    (v : ℂ) : ∀ᶠ t in 𝓝 (0 : ℝ), z + t • v ∈ W := by
  have hline : Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) := by
    have hh : Continuous (fun t : ℝ => z + t • v) := by fun_prop
    simpa only [ContinuousAt, zero_smul, add_zero] using hh.continuousAt (x := 0)
  exact hline.eventually (openW.mem_nhds hz)

/-- The first-order Fermi identities at a point of `W`: with `Q = D²X`,
`Q v 1 · X_t = 0`, `Q v 1 · X_s + X_t · Q v I = 0`, `Q v I · X_s = J dJ(v)`. -/
theorem almost_flat_normal_first {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ}
    {L R : ℝ} (fermi : AlmostFlatFermiSurface X J W L R) {w : ℂ} (hw : w ∈ W) (v : ℂ) :
    fderiv ℝ (fderiv ℝ X) w v 1 ⬝ᵥ fderiv ℝ X w 1 = 0 ∧
      fderiv ℝ (fderiv ℝ X) w v 1 ⬝ᵥ fderiv ℝ X w I +
        fderiv ℝ X w 1 ⬝ᵥ fderiv ℝ (fderiv ℝ X) w v I = 0 ∧
      fderiv ℝ (fderiv ℝ X) w v I ⬝ᵥ fderiv ℝ X w I = J w * fderiv ℝ J w v := by
  have hX : ContDiffAt ℝ ∞ X w := fermi.smoothX.contDiffAt (fermi.openW.mem_nhds hw)
  have hX2 : ContDiffAt ℝ 2 X w := hX.of_le (by norm_num)
  have inW := almost_flat_normal_line_mem fermi.openW hw v
  have d1 := coordinate_tangent_line_hasDerivAt hX2 1 v
  have dI := coordinate_tangent_line_hasDerivAt hX2 I v
  have dJ : HasDerivAt (fun t : ℝ => J (w + t • v)) (fderiv ℝ J w v) 0 :=
    almost_flat_normal_line ((fermi.smoothJ.differentiable (by simp)) w).hasFDerivAt v
  refine ⟨?_, ?_, ?_⟩
  · have h := (real_vector_dot_hasDerivAt d1 d1).unique
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
        (by filter_upwards [inW] with t ht; exact (fermi.dot ht).1))
    simp only [zero_smul, add_zero] at h
    rw [dotProduct_comm (fderiv ℝ X w 1)] at h
    linarith
  · have h := (real_vector_dot_hasDerivAt d1 dI).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (by filter_upwards [inW] with t ht; exact (fermi.dot ht).2.1))
    simpa only [zero_smul, add_zero] using h
  · have hsq : HasDerivAt (fun t : ℝ => J (w + t • v) ^ 2)
        (2 * J w * fderiv ℝ J w v) 0 := by
      have := dJ.fun_pow 2
      simp only [zero_smul, add_zero] at this
      convert this using 1
      push_cast
      ring
    have h := (real_vector_dot_hasDerivAt dI dI).unique
      (hsq.congr_of_eventuallyEq
        (by filter_upwards [inW] with t ht; exact (fermi.dot ht).2.2))
    simp only [zero_smul, add_zero] at h
    rw [dotProduct_comm (fderiv ℝ X w I)] at h
    linarith

/-- The Fermi frame: `X_tt ⊥ X_t`, `X_tt ⊥ X_s`, `X_ts ⊥ X_t` and `X_ts · X_s = J ∂_t J`,
with `X_tt = D²X(1,1)` and `X_ts = D²X(1,I)`. -/
theorem almost_flat_normal_frame {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ} {L R : ℝ}
    (fermi : AlmostFlatFermiSurface X J W L R) {z : ℂ} (hz : z ∈ W) :
    fderiv ℝ (fderiv ℝ X) z 1 1 ⬝ᵥ fderiv ℝ X z 1 = 0 ∧
      fderiv ℝ (fderiv ℝ X) z 1 1 ⬝ᵥ fderiv ℝ X z I = 0 ∧
      fderiv ℝ (fderiv ℝ X) z 1 I ⬝ᵥ fderiv ℝ X z 1 = 0 ∧
      fderiv ℝ (fderiv ℝ X) z 1 I ⬝ᵥ fderiv ℝ X z I = J z * radialPartial J z := by
  have symm : fderiv ℝ (fderiv ℝ X) z 1 I = fderiv ℝ (fderiv ℝ X) z I 1 :=
    ((fermi.smoothX.contDiffAt (fermi.openW.mem_nhds hz)).isSymmSndFDerivAt (by simp)).eq 1 I
  obtain ⟨t1A, t1B, t1J⟩ := almost_flat_normal_first fermi hz 1
  obtain ⟨sIA, -, -⟩ := almost_flat_normal_first fermi hz I
  have tsA : fderiv ℝ (fderiv ℝ X) z 1 I ⬝ᵥ fderiv ℝ X z 1 = 0 := by rw [symm]; exact sIA
  have ttB : fderiv ℝ (fderiv ℝ X) z 1 1 ⬝ᵥ fderiv ℝ X z I = 0 := by
    have h0 : fderiv ℝ X z 1 ⬝ᵥ fderiv ℝ (fderiv ℝ X) z 1 I = 0 := by
      rw [dotProduct_comm]
      exact tsA
    rw [h0, add_zero] at t1B
    exact t1B
  exact ⟨t1A, ttB, tsA, t1J⟩

/-- The Gauss equation in Fermi coordinates, `J ∂_t² J · J² = M̃² - L̃ Ñ`, with
`L̃ = X_tt · C`, `M̃ = X_ts · C`, `Ñ = X_ss · C` and `C = X_t × X_s`. -/
theorem almost_flat_normal_key {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ} {L R : ℝ}
    (fermi : AlmostFlatFermiSurface X J W L R) {z : ℂ} (hz : z ∈ W) :
    J z * radialPartial (radialPartial J) z * J z ^ 2 =
      (fderiv ℝ (fderiv ℝ X) z 1 I ⬝ᵥ (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I)) ^ 2 -
        (fderiv ℝ (fderiv ℝ X) z 1 1 ⬝ᵥ (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I)) *
          (fderiv ℝ (fderiv ℝ X) z I I ⬝ᵥ (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I)) := by
  have smoothAt : ∀ w ∈ W, ContDiffAt ℝ 3 X w := fun w hw =>
    (fermi.smoothX.contDiffAt (fermi.openW.mem_nhds hw)).of_le (by norm_num)
  have hX := smoothAt z hz
  obtain ⟨dAA, dAB, dBB⟩ := fermi.dot hz
  have symm2 : ∀ w ∈ W, ∀ a b : ℂ,
      fderiv ℝ (fderiv ℝ X) w a b = fderiv ℝ (fderiv ℝ X) w b a := by
    intro w hw a b
    exact ((fermi.smoothX.contDiffAt (fermi.openW.mem_nhds hw)).isSymmSndFDerivAt
      (by simp)).eq a b
  set Y₁ : ℂ → Fin 3 → ℝ := fun w => fderiv ℝ X w 1 with hY₁
  have smoothY : ContDiffAt ℝ 2 Y₁ z :=
    (hX.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have symmT : fderiv ℝ (fderiv ℝ Y₁) z I 1 = fderiv ℝ (fderiv ℝ Y₁) z 1 I :=
    (smoothY.isSymmSndFDerivAt (by simp)).eq I 1
  have partialY : ∀ w ∈ W, ∀ a : ℂ, fderiv ℝ Y₁ w a = fderiv ℝ (fderiv ℝ X) w a 1 :=
    fun w hw a => almost_flat_normal_partial (smoothAt w hw) a 1
  obtain ⟨t1A, t1B, t1J⟩ := almost_flat_normal_first fermi hz 1
  obtain ⟨sIA, -, -⟩ := almost_flat_normal_first fermi hz I
  have sym1I := symm2 z hz 1 I
  have tsA : fderiv ℝ (fderiv ℝ X) z 1 I ⬝ᵥ fderiv ℝ X z 1 = 0 := by rw [sym1I]; exact sIA
  have ttB : fderiv ℝ (fderiv ℝ X) z 1 1 ⬝ᵥ fderiv ℝ X z I = 0 := by
    have h0 : fderiv ℝ X z 1 ⬝ᵥ fderiv ℝ (fderiv ℝ X) z 1 I = 0 := by
      rw [dotProduct_comm]
      exact tsA
    rw [h0, add_zero] at t1B
    exact t1B
  have lineB : ∀ v : ℂ, HasDerivAt (fun t : ℝ => fderiv ℝ X (z + t • v) I)
      (fderiv ℝ (fderiv ℝ X) z v I) 0 :=
    fun v => coordinate_tangent_line_hasDerivAt (hX.of_le (by norm_num)) I v
  have lineY : ∀ a v : ℂ, HasDerivAt (fun t : ℝ => fderiv ℝ Y₁ (z + t • v) a)
      (fderiv ℝ (fderiv ℝ Y₁) z v a) 0 :=
    fun a v => coordinate_tangent_line_hasDerivAt smoothY a v
  have third1 : fderiv ℝ (fderiv ℝ Y₁) z I 1 ⬝ᵥ fderiv ℝ X z I +
      fderiv ℝ (fderiv ℝ X) z 1 1 ⬝ᵥ fderiv ℝ (fderiv ℝ X) z I I = 0 := by
    have zeroOn : ∀ w ∈ W, fderiv ℝ Y₁ w 1 ⬝ᵥ fderiv ℝ X w I = 0 := by
      intro w hw
      rw [partialY w hw 1]
      obtain ⟨-, b1, -⟩ := almost_flat_normal_first fermi hw 1
      obtain ⟨aI, -, -⟩ := almost_flat_normal_first fermi hw I
      have s := symm2 w hw 1 I
      have h0 : fderiv ℝ X w 1 ⬝ᵥ fderiv ℝ (fderiv ℝ X) w 1 I = 0 := by
        rw [dotProduct_comm, s]
        exact aI
      rw [h0, add_zero] at b1
      exact b1
    have h := (real_vector_dot_hasDerivAt (lineY 1 I) (lineB I)).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (by filter_upwards [almost_flat_normal_line_mem fermi.openW hz I] with t ht
            exact zeroOn _ ht))
    simp only [zero_smul, add_zero] at h
    rw [partialY z hz 1] at h
    exact h
  have third2 : fderiv ℝ (fderiv ℝ Y₁) z 1 I ⬝ᵥ fderiv ℝ X z I +
      fderiv ℝ (fderiv ℝ X) z 1 I ⬝ᵥ fderiv ℝ (fderiv ℝ X) z 1 I =
      radialPartial J z * radialPartial J z + J z * radialPartial (radialPartial J) z := by
    have onW : ∀ w ∈ W, fderiv ℝ Y₁ w I ⬝ᵥ fderiv ℝ X w I = J w * radialPartial J w := by
      intro w hw
      rw [partialY w hw I, ← symm2 w hw 1 I]
      exact (almost_flat_normal_first fermi hw 1).2.2
    have dJ : HasDerivAt (fun t : ℝ => J (z + t • (1 : ℂ))) (radialPartial J z) 0 :=
      almost_flat_normal_line ((fermi.smoothJ.differentiable (by simp)) z).hasFDerivAt 1
    have dJt : HasDerivAt (fun t : ℝ => radialPartial J (z + t • (1 : ℂ)))
        (radialPartial (radialPartial J) z) 0 :=
      almost_flat_normal_line (((radialPartial_smooth fermi.smoothJ).differentiable
        (by simp)) z).hasFDerivAt 1
    have product := dJ.fun_mul dJt
    simp only [zero_smul, add_zero] at product
    have h := (real_vector_dot_hasDerivAt (lineY I 1) (lineB 1)).unique
      (product.congr_of_eventuallyEq
        (by filter_upwards [almost_flat_normal_line_mem fermi.openW hz 1] with t ht
            exact onW _ ht))
    simp only [zero_smul, add_zero] at h
    rw [partialY z hz I, ← sym1I] at h
    rw [h]
  rw [← symmT] at third2
  have CC : (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I) ⬝ᵥ (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I) =
      J z ^ 2 := by
    rw [cross_dot_cross, dAA, dBB, dAB]
    ring
  have gramTS := almost_flat_gram_identity (fderiv ℝ X z 1) (fderiv ℝ X z I)
    (fderiv ℝ (fderiv ℝ X) z 1 1) (fderiv ℝ (fderiv ℝ X) z I I)
  have gramSS := almost_flat_gram_identity (fderiv ℝ X z 1) (fderiv ℝ X z I)
    (fderiv ℝ (fderiv ℝ X) z 1 I) (fderiv ℝ (fderiv ℝ X) z 1 I)
  rw [CC, dAA, dBB, dAB, t1A, ttB] at gramTS
  rw [CC, dAA, dBB, dAB, tsA, t1J] at gramSS
  rw [show fderiv ℝ J z 1 = radialPartial J z from rfl] at gramSS
  linear_combination (-(J z ^ 2)) * third2 + gramSS - gramTS + (J z ^ 2) * third1

/-- `|C|² = J²` for `C = X_t × X_s`. -/
theorem almost_flat_normal_cross_sq {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ} {L R : ℝ}
    (fermi : AlmostFlatFermiSurface X J W L R) {z : ℂ} (hz : z ∈ W) :
    (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I) ⬝ᵥ (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I) = J z ^ 2 := by
  obtain ⟨dAA, dAB, dBB⟩ := fermi.dot hz
  rw [cross_dot_cross, dAA, dBB, dAB]
  ring

/-- The oriented unit normal of a Fermi surface is `C / J` with `C = X_t × X_s`. -/
theorem almost_flat_normal_unit {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ}
    {L R : ℝ} (fermi : AlmostFlatFermiSurface X J W L R) {z : ℂ} (hz : z ∈ W) :
    unitCrossNormal (fderiv ℝ X z 1) (fderiv ℝ X z I) =
      (J z)⁻¹ • (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I) := by
  rw [unitCrossNormal, almost_flat_normal_cross_sq fermi hz, Real.sqrt_sq (fermi.positiveJ z).le]

/-- Minimality of a Fermi surface: `J² L̃ + Ñ = 0`. -/
theorem almost_flat_normal_mean {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ}
    {L R : ℝ} (fermi : AlmostFlatFermiSurface X J W L R) {z : ℂ} (hz : z ∈ W) :
    J z ^ 2 * (fderiv ℝ (fderiv ℝ X) z 1 1 ⬝ᵥ (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I)) +
      fderiv ℝ (fderiv ℝ X) z I I ⬝ᵥ (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I) = 0 := by
  obtain ⟨dAA, dAB, dBB⟩ := fermi.dot hz
  have positive := fermi.positiveJ z
  have h := fermi.minimal z hz
  unfold coordinateMeanCurvature at h
  simp only [almost_flat_normal_unit fermi hz, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, dotProduct_smul, smul_eq_mul, dBB, dAB, dAA] at h
  rw [div_eq_zero_iff] at h
  rcases h with h | h
  · have Jne : J z ≠ 0 := positive.ne'
    field_simp at h
    linear_combination h
  · exfalso
    have : (0 : ℝ) < 2 * (1 * J z ^ 2 - 0 ^ 2) := by
      rw [zero_pow two_ne_zero, sub_zero, one_mul]
      positivity
    linarith

/-- The extrinsic Gaussian curvature of a Fermi surface is `(L̃ Ñ - M̃²) / J⁴`. -/
theorem almost_flat_normal_curvature {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ}
    {L R : ℝ} (fermi : AlmostFlatFermiSurface X J W L R) {z : ℂ} (hz : z ∈ W) :
    chartGaussianCurvature X z =
      ((fderiv ℝ (fderiv ℝ X) z 1 1 ⬝ᵥ (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I)) *
          (fderiv ℝ (fderiv ℝ X) z I I ⬝ᵥ (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I)) -
        (fderiv ℝ (fderiv ℝ X) z 1 I ⬝ᵥ (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I)) ^ 2) / J z ^ 4 := by
  obtain ⟨dAA, dAB, dBB⟩ := fermi.dot hz
  have Jne : J z ≠ 0 := (fermi.positiveJ z).ne'
  unfold chartGaussianCurvature chartScalarSecondFundamentalForm
  simp only [almost_flat_normal_unit fermi hz, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, dotProduct_smul, smul_eq_mul, dBB, dAB, dAA]
  field_simp
  ring

/-- The curvature scale in Fermi coordinates: `κ² J⁴ = M̃² + J² L̃²`. -/
theorem almost_flat_normal_scale_sq {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ}
    {L R : ℝ} (fermi : AlmostFlatFermiSurface X J W L R) {z : ℂ} (hz : z ∈ W) :
    chartCurvatureScale X z ^ 2 * J z ^ 4 =
      (fderiv ℝ (fderiv ℝ X) z 1 I ⬝ᵥ (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I)) ^ 2 +
        J z ^ 2 * (fderiv ℝ (fderiv ℝ X) z 1 1 ⬝ᵥ (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I)) ^ 2 := by
  have nonpos := (almost_flat_fermi_gauss fermi hz).2
  have sq : chartCurvatureScale X z ^ 2 = -chartGaussianCurvature X z :=
    Real.sq_sqrt (neg_nonneg.mpr nonpos)
  have Jne : J z ≠ 0 := (fermi.positiveJ z).ne'
  have mean := almost_flat_normal_mean fermi hz
  rw [sq, almost_flat_normal_curvature fermi hz]
  have hN : fderiv ℝ (fderiv ℝ X) z I I ⬝ᵥ (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I) =
      -(J z ^ 2 * (fderiv ℝ (fderiv ℝ X) z 1 1 ⬝ᵥ (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I))) := by
    linarith
  rw [hN]
  field_simp
  ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_normal_inner_dot
#print axioms TwoAxisHelicoid.almost_flat_normal_norm_sq
#print axioms TwoAxisHelicoid.almost_flat_normal_partial
#print axioms TwoAxisHelicoid.almost_flat_normal_first
#print axioms TwoAxisHelicoid.almost_flat_normal_frame
#print axioms TwoAxisHelicoid.almost_flat_normal_key
#print axioms TwoAxisHelicoid.almost_flat_normal_cross_sq
#print axioms TwoAxisHelicoid.almost_flat_normal_unit
#print axioms TwoAxisHelicoid.almost_flat_normal_mean
#print axioms TwoAxisHelicoid.almost_flat_normal_curvature
#print axioms TwoAxisHelicoid.almost_flat_normal_scale_sq
