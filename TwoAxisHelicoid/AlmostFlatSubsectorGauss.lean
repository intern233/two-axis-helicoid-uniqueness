import TwoAxisHelicoid.AlmostFlatSubsectorLength
import TwoAxisHelicoid.ConformalCoordinateLaplacian

/-!
# The Gauss equation on a Fermi-parametrized minimal strip

For a minimal map `X` of the strip whose first fundamental form is
`dt² + J² ds²` (`AlmostFlatFermiSurface`), the intrinsic potential
`almostFlatPotential J = 2 ∂_t² J / J` is the extrinsic quantity
`-2 chartGaussianCurvature X = |A|²`, and it equals `2 κ²` for the curvature
scale `κ = chartCurvatureScale X`.

The proof is the classical computation in Fermi coordinates:
`X_tt ⊥ X_t, X_s`, `X_ts · X_s = J ∂_tJ`, and differentiating
`X_tt · X_s = 0` and `X_ts · X_s = J ∂_tJ` once more gives
`J ∂_t²J = M² - LN` for the second fundamental form `L, M, N`; minimality
gives `N = -J² L`. Third derivatives are compared by symmetry of iterated
derivatives. This is the bridge between the strip analysis (which sees `V`)
and curvature estimates (which see `κ`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Matrix
open scoped ContDiff Topology

private theorem almost_flat_gauss_inner_dot (a b : Fin 3 → ℝ) :
    inner ℝ (coordinateToEuclidean a) (coordinateToEuclidean b) = a ⬝ᵥ b := by
  rw [coordinateToEuclidean_apply, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
    star_trivial, dotProduct_comm]

/-- The metric of a Fermi surface in dot-product form. -/
theorem AlmostFlatFermiSurface.dot {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ} {L R : ℝ}
    (fermi : AlmostFlatFermiSurface X J W L R) {w : ℂ} (hw : w ∈ W) :
    fderiv ℝ X w 1 ⬝ᵥ fderiv ℝ X w 1 = 1 ∧ fderiv ℝ X w 1 ⬝ᵥ fderiv ℝ X w I = 0 ∧
      fderiv ℝ X w I ⬝ᵥ fderiv ℝ X w I = J w ^ 2 := by
  have h11 := fermi.metric w hw 1 1
  have h1I := fermi.metric w hw 1 I
  have hII := fermi.metric w hw I I
  rw [almost_flat_gauss_inner_dot] at h11 h1I hII
  simp only [polarDiagonalBilinear_radial, polarDiagonalBilinear_cross,
    polarDiagonalBilinear_angular] at h11 h1I hII
  exact ⟨h11, h1I, hII⟩

/-- The Gram identity `|A × B|² (Y · Z) = (Y·C)(Z·C) + ...`, `C = A × B`. -/
theorem almost_flat_gram_identity (A B Y Z : Fin 3 → ℝ) :
    ((A ⨯₃ B) ⬝ᵥ (A ⨯₃ B)) * (Y ⬝ᵥ Z) =
      (Y ⬝ᵥ (A ⨯₃ B)) * (Z ⬝ᵥ (A ⨯₃ B)) + (B ⬝ᵥ B) * (Y ⬝ᵥ A) * (Z ⬝ᵥ A) +
        (A ⬝ᵥ A) * (Y ⬝ᵥ B) * (Z ⬝ᵥ B) -
        (A ⬝ᵥ B) * ((Y ⬝ᵥ A) * (Z ⬝ᵥ B) + (Y ⬝ᵥ B) * (Z ⬝ᵥ A)) := by
  simp only [dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The derivative of `G` along the parameter line `t ↦ z + t v`. -/
private theorem almost_flat_gauss_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : ℂ → F} {G' : ℂ →L[ℝ] F} {z : ℂ} (hG : HasFDerivAt G G' z) (v : ℂ) :
    HasDerivAt (fun t : ℝ => G (z + t • v)) (G' v) 0 := by
  have hl : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa only [Pi.add_apply, zero_add, one_smul] using!
      (hasDerivAt_const (0 : ℝ) z).add ((hasDerivAt_id 0).smul_const v)
  exact hG.comp_hasDerivAt_of_eq 0 hl (by simp)

/-- `∂_a (X_b) = D²X(a, b)`. -/
private theorem almost_flat_gauss_partial {X : ℂ → Fin 3 → ℝ} {w : ℂ} (hX : ContDiffAt ℝ 3 X w)
    (a b : ℂ) : fderiv ℝ (fun w' => fderiv ℝ X w' b) w a = fderiv ℝ (fderiv ℝ X) w a b := by
  have hY : ContDiffAt ℝ 2 (fun w' => fderiv ℝ X w' b) w :=
    (hX.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have l2 := almost_flat_gauss_line ((hY.differentiableAt two_ne_zero).hasFDerivAt) a
  have l1 := coordinate_tangent_line_hasDerivAt (hX.of_le (by norm_num)) b a
  exact l2.unique l1

private theorem almost_flat_gauss_line_mem {W : Set ℂ} (openW : IsOpen W) {z : ℂ} (hz : z ∈ W)
    (v : ℂ) : ∀ᶠ t in 𝓝 (0 : ℝ), z + t • v ∈ W := by
  have hline : Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) := by
    have hh : Continuous (fun t : ℝ => z + t • v) := by fun_prop
    simpa only [ContinuousAt, zero_smul, add_zero] using hh.continuousAt (x := 0)
  exact hline.eventually (openW.mem_nhds hz)

/-- The first-order Fermi identities at a point of `W`: with `Q = D²X`,
`Q v 1 · X_t = 0`, `Q v 1 · X_s + X_t · Q v I = 0`, `Q v I · X_s = J dJ(v)`. -/
private theorem almost_flat_gauss_first {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ}
    {L R : ℝ} (fermi : AlmostFlatFermiSurface X J W L R) {w : ℂ} (hw : w ∈ W) (v : ℂ) :
    fderiv ℝ (fderiv ℝ X) w v 1 ⬝ᵥ fderiv ℝ X w 1 = 0 ∧
      fderiv ℝ (fderiv ℝ X) w v 1 ⬝ᵥ fderiv ℝ X w I +
        fderiv ℝ X w 1 ⬝ᵥ fderiv ℝ (fderiv ℝ X) w v I = 0 ∧
      fderiv ℝ (fderiv ℝ X) w v I ⬝ᵥ fderiv ℝ X w I = J w * fderiv ℝ J w v := by
  have hX : ContDiffAt ℝ ∞ X w := fermi.smoothX.contDiffAt (fermi.openW.mem_nhds hw)
  have hX2 : ContDiffAt ℝ 2 X w := hX.of_le (by norm_num)
  have inW := almost_flat_gauss_line_mem fermi.openW hw v
  have d1 := coordinate_tangent_line_hasDerivAt hX2 1 v
  have dI := coordinate_tangent_line_hasDerivAt hX2 I v
  have dJ : HasDerivAt (fun t : ℝ => J (w + t • v)) (fderiv ℝ J w v) 0 :=
    almost_flat_gauss_line ((fermi.smoothJ.differentiable (by simp)) w).hasFDerivAt v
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

/-- The Gauss equation in Fermi coordinates, `J ∂_t² J · J² = M̃² - L̃ Ñ`, with
`L̃ = X_tt · C`, `M̃ = X_ts · C`, `Ñ = X_ss · C` and `C = X_t × X_s`. -/
private theorem almost_flat_gauss_key {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ} {L R : ℝ}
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
  -- the tangent field `Y₁ = X_t` and its second derivative `T`
  set Y₁ : ℂ → Fin 3 → ℝ := fun w => fderiv ℝ X w 1 with hY₁
  have smoothY : ContDiffAt ℝ 2 Y₁ z :=
    (hX.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have symmT : fderiv ℝ (fderiv ℝ Y₁) z I 1 = fderiv ℝ (fderiv ℝ Y₁) z 1 I :=
    (smoothY.isSymmSndFDerivAt (by simp)).eq I 1
  have partialY : ∀ w ∈ W, ∀ a : ℂ, fderiv ℝ Y₁ w a = fderiv ℝ (fderiv ℝ X) w a 1 :=
    fun w hw a => almost_flat_gauss_partial (smoothAt w hw) a 1
  obtain ⟨t1A, t1B, t1J⟩ := almost_flat_gauss_first fermi hz 1
  obtain ⟨sIA, -, -⟩ := almost_flat_gauss_first fermi hz I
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
  -- (vi): `∂_t X_t · X_s = 0` on `W`, differentiated along `I`
  have third1 : fderiv ℝ (fderiv ℝ Y₁) z I 1 ⬝ᵥ fderiv ℝ X z I +
      fderiv ℝ (fderiv ℝ X) z 1 1 ⬝ᵥ fderiv ℝ (fderiv ℝ X) z I I = 0 := by
    have zeroOn : ∀ w ∈ W, fderiv ℝ Y₁ w 1 ⬝ᵥ fderiv ℝ X w I = 0 := by
      intro w hw
      rw [partialY w hw 1]
      obtain ⟨-, b1, -⟩ := almost_flat_gauss_first fermi hw 1
      obtain ⟨aI, -, -⟩ := almost_flat_gauss_first fermi hw I
      have s := symm2 w hw 1 I
      have h0 : fderiv ℝ X w 1 ⬝ᵥ fderiv ℝ (fderiv ℝ X) w 1 I = 0 := by
        rw [dotProduct_comm, s]
        exact aI
      rw [h0, add_zero] at b1
      exact b1
    have h := (real_vector_dot_hasDerivAt (lineY 1 I) (lineB I)).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (by filter_upwards [almost_flat_gauss_line_mem fermi.openW hz I] with t ht
            exact zeroOn _ ht))
    simp only [zero_smul, add_zero] at h
    rw [partialY z hz 1] at h
    exact h
  -- (vii): `∂_s X_t · X_s = J ∂_t J` on `W`, differentiated along `1`
  have third2 : fderiv ℝ (fderiv ℝ Y₁) z 1 I ⬝ᵥ fderiv ℝ X z I +
      fderiv ℝ (fderiv ℝ X) z 1 I ⬝ᵥ fderiv ℝ (fderiv ℝ X) z 1 I =
      radialPartial J z * radialPartial J z + J z * radialPartial (radialPartial J) z := by
    have onW : ∀ w ∈ W, fderiv ℝ Y₁ w I ⬝ᵥ fderiv ℝ X w I = J w * radialPartial J w := by
      intro w hw
      rw [partialY w hw I, ← symm2 w hw 1 I]
      exact (almost_flat_gauss_first fermi hw 1).2.2
    have dJ : HasDerivAt (fun t : ℝ => J (z + t • (1 : ℂ))) (radialPartial J z) 0 :=
      almost_flat_gauss_line ((fermi.smoothJ.differentiable (by simp)) z).hasFDerivAt 1
    have dJt : HasDerivAt (fun t : ℝ => radialPartial J (z + t • (1 : ℂ)))
        (radialPartial (radialPartial J) z) 0 :=
      almost_flat_gauss_line (((radialPartial_smooth fermi.smoothJ).differentiable
        (by simp)) z).hasFDerivAt 1
    have product := dJ.fun_mul dJt
    simp only [zero_smul, add_zero] at product
    have h := (real_vector_dot_hasDerivAt (lineY I 1) (lineB 1)).unique
      (product.congr_of_eventuallyEq
        (by filter_upwards [almost_flat_gauss_line_mem fermi.openW hz 1] with t ht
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

/-- The oriented unit normal of a Fermi surface is `C / J` with `C = X_t × X_s`. -/
private theorem almost_flat_gauss_normal {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ}
    {L R : ℝ} (fermi : AlmostFlatFermiSurface X J W L R) {z : ℂ} (hz : z ∈ W) :
    unitCrossNormal (fderiv ℝ X z 1) (fderiv ℝ X z I) =
      (J z)⁻¹ • (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I) := by
  obtain ⟨dAA, dAB, dBB⟩ := fermi.dot hz
  have CC : (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I) ⬝ᵥ (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I) =
      J z ^ 2 := by
    rw [cross_dot_cross, dAA, dBB, dAB]
    ring
  rw [unitCrossNormal, CC, Real.sqrt_sq (fermi.positiveJ z).le]

/-- The mean curvature of a Fermi surface is `(J² L̃ + Ñ) / (2 J³)`. -/
private theorem almost_flat_gauss_mean {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ}
    {L R : ℝ} (fermi : AlmostFlatFermiSurface X J W L R) {z : ℂ} (hz : z ∈ W) :
    J z ^ 2 * (fderiv ℝ (fderiv ℝ X) z 1 1 ⬝ᵥ (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I)) +
      fderiv ℝ (fderiv ℝ X) z I I ⬝ᵥ (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I) = 0 := by
  obtain ⟨dAA, dAB, dBB⟩ := fermi.dot hz
  have positive := fermi.positiveJ z
  have h := fermi.minimal z hz
  unfold coordinateMeanCurvature at h
  simp only [almost_flat_gauss_normal fermi hz, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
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
private theorem almost_flat_gauss_curvature {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ}
    {L R : ℝ} (fermi : AlmostFlatFermiSurface X J W L R) {z : ℂ} (hz : z ∈ W) :
    chartGaussianCurvature X z =
      ((fderiv ℝ (fderiv ℝ X) z 1 1 ⬝ᵥ (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I)) *
          (fderiv ℝ (fderiv ℝ X) z I I ⬝ᵥ (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I)) -
        (fderiv ℝ (fderiv ℝ X) z 1 I ⬝ᵥ (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I)) ^ 2) / J z ^ 4 := by
  obtain ⟨dAA, dAB, dBB⟩ := fermi.dot hz
  have Jne : J z ≠ 0 := (fermi.positiveJ z).ne'
  unfold chartGaussianCurvature chartScalarSecondFundamentalForm
  simp only [almost_flat_gauss_normal fermi hz, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, dotProduct_smul, smul_eq_mul, dBB, dAB, dAA]
  field_simp
  ring

/-- (II.1.7) as a Gauss equation: on a Fermi-parametrized minimal strip the
strip potential is `-2` times the extrinsic Gaussian curvature, and the latter
is nonpositive. -/
theorem almost_flat_fermi_gauss {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ} {L R : ℝ}
    (fermi : AlmostFlatFermiSurface X J W L R) {z : ℂ} (hz : z ∈ W) :
    almostFlatPotential J z = -2 * chartGaussianCurvature X z ∧
      chartGaussianCurvature X z ≤ 0 := by
  have key := almost_flat_gauss_key fermi hz
  have mean := almost_flat_gauss_mean fermi hz
  rw [almost_flat_gauss_curvature fermi hz,
    almost_flat_potential_eq (fermi.smoothJ.of_le (by norm_num)) fermi.positiveJ z]
  have Jpos := fermi.positiveJ z
  have Jne : J z ≠ 0 := Jpos.ne'
  generalize fderiv ℝ (fderiv ℝ X) z 1 1 ⬝ᵥ (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I) = l at key mean ⊢
  generalize fderiv ℝ (fderiv ℝ X) z 1 I ⬝ᵥ (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I) = m at key mean ⊢
  generalize fderiv ℝ (fderiv ℝ X) z I I ⬝ᵥ (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I) = n at key mean ⊢
  generalize radialPartial (radialPartial J) z = d at key ⊢
  generalize J z = j at key mean Jpos Jne ⊢
  constructor
  · have hP : l * n - m ^ 2 = -(j * d * j ^ 2) := by linarith
    rw [hP]
    field_simp
  · apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    have hN : n = -(j ^ 2 * l) := by linarith
    rw [hN]
    nlinarith [sq_nonneg l, sq_nonneg m, sq_nonneg j]

/-- On a Fermi-parametrized minimal strip `V = 2 κ²` (`|A|² = 2κ²`). -/
theorem almost_flat_fermi_potential_scale {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ}
    {L R : ℝ} (fermi : AlmostFlatFermiSurface X J W L R) {z : ℂ} (hz : z ∈ W) :
    almostFlatPotential J z = 2 * chartCurvatureScale X z ^ 2 ∧
      0 ≤ almostFlatPotential J z := by
  obtain ⟨equal, nonpos⟩ := almost_flat_fermi_gauss fermi hz
  have sq : chartCurvatureScale X z ^ 2 = -chartGaussianCurvature X z :=
    Real.sq_sqrt (neg_nonneg.mpr nonpos)
  refine ⟨?_, ?_⟩
  · rw [sq, equal]
    ring
  · rw [equal]
    linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_fermi_gauss
#print axioms TwoAxisHelicoid.almost_flat_fermi_potential_scale
