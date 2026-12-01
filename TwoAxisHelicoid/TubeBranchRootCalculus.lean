import TwoAxisHelicoid.TubeBranchDoublePoint

/-!
# C¹ control of the height in the root coordinate (Osserman step 2)

At a true branch point with normal form `Φ = (z - z₀)^m Ψ`, let `h = ⟨ν, X - X z₀⟩` be the height
over the branch tangent plane. If `⟨ν, Ψ⟩ = (z - z₀)^k g` with `g` analytic, then:
* `h` has the explicit derivative `w ↦ Re(w (z - z₀)^(m+k) g z)` (`branch_height_coefficient`).
  With `n = m + k + 1` and `c = g z₀ / n`, this is the C¹ form of the expansion
  `h = Re(c (z - z₀)^n) + O(|z - z₀|^(n+1))`.
* The inverse `ψ = ζ⁻¹` of the root coordinate has derivative `id + O(|λ|)` away from `0`
  (`root_inverse_hasFDerivAt`). This uses the derivative bound on `ζ` from
  `branchRootCoordinate_hasFDerivAt`.
* Hence `h ∘ ψ = Re(c λⁿ) + O(|λ|^(n+1))` in C¹ (`root_height_expansion`): the derivative is
  `w ↦ Re(w n c λ^(n-1)) + O(|λ|ⁿ |w|)`. This is the input for `perturbed_simple_zero_arc`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology InnerProductSpace
open scoped Topology NNReal

/-- **The height's derivative near a branch point**, from the factorization of `⟨ν, Ψ⟩`. -/
theorem branch_height_coefficient {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ}
    (harmonic : ∀ᶠ z in 𝓝 z₀, ∀ j, HarmonicAt (fun w => X w j) z) (ν : Fin 3 → ℝ)
    {m : ℕ} {Ψ : ℂ → Fin 3 → ℂ}
    (fac : ∀ᶠ z in 𝓝 z₀, immersionComplexCoefficient X z = (z - z₀) ^ m • Ψ z)
    {k : ℕ} {g : ℂ → ℂ}
    (facν : ∀ᶠ z in 𝓝 z₀, ∑ j, (ν j : ℂ) * Ψ z j = (z - z₀) ^ k * g z) :
    ∀ᶠ z in 𝓝 z₀, HasFDerivAt (branchHeight X z₀ ν)
      (realCoefficientDerivative ((z - z₀) ^ (m + k) * g z)) z := by
  have diffX : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ X z := harmonic.mono fun z hz =>
    (analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (hz j)).differentiableAt
  filter_upwards [diffX, fac, facν] with z dz fz νz
  have hD := branchHeight_hasFDerivAt (z₀ := z₀) ν dz
  have hcoef : ∑ j, (ν j : ℂ) * immersionComplexCoefficient X z j =
      (z - z₀) ^ (m + k) * g z := by
    rw [fz]
    simp only [Pi.smul_apply, smul_eq_mul]
    calc ∑ j, (ν j : ℂ) * ((z - z₀) ^ m * Ψ z j) = (z - z₀) ^ m * ∑ j, (ν j : ℂ) * Ψ z j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = (z - z₀) ^ (m + k) * g z := by rw [νz, pow_add]; ring
  rwa [hcoef] at hD

/-- **The inverse of a map whose derivative is `id + O(t)` has derivative `id + O(t)`.** -/
theorem root_inverse_hasFDerivAt {ζ ψ : ℂ → ℂ} {l : ℂ} {D' : ℂ →L[ℝ] ℂ} {ε : ℝ}
    (hζ : HasFDerivAt ζ D' (ψ l)) (close : ∀ v, ‖D' v - v‖ ≤ ε * ‖v‖) (small : ε ≤ 1 / 2)
    (continuousψ : ContinuousAt ψ l) (inverse : ∀ᶠ y in 𝓝 l, ζ (ψ y) = y) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt ψ L l ∧ ∀ w, ‖L w - w‖ ≤ 2 * ε * ‖w‖ := by
  have nonnegative : 0 ≤ ε := by
    have bound := close 1
    rw [norm_one, mul_one] at bound
    exact (norm_nonneg _).trans bound
  have lower : ∀ v, ‖v‖ ≤ 2 * ‖D' v‖ := by
    intro v
    have h₁ := close v
    have h₂ : ‖v‖ - ‖D' v‖ ≤ ‖D' v - v‖ := by
      have := norm_sub_norm_le v (D' v)
      rwa [norm_sub_rev] at this
    have h₃ : ε * ‖v‖ ≤ ‖v‖ / 2 := by nlinarith [norm_nonneg v]
    linarith
  have injective : Function.Injective D' := by
    rw [injective_iff_map_eq_zero]
    intro v zero
    have bound := lower v
    rw [zero, norm_zero, mul_zero] at bound
    exact norm_le_zero_iff.mp bound
  let A : ℂ ≃L[ℝ] ℂ := (D'.toLinearMap.linearEquivOfInjective injective rfl).toContinuousLinearEquiv
  have coe : (A : ℂ →L[ℝ] ℂ) = D' := by
    ext v
    rfl
  have hA : HasFDerivAt ζ (A : ℂ →L[ℝ] ℂ) (ψ l) := by rw [coe]; exact hζ
  refine ⟨(A.symm : ℂ →L[ℝ] ℂ), hA.of_local_left_inverse continuousψ inverse, ?_⟩
  intro w
  set u := A.symm w with hu
  have back : D' u = w := by
    have := A.apply_symm_apply w
    rw [← hu] at this
    rw [← coe]
    exact this
  have bound := close u
  rw [back] at bound
  have size := lower u
  rw [back] at size
  have swap : ‖(A.symm : ℂ →L[ℝ] ℂ) w - w‖ = ‖w - u‖ := by
    rw [norm_sub_rev]
    rfl
  rw [swap]
  calc ‖w - u‖ ≤ ε * ‖u‖ := bound
    _ ≤ ε * (2 * ‖w‖) := mul_le_mul_of_nonneg_left size nonnegative
    _ = 2 * ε * ‖w‖ := by ring

/-- **C¹ expansion of the height in the root coordinate.** -/
theorem root_height_expansion {h : ℂ → ℝ} {g ψ : ℂ → ℂ} {Lψ : ℂ → ℂ →L[ℝ] ℂ} {z₀ c : ℂ}
    {n : ℕ} (hn : 2 ≤ n) {ρ r K κ C₃ Lg : ℝ} (positiveR : 0 < r) (nonnegativeK : 0 ≤ K)
    (derivH : ∀ z ∈ ball z₀ ρ,
      HasFDerivAt h (realCoefficientDerivative ((z - z₀) ^ (n - 1) * g z)) z)
    (valueH : ∀ z ∈ ball z₀ ρ, |h z - (c * (z - z₀) ^ n).re| ≤ C₃ * ‖z - z₀‖ ^ (n + 1))
    (lipG : ∀ z ∈ ball z₀ ρ, ‖g z - g z₀‖ ≤ Lg * ‖z - z₀‖) (gc : g z₀ = n * c)
    (inside : ∀ l ∈ closedBall (0 : ℂ) r, ψ l ∈ ball z₀ ρ)
    (linear : ∀ l ∈ closedBall (0 : ℂ) r, ‖ψ l - z₀‖ ≤ 2 * ‖l‖)
    (quadratic : ∀ l ∈ closedBall (0 : ℂ) r, ‖(ψ l - z₀) - l‖ ≤ K * ‖ψ l - z₀‖ ^ 2)
    (derivψ : ∀ l ∈ ball (0 : ℂ) r, l ≠ 0 → HasFDerivAt ψ (Lψ l) l)
    (closeψ : ∀ l ∈ ball (0 : ℂ) r, l ≠ 0 → ∀ w, ‖Lψ l w - w‖ ≤ κ * ‖l‖ * ‖w‖) :
    ∃ C₄ C₅ : ℝ, 0 ≤ C₄ ∧ 0 ≤ C₅ ∧
      (∀ l ∈ closedBall (0 : ℂ) r, |h (ψ l) - (c * l ^ n).re| ≤ C₄ * ‖l‖ ^ (n + 1)) ∧
      ∀ l ∈ ball (0 : ℂ) r, l ≠ 0 → ∃ Dl : ℂ →L[ℝ] ℝ, HasFDerivAt (fun y => h (ψ y)) Dl l ∧
        ∀ w, |Dl w - (w * (n * c * l ^ (n - 1))).re| ≤ C₅ * ‖l‖ ^ n * ‖w‖ := by
  set C₄ := (max C₃ 0 + ‖c‖ * n * K) * 2 ^ (n + 1) with hC₄
  have C₄0 : 0 ≤ C₄ := by
    have : (0 : ℝ) ≤ max C₃ 0 := le_max_right _ _
    positivity
  set κ' := max κ 0 with hκ'
  set Lg' := max Lg 0 with hLg'
  set Gb := ‖g z₀‖ + 2 * Lg' * r with hGb
  have Gb0 : 0 ≤ Gb := by
    have : (0 : ℝ) ≤ Lg' := le_max_right _ _
    positivity
  set C₅ := κ' * 2 ^ (n - 1) * Gb + ((n : ℝ) - 1) * K * 2 ^ n * Gb + 2 * Lg' with hC₅
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have C₅0 : 0 ≤ C₅ := by
    have : (0 : ℝ) ≤ κ' := le_max_right _ _
    have : (0 : ℝ) ≤ Lg' := le_max_right _ _
    have : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
    positivity
  refine ⟨C₄, C₅, C₄0, C₅0, ?_, ?_⟩
  · intro l hl
    have d1 := linear l hl
    have d2 := quadratic l hl
    have d3 := valueH (ψ l) (inside l hl)
    have d4 := norm_pow_sub_pow_le_of_le d1 (by linarith [norm_nonneg l] : ‖l‖ ≤ 2 * ‖l‖) n
    have e1 : (c * (ψ l - z₀) ^ n).re - (c * l ^ n).re = (c * ((ψ l - z₀) ^ n - l ^ n)).re := by
      rw [← Complex.sub_re, mul_sub]
    have e2 : |(c * ((ψ l - z₀) ^ n - l ^ n)).re| ≤
        ‖c‖ * (n * (2 * ‖l‖) ^ (n - 1) * (K * (2 * ‖l‖) ^ 2)) := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine d4.trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine d2.trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) d1 2) nonnegativeK
    have e3 : C₃ * ‖ψ l - z₀‖ ^ (n + 1) ≤ max C₃ 0 * (2 * ‖l‖) ^ (n + 1) :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) d1 _) (le_max_right _ _))
    have e4 : (2 * ‖l‖) ^ (n - 1) * (2 * ‖l‖) ^ 2 = (2 * ‖l‖) ^ (n + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have key : |h (ψ l) - (c * l ^ n).re| ≤
        |h (ψ l) - (c * (ψ l - z₀) ^ n).re| + |(c * ((ψ l - z₀) ^ n - l ^ n)).re| := by
      rw [← e1]
      calc |h (ψ l) - (c * l ^ n).re|
          = |(h (ψ l) - (c * (ψ l - z₀) ^ n).re) + ((c * (ψ l - z₀) ^ n).re - (c * l ^ n).re)| := by
            congr 1
            ring
        _ ≤ _ := abs_add_le _ _
    have e5 : ‖c‖ * (n * (2 * ‖l‖) ^ (n - 1) * (K * (2 * ‖l‖) ^ 2)) =
        ‖c‖ * n * K * ((2 * ‖l‖) ^ (n - 1) * (2 * ‖l‖) ^ 2) := by ring
    calc |h (ψ l) - (c * l ^ n).re|
        ≤ C₃ * ‖ψ l - z₀‖ ^ (n + 1) + ‖c‖ * (n * (2 * ‖l‖) ^ (n - 1) * (K * (2 * ‖l‖) ^ 2)) :=
          key.trans (add_le_add d3 e2)
      _ ≤ max C₃ 0 * (2 * ‖l‖) ^ (n + 1) + ‖c‖ * n * K * (2 * ‖l‖) ^ (n + 1) := by
          rw [e5, e4]
          linarith
      _ = C₄ * ‖l‖ ^ (n + 1) := by
          rw [hC₄, mul_pow]
          ring
  · intro l hl hl0
    have hlc : l ∈ closedBall (0 : ℂ) r := ball_subset_closedBall hl
    set z := ψ l with hz
    have zb : z ∈ ball z₀ ρ := inside l hlc
    have hD := derivH z zb
    have hψ := derivψ l hl hl0
    refine ⟨(realCoefficientDerivative ((z - z₀) ^ (n - 1) * g z)).comp (Lψ l), hD.comp l hψ, ?_⟩
    intro w
    set a := ‖l‖ with ha
    set A := ‖w‖ with hAw
    have a0 : 0 ≤ a := norm_nonneg l
    have A0 : 0 ≤ A := norm_nonneg w
    have ar : a ≤ r := by
      have := hlc
      rw [mem_closedBall, dist_zero_right] at this
      exact this
    have d1 : ‖z - z₀‖ ≤ 2 * a := linear l hlc
    have d2 : ‖(z - z₀) - l‖ ≤ K * ‖z - z₀‖ ^ 2 := quadratic l hlc
    set W := Lψ l w with hW
    set P := (z - z₀) ^ (n - 1) with hP
    set G' := g z with hG'
    have value : ((realCoefficientDerivative ((z - z₀) ^ (n - 1) * g z)).comp (Lψ l)) w =
        (W * (P * G')).re := by
      rw [ContinuousLinearMap.comp_apply, realCoefficientDerivative_apply]
    have target : (w * (n * c * l ^ (n - 1))).re = (w * (l ^ (n - 1) * g z₀)).re := by
      rw [gc]
      ring_nf
    rw [value, target]
    have κle : κ ≤ κ' := le_max_left _ _
    have κ'0 : 0 ≤ κ' := le_max_right _ _
    have Lgle : Lg ≤ Lg' := le_max_left _ _
    have Lg'0 : 0 ≤ Lg' := le_max_right _ _
    have bW : ‖W - w‖ ≤ κ' * a * A := by
      have := closeψ l hl hl0 w
      have mono : κ * a * A ≤ κ' * a * A := by
        have := mul_le_mul_of_nonneg_right κle (mul_nonneg a0 A0)
        nlinarith
      linarith
    have bP : ‖P‖ ≤ (2 * a) ^ (n - 1) := by
      rw [hP, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) d1 _
    have bG : ‖G'‖ ≤ Gb := by
      have lip := lipG z zb
      have step : ‖g z‖ ≤ ‖g z₀‖ + ‖g z - g z₀‖ := by
        have := norm_add_le (g z₀) (g z - g z₀)
        rwa [add_sub_cancel] at this
      have grow : Lg * ‖z - z₀‖ ≤ Lg' * (2 * r) := by
        have h1 : Lg * ‖z - z₀‖ ≤ Lg' * ‖z - z₀‖ := mul_le_mul_of_nonneg_right Lgle (norm_nonneg _)
        have h2 : ‖z - z₀‖ ≤ 2 * r := by linarith
        have h3 : Lg' * ‖z - z₀‖ ≤ Lg' * (2 * r) := mul_le_mul_of_nonneg_left h2 Lg'0
        linarith
      rw [hG', hGb]
      linarith
    have bPl : ‖P - l ^ (n - 1)‖ ≤ ((n : ℝ) - 1) * (2 * a) ^ (n - 2) * (K * (2 * a) ^ 2) := by
      have diff := norm_pow_sub_pow_le_of_le d1 (by linarith : ‖l‖ ≤ 2 * a) (n - 1)
      have cast : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have exponent : n - 1 - 1 = n - 2 := by omega
      rw [cast, exponent] at diff
      refine diff.trans ?_
      apply mul_le_mul_of_nonneg_left _ (by
        have : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
        positivity)
      exact d2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) d1 2)
        nonnegativeK)
    have bgz : ‖G' - g z₀‖ ≤ 2 * Lg' * a := by
      have lip := lipG z zb
      have h1 : Lg * ‖z - z₀‖ ≤ Lg' * ‖z - z₀‖ := mul_le_mul_of_nonneg_right Lgle (norm_nonneg _)
      have h3 : Lg' * ‖z - z₀‖ ≤ Lg' * (2 * a) := mul_le_mul_of_nonneg_left d1 Lg'0
      rw [hG']
      linarith
    have powA : a ^ n = a * a ^ (n - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have powB : (2 * a) ^ (n - 2) * (2 * a) ^ 2 = 2 ^ n * a ^ n := by
      rw [← pow_add, show n - 2 + 2 = n by omega, mul_pow]
    have powC : a ^ (n - 1) * a = a ^ n := by
      rw [← pow_succ, show n - 1 + 1 = n by omega]
    have powD : (2 * a) ^ (n - 1) = 2 ^ (n - 1) * a ^ (n - 1) := mul_pow 2 a (n - 1)
    have split : W * (P * G') - w * (l ^ (n - 1) * g z₀) =
        (W - w) * (P * G') + w * ((P - l ^ (n - 1)) * G') + w * (l ^ (n - 1) * (G' - g z₀)) := by
      ring
    have t1 : ‖(W - w) * (P * G')‖ ≤ κ' * 2 ^ (n - 1) * Gb * (a ^ n * A) := by
      rw [norm_mul, norm_mul]
      calc ‖W - w‖ * (‖P‖ * ‖G'‖) ≤ (κ' * a * A) * ((2 * a) ^ (n - 1) * Gb) := by
            apply mul_le_mul bW (mul_le_mul bP bG (norm_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ = κ' * 2 ^ (n - 1) * Gb * (a ^ n * A) := by
            rw [powD, powA]
            ring
    have t2 : ‖w * ((P - l ^ (n - 1)) * G')‖ ≤ ((n : ℝ) - 1) * K * 2 ^ n * Gb * (a ^ n * A) := by
      rw [norm_mul, norm_mul]
      have nonneg : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
      calc A * (‖P - l ^ (n - 1)‖ * ‖G'‖) ≤
            A * ((((n : ℝ) - 1) * (2 * a) ^ (n - 2) * (K * (2 * a) ^ 2)) * Gb) := by
            apply mul_le_mul_of_nonneg_left _ A0
            exact mul_le_mul bPl bG (norm_nonneg _) (by positivity)
        _ = ((n : ℝ) - 1) * K * Gb * A * ((2 * a) ^ (n - 2) * (2 * a) ^ 2) := by ring
        _ = ((n : ℝ) - 1) * K * 2 ^ n * Gb * (a ^ n * A) := by
            rw [powB]
            ring
    have t3 : ‖w * (l ^ (n - 1) * (G' - g z₀))‖ ≤ 2 * Lg' * (a ^ n * A) := by
      rw [norm_mul, norm_mul, norm_pow]
      calc A * (a ^ (n - 1) * ‖G' - g z₀‖) ≤ A * (a ^ (n - 1) * (2 * Lg' * a)) := by
            apply mul_le_mul_of_nonneg_left _ A0
            exact mul_le_mul_of_nonneg_left bgz (by positivity)
        _ = 2 * Lg' * (a ^ (n - 1) * a * A) := by ring
        _ = 2 * Lg' * (a ^ n * A) := by rw [powC]
    have total : ‖W * (P * G') - w * (l ^ (n - 1) * g z₀)‖ ≤ C₅ * a ^ n * A := by
      rw [split]
      have triangle : ‖(W - w) * (P * G') + w * ((P - l ^ (n - 1)) * G') +
          w * (l ^ (n - 1) * (G' - g z₀))‖ ≤ ‖(W - w) * (P * G')‖ +
          ‖w * ((P - l ^ (n - 1)) * G')‖ + ‖w * (l ^ (n - 1) * (G' - g z₀))‖ := norm_add₃_le
      have expand : C₅ * a ^ n * A = κ' * 2 ^ (n - 1) * Gb * (a ^ n * A) +
          ((n : ℝ) - 1) * K * 2 ^ n * Gb * (a ^ n * A) + 2 * Lg' * (a ^ n * A) := by
        rw [hC₅]
        ring
      rw [expand]
      linarith
    calc |(W * (P * G')).re - (w * (l ^ (n - 1) * g z₀)).re|
        = |(W * (P * G') - w * (l ^ (n - 1) * g z₀)).re| := by rw [Complex.sub_re]
      _ ≤ ‖W * (P * G') - w * (l ^ (n - 1) * g z₀)‖ := Complex.abs_re_le_norm _
      _ ≤ C₅ * a ^ n * A := total

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.branch_height_coefficient
#print axioms TwoAxisHelicoid.root_inverse_hasFDerivAt
#print axioms TwoAxisHelicoid.root_height_expansion
