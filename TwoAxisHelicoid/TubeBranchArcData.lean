import TwoAxisHelicoid.TubeBranchDoubleArc
import TwoAxisHelicoid.TubeBranchArcSmooth

/-!
# The Osserman double-arc construction as one data lemma

This file factors the construction behind `true_branch_double_arc` and
`true_branch_double_arc_transverse` into two pieces:

* `homogeneous_zero_arc`: pure analysis. Let `D` satisfy `D = Re(c' λⁿ) + O(|λ|^(n+1))` in C¹,
  with `c' ≠ 0`. Then `D` vanishes along a continuous arc `s ↦ s e^{iθ(s)}`, and its derivative
  in the angular direction `iλ` is positive there.
* `true_branch_root_data`: geometry at a true branch point. It supplies:
  * the inverse root coordinate `ψ`, continuous, injective and C^∞ away from `0`, with derivative
    within `1/2` of the identity;
  * `ω`;
  * the projection identity `(m+1)•P(X∘ψ − X z₀) = λ^(m+1)`;
  * smoothness of `X` along `ψ`;
  * the C¹ expansion of the height difference `D = h∘ψ − h∘ψ∘(ω·)`.

`true_branch_arc_data` combines them. Downstream lemmas (smoothness of the arc, straightening
charts, transversality) take this data, so the heavy construction is elaborated once.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology InnerProductSpace
open scoped Topology NNReal

/-- A continuous local inverse of a C^∞ map with injective derivative is C^∞. -/
theorem contDiffAt_of_local_left_inverse {ζ ψ : ℂ → ℂ} {l : ℂ} {D' : ℂ →L[ℝ] ℂ}
    (smooth : ContDiffAt ℝ (⊤ : ℕ∞) ζ (ψ l)) (hζ : HasFDerivAt ζ D' (ψ l))
    (injective : Function.Injective D') (continuousψ : ContinuousAt ψ l)
    (inverse : ∀ᶠ y in 𝓝 l, ζ (ψ y) = y) : ContDiffAt ℝ (⊤ : ℕ∞) ψ l := by
  let A : ℂ ≃L[ℝ] ℂ := (D'.toLinearMap.linearEquivOfInjective injective rfl).toContinuousLinearEquiv
  have coe : (A : ℂ →L[ℝ] ℂ) = D' := ContinuousLinearMap.ext fun v => rfl
  have hA : HasFDerivAt ζ (A : ℂ →L[ℝ] ℂ) (ψ l) := by rw [coe]; exact hζ
  have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  let G := smooth.localInverse hA hn
  have smoothG : ContDiffAt ℝ (⊤ : ℕ∞) G (ζ (ψ l)) := smooth.to_localInverse hA hn
  have left : ∀ᶠ p in 𝓝 (ψ l), G (ζ p) = p :=
    (smooth.hasStrictFDerivAt' hA hn).eventually_left_inverse
  have point : ζ (ψ l) = l := inverse.self_of_nhds
  have agree : ψ =ᶠ[𝓝 l] G := by
    filter_upwards [continuousψ.eventually left, inverse] with y hy hinv
    rw [hinv] at hy
    exact hy.symm
  rw [point] at smoothG
  exact smoothG.congr_of_eventuallyEq agree

set_option maxHeartbeats 1600000 in
/-- **A C¹-homogeneous function vanishes along a nondegenerate arc.** -/
theorem homogeneous_zero_arc {D : ℂ → ℝ} {c' : ℂ} {n : ℕ} (n2 : 2 ≤ n) (c'0 : c' ≠ 0)
    {r C₄ C₅ : ℝ} (positiveR : 0 < r) (C₄0 : 0 ≤ C₄) (C₅0 : 0 ≤ C₅)
    (D0 : ∀ l ∈ closedBall (0:ℂ) r, |D l - (c' * l ^ n).re| ≤ C₄ * ‖l‖ ^ (n + 1))
    (D1 : ∀ l ∈ ball (0:ℂ) r, l ≠ 0 → ∃ DD : ℂ →L[ℝ] ℝ, HasFDerivAt D DD l ∧
      ∀ w, |DD w - (w * (n * c' * l ^ (n - 1))).re| ≤ C₅ * ‖l‖ ^ n * ‖w‖) :
    ∃ t₁ > 0, t₁ ≤ r / 2 ∧ ∃ θ : ℝ → ℝ, ContinuousOn θ (Ioc 0 t₁) ∧
      ∀ s ∈ Ioc 0 t₁, D (branchPolar s (θ s)) = 0 ∧
        ∃ DD : ℂ →L[ℝ] ℝ, HasFDerivAt D DD (branchPolar s (θ s)) ∧
          0 < DD (branchPolar s (θ s) * I) := by
  have c'n : 0 < ‖c'‖ := norm_pos_iff.mpr c'0
  -- the polar profile
  set a : ℝ → ℝ := fun θ => (c' * exp ((n : ℂ) * θ * I)).re with ha
  set a' : ℝ → ℝ := fun θ => (c' * ((n : ℂ) * I) * exp ((n : ℂ) * θ * I)).re with ha'
  set u : ℂ := -I * (‖c'‖ : ℂ) / c' with hu
  have unorm : ‖u‖ = 1 := by
    rw [hu, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), div_self c'n.ne']
  have nR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have nC' : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  set θ₁ : ℝ := Complex.arg u / n with hθ₁
  have expθ₁ : exp ((n : ℂ) * θ₁ * I) = u := by
    have h1 : (n : ℂ) * (θ₁ : ℂ) = (Complex.arg u : ℂ) := by
      rw [hθ₁]
      push_cast
      field_simp
    rw [h1]
    have := Complex.norm_mul_exp_arg_mul_I u
    rw [unorm, Complex.ofReal_one, one_mul] at this
    exact this
  have atθ₁ : c' * exp ((n : ℂ) * θ₁ * I) = -I * (‖c'‖ : ℂ) := by
    rw [expθ₁, hu]
    field_simp
  set η : ℝ := Real.pi / (3 * n) with hη
  have ηpos : 0 < η := by positivity
  set α : ℝ := n * ‖c'‖ / 2 with hα
  have αpos : 0 < α := by positivity
  have shifted : ∀ θ : ℝ, c' * exp ((n : ℂ) * θ * I) =
      -I * (‖c'‖ : ℂ) * exp (((n * (θ - θ₁) : ℝ) : ℂ) * I) := by
    intro θ
    have split : (n : ℂ) * θ * I = (n : ℂ) * θ₁ * I + ((n * (θ - θ₁) : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [split, Complex.exp_add, ← mul_assoc, atθ₁]
  have zero : a θ₁ = 0 := by
    change (c' * exp ((n : ℂ) * θ₁ * I)).re = 0
    rw [atθ₁]
    simp
  have a'value : ∀ θ : ℝ, a' θ = n * ‖c'‖ * Real.cos (n * (θ - θ₁)) := by
    intro θ
    change (c' * ((n : ℂ) * I) * exp ((n : ℂ) * θ * I)).re = _
    have reorder : c' * ((n : ℂ) * I) * exp ((n : ℂ) * θ * I) =
        ((n : ℂ) * I) * (c' * exp ((n : ℂ) * θ * I)) := by ring
    rw [reorder, shifted θ]
    have simplify : (n : ℂ) * I * (-I * (‖c'‖ : ℂ) * exp (((n * (θ - θ₁) : ℝ) : ℂ) * I)) =
        ((n * ‖c'‖ : ℝ) : ℂ) * exp (((n * (θ - θ₁) : ℝ) : ℂ) * I) := by
      push_cast
      linear_combination (-(n : ℂ) * (‖c'‖ : ℂ) * exp (((n : ℂ) * ((θ : ℂ) - (θ₁ : ℂ))) * I)) *
        Complex.I_sq
    rw [simplify, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have steep : ∀ θ ∈ Icc (θ₁ - η) (θ₁ + η), α ≤ a' θ := by
    intro θ hθ
    rw [a'value θ]
    have range : |n * (θ - θ₁)| ≤ Real.pi / 3 := by
      rw [abs_le]
      have bound₁ : -(η) ≤ θ - θ₁ := by linarith [hθ.1]
      have bound₂ : θ - θ₁ ≤ η := by linarith [hθ.2]
      have nη : (n : ℝ) * η = Real.pi / 3 := by
        rw [hη]
        field_simp
      have u1 : (n : ℝ) * (θ - θ₁) ≤ n * η := mul_le_mul_of_nonneg_left bound₂ nR.le
      have u2 : (n : ℝ) * (-η) ≤ n * (θ - θ₁) := mul_le_mul_of_nonneg_left bound₁ nR.le
      constructor <;> linarith
    have cosBound : 1 / 2 ≤ Real.cos (n * (θ - θ₁)) := by
      rw [← Real.cos_abs, ← Real.cos_pi_div_three]
      apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) range
    rw [hα]
    have positive : 0 ≤ (n : ℝ) * ‖c'‖ := by positivity
    nlinarith
  have profileDeriv : ∀ θ ∈ Icc (θ₁ - η) (θ₁ + η), HasDerivAt a (a' θ) θ := by
    intro θ _
    have inner : HasDerivAt (fun w : ℂ => exp ((n : ℂ) * w * I))
        (exp ((n : ℂ) * θ * I) * ((n : ℂ) * I)) (θ : ℂ) := by
      have base := (((hasDerivAt_id (θ : ℂ)).const_mul (n : ℂ)).mul_const I).cexp
      exact base.congr_deriv (by simp)
    have real := (inner.comp_ofReal).const_mul c'
    have reals := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ real
    convert reals using 1
    · ext φ
      simp [ha]
    · change (c' * ((n : ℂ) * I) * exp ((n : ℂ) * θ * I)).re = _
      simp only [Complex.reCLM_apply]
      congr 1
      ring
  -- the polar height difference
  set t₀ : ℝ := r / 2 with ht₀
  have t₀pos : 0 < t₀ := by positivity
  set f : ℝ → ℝ → ℝ := fun t θ => D (branchPolar t θ) / t ^ n with hf
  have polarBall : ∀ t ∈ Ioc (0 : ℝ) t₀, ∀ θ : ℝ, branchPolar t θ ∈ ball (0 : ℂ) r := by
    intro t ht θ
    rw [mem_ball, dist_zero_right, branchPolar_norm ht.1.le]
    linarith [ht.2]
  have polarNe : ∀ t ∈ Ioc (0 : ℝ) t₀, ∀ θ : ℝ, branchPolar t θ ≠ 0 := by
    intro t ht θ zero
    have := branchPolar_norm ht.1.le θ
    rw [zero, norm_zero] at this
    exact ht.1.ne this
  have modelValue : ∀ t θ : ℝ, (c' * branchPolar t θ ^ n).re = t ^ n * a θ := by
    intro t θ
    rw [branchPolar_pow, mul_left_comm, Complex.re_ofReal_mul]
  have close : ∀ t ∈ Ioc (0 : ℝ) t₀, ∀ θ ∈ Icc (θ₁ - η) (θ₁ + η),
      |f t θ - a θ| ≤ C₄ * t := by
    intro t ht θ _
    have tn : 0 < t ^ n := pow_pos ht.1 n
    have bound := D0 (branchPolar t θ) (ball_subset_closedBall (polarBall t ht θ))
    rw [branchPolar_norm ht.1.le, modelValue] at bound
    change |D (branchPolar t θ) / t ^ n - a θ| ≤ C₄ * t
    have rewrite : D (branchPolar t θ) / t ^ n - a θ = (D (branchPolar t θ) - t ^ n * a θ) / t ^ n := by
      field_simp
    rw [rewrite, abs_div, abs_of_pos tn, div_le_iff₀ tn]
    calc |D (branchPolar t θ) - t ^ n * a θ| ≤ C₄ * t ^ (n + 1) := bound
      _ = C₄ * t * t ^ n := by ring
  have derivative : ∀ t ∈ Ioc (0 : ℝ) t₀, ∀ θ ∈ Icc (θ₁ - η) (θ₁ + η),
      ∃ d, HasDerivAt (f t) d θ ∧ |d - a' θ| ≤ C₅ * t := by
    intro t ht θ _
    have tn : 0 < t ^ n := pow_pos ht.1 n
    obtain ⟨DD, hDD, bDD⟩ := D1 (branchPolar t θ) (polarBall t ht θ) (polarNe t ht θ)
    have chain := hDD.comp_hasDerivAt θ (branchPolar_hasDerivAt t θ)
    have divided := chain.div_const (t ^ n)
    refine ⟨DD (branchPolar t θ * I) / t ^ n, divided, ?_⟩
    have bound := bDD (branchPolar t θ * I)
    rw [norm_mul, Complex.norm_I, mul_one, branchPolar_norm ht.1.le] at bound
    have modelDeriv : (branchPolar t θ * I * (n * c' * branchPolar t θ ^ (n - 1))).re =
        t ^ n * a' θ := by
      have power : branchPolar t θ * branchPolar t θ ^ (n - 1) = branchPolar t θ ^ n :=
        calc branchPolar t θ * branchPolar t θ ^ (n - 1) = branchPolar t θ ^ (n - 1 + 1) :=
              (pow_succ' (branchPolar t θ) (n - 1)).symm
          _ = branchPolar t θ ^ n := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
      have reorder : branchPolar t θ * I * (n * c' * branchPolar t θ ^ (n - 1)) =
          ((n : ℂ) * I) * c' * (branchPolar t θ * branchPolar t θ ^ (n - 1)) := by ring
      rw [reorder, power, branchPolar_pow]
      change _ = t ^ n * (c' * ((n : ℂ) * I) * exp ((n : ℂ) * θ * I)).re
      rw [← Complex.re_ofReal_mul]
      congr 1
      ring
    rw [modelDeriv] at bound
    have rewrite : DD (branchPolar t θ * I) / t ^ n - a' θ =
        (DD (branchPolar t θ * I) - t ^ n * a' θ) / t ^ n := by
      field_simp
    rw [rewrite, abs_div, abs_of_pos tn, div_le_iff₀ tn]
    calc |DD (branchPolar t θ * I) - t ^ n * a' θ| ≤ C₅ * t ^ n * t := bound
      _ = C₅ * t * t ^ n := by ring
  have jointly : ∀ t ∈ Ioc (0 : ℝ) t₀, ∀ θ ∈ Icc (θ₁ - η) (θ₁ + η),
      ContinuousWithinAt (fun p : ℝ × ℝ => f p.1 p.2)
        (Ioc 0 t₀ ×ˢ Icc (θ₁ - η) (θ₁ + η)) (t, θ) := by
    intro t ht θ _
    obtain ⟨DD, hDD, -⟩ := D1 (branchPolar t θ) (polarBall t ht θ) (polarNe t ht θ)
    have polarCont : Continuous (fun p : ℝ × ℝ => branchPolar p.1 p.2) :=
      (Complex.continuous_ofReal.comp continuous_fst).mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
    have Dcont : ContinuousAt D (branchPolar t θ) := hDD.continuousAt
    have numerator : ContinuousAt (fun p : ℝ × ℝ => D (branchPolar p.1 p.2)) (t, θ) :=
      ContinuousAt.comp (f := fun p : ℝ × ℝ => branchPolar p.1 p.2) (x := (t, θ)) Dcont
        polarCont.continuousAt
    have denominator : ContinuousAt (fun p : ℝ × ℝ => p.1 ^ n) (t, θ) :=
      (continuous_fst.pow n).continuousAt
    exact (numerator.div denominator (pow_pos ht.1 n).ne').continuousWithinAt
  obtain ⟨t₁, t₁pos, t₁t₀, θf, θcont, θprop⟩ := perturbed_simple_zero_arc ηpos αpos
    (by positivity : (0 : ℝ) ≤ C₄ + C₅) t₀pos zero profileDeriv steep
    (fun t ht θ hθ => (close t ht θ hθ).trans (by nlinarith [ht.1, C₅0]))
    (fun t ht θ hθ => by
      obtain ⟨d, hd, bd⟩ := derivative t ht θ hθ
      exact ⟨d, hd, bd.trans (by nlinarith [ht.1, C₄0])⟩)
    jointly
  -- shorten the arc so that the angular derivative stays positive
  set t₂ := min t₁ (α / (2 * C₅ + 1)) with ht₂
  have t₂pos : 0 < t₂ := lt_min t₁pos (by positivity)
  have t₂t₁ : t₂ ≤ t₁ := min_le_left _ _
  have t₂small : C₅ * t₂ ≤ α / 2 := by
    have h1 : t₂ ≤ α / (2 * C₅ + 1) := min_le_right _ _
    have h2 : t₂ * (2 * C₅ + 1) ≤ α := (le_div_iff₀ (by positivity)).mp h1
    nlinarith [t₂pos]
  have modelDerivAll : ∀ t θ : ℝ,
      (branchPolar t θ * I * (n * c' * branchPolar t θ ^ (n - 1))).re = t ^ n * a' θ := by
    intro t θ
    have power : branchPolar t θ * branchPolar t θ ^ (n - 1) = branchPolar t θ ^ n :=
      calc branchPolar t θ * branchPolar t θ ^ (n - 1) = branchPolar t θ ^ (n - 1 + 1) :=
            (pow_succ' (branchPolar t θ) (n - 1)).symm
        _ = branchPolar t θ ^ n := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have reorder : branchPolar t θ * I * (n * c' * branchPolar t θ ^ (n - 1)) =
        ((n : ℂ) * I) * c' * (branchPolar t θ * branchPolar t θ ^ (n - 1)) := by ring
    rw [reorder, power, branchPolar_pow]
    change _ = t ^ n * (c' * ((n : ℂ) * I) * exp ((n : ℂ) * θ * I)).re
    rw [← Complex.re_ofReal_mul]
    congr 1
    ring
  refine ⟨t₂, t₂pos, t₂t₁.trans t₁t₀, θf, θcont.mono (Ioc_subset_Ioc_right t₂t₁), ?_⟩
  intro s hs
  have hsIoc : s ∈ Ioc (0 : ℝ) t₁ := ⟨hs.1, hs.2.trans t₂t₁⟩
  have hsIoc₀ : s ∈ Ioc (0 : ℝ) t₀ := ⟨hs.1, (hs.2.trans t₂t₁).trans t₁t₀⟩
  obtain ⟨member, fzero, -⟩ := θprop s hsIoc
  have sn : 0 < s ^ n := pow_pos hs.1 n
  have heightZero : D (branchPolar s (θf s)) = 0 := by
    change D (branchPolar s (θf s)) / s ^ n = 0 at fzero
    rcases div_eq_zero_iff.mp fzero with h0 | h0
    · exact h0
    · exact absurd h0 sn.ne'
  refine ⟨heightZero, ?_⟩
  obtain ⟨DD, hDD, bDD⟩ := D1 (branchPolar s (θf s)) (polarBall s hsIoc₀ (θf s))
    (polarNe s hsIoc₀ (θf s))
  refine ⟨DD, hDD, ?_⟩
  have bound := bDD (branchPolar s (θf s) * I)
  rw [norm_mul, Complex.norm_I, mul_one, branchPolar_norm hs.1.le] at bound
  rw [modelDerivAll s (θf s)] at bound
  have steepS := steep (θf s) (Ioo_subset_Icc_self member)
  have small' : C₅ * s ≤ α / 2 := by
    have := mul_le_mul_of_nonneg_left hs.2 C₅0
    linarith
  have lower : s ^ n * α ≤ s ^ n * a' (θf s) := mul_le_mul_of_nonneg_left steepS sn.le
  have upper : C₅ * s ^ n * s ≤ s ^ n * (α / 2) := by
    have := mul_le_mul_of_nonneg_left small' sn.le
    nlinarith
  rw [abs_le] at bound
  nlinarith [bound.1]

set_option maxHeartbeats 1600000 in
/-- **The geometric data at a true branch point.** -/
theorem true_branch_root_data {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ}
    (harmonic : ∀ᶠ z in 𝓝 z₀, ∀ j, HarmonicAt (fun w => X w j) z)
    {m : ℕ} {Ψ : ℂ → Fin 3 → ℂ} (anΨ : AnalyticAt ℂ Ψ z₀) (Ψ0 : Ψ z₀ ≠ 0)
    (nullΨ : ComplexNull (Ψ z₀))
    (fac : ∀ᶠ z in 𝓝 z₀, immersionComplexCoefficient X z = (z - z₀) ^ m • Ψ z)
    {k : ℕ} {g : ℂ → ℂ} (ang : AnalyticAt ℂ g z₀) (g0 : g z₀ ≠ 0)
    (facν : ∀ᶠ z in 𝓝 z₀, ∑ j, (nullFrameNormal (Ψ z₀) j : ℂ) * Ψ z j = (z - z₀) ^ k * g z)
    (htrue : ¬ (m + 1) ∣ (m + k + 1)) :
    ∃ (r : ℝ) (ψ : ℂ → ℂ) (Lψ : ℂ → ℂ →L[ℝ] ℂ) (ω c' : ℂ) (C₄ C₅ : ℝ),
      0 < r ∧ ω ^ (m + 1) = 1 ∧ ω ≠ 1 ∧ ‖ω‖ = 1 ∧ c' ≠ 0 ∧ 0 ≤ C₄ ∧ 0 ≤ C₅ ∧
      ψ 0 = z₀ ∧ ContinuousOn ψ (closedBall 0 r) ∧ InjOn ψ (closedBall 0 r) ∧
      (∀ l ∈ closedBall (0:ℂ) r, ‖ψ l - z₀‖ ≤ 2 * ‖l‖) ∧
      (∀ l ∈ ball (0:ℂ) r, l ≠ 0 → HasFDerivAt ψ (Lψ l) l ∧ ∀ w, ‖Lψ l w - w‖ ≤ ‖w‖ / 2) ∧
      (∀ l ∈ ball (0:ℂ) r, l ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) ψ l) ∧
      (∀ l ∈ closedBall (0:ℂ) r, ContDiffAt ℝ (⊤ : ℕ∞) X (ψ l)) ∧
      (∀ l ∈ closedBall (0:ℂ) r,
        ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X (ψ l) - X z₀) = l ^ (m+1)) ∧
      (∀ l ∈ closedBall (0:ℂ) r,
        |(branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ l) -
            branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ (ω * l))) -
          (c' * l ^ (m + k + 1)).re| ≤ C₄ * ‖l‖ ^ (m + k + 1 + 1)) ∧
      ∀ l ∈ ball (0:ℂ) r, l ≠ 0 → ∃ DD : ℂ →L[ℝ] ℝ,
        HasFDerivAt (fun y => branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ y) -
          branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ (ω * y))) DD l ∧
        ∀ w, |DD w - (w * (((m + k + 1 : ℕ) : ℂ) * c' * l ^ (m + k + 1 - 1))).re| ≤
          C₅ * ‖l‖ ^ (m + k + 1) * ‖w‖ := by
  set n := m + k + 1 with hn
  have hm : 1 ≤ m := by
    by_contra small
    push Not at small
    have zero : m = 0 := by omega
    apply htrue
    rw [zero]
    exact one_dvd _
  have n2 : 2 ≤ n := by omega
  -- the normal form remainder and the projection estimates
  have diffX : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ X z := harmonic.mono fun z hz =>
    (analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (hz j)).differentiableAt
  obtain ⟨C, rem⟩ := harmonic_power_normal_form diffX anΨ fac
  obtain ⟨C₁, C₂, est⟩ := branch_projection_estimates harmonic anΨ Ψ0 nullΨ fac rem
  obtain ⟨ρ, ρpos, K, K0, ζ0, hpow, quad, approx, inj, surj, -⟩ := branch_root_of_estimates
    (F := fun z => ((m:ℝ)+1)•nullFrameProjection (Ψ z₀) (X z-X z₀))
    (D := fun z => ((m:ℝ)+1)•(nullFrameProjection (Ψ z₀)).comp
      (nullRealDerivative (immersionComplexCoefficient X z))) est
  set F : ℂ → ℂ := fun z => ((m:ℝ)+1)•nullFrameProjection (Ψ z₀) (X z-X z₀) with hF
  set ζ := branchRootCoordinate F z₀ m with hζ
  set ν := nullFrameNormal (Ψ z₀) with hν
  set h := branchHeight X z₀ ν with hh
  -- the height expansion, its derivative, and the Lipschitz bound on `g`
  obtain ⟨C₃, height⟩ := branch_height_expansion harmonic ν fac ang facν
  have deriv := branch_height_coefficient harmonic ν fac facν
  obtain ⟨Lg, hLg⟩ := ang.differentiableAt.hasFDerivAt.isBigO_sub.bound
  set c : ℂ := (((m + k : ℕ) : ℂ) + 1)⁻¹ * g z₀ with hc
  have nC : ((n : ℕ) : ℂ) = ((m + k : ℕ) : ℂ) + 1 := by rw [hn]; push_cast; ring
  have nC0 : ((m + k : ℕ) : ℂ) + 1 ≠ 0 := by
    rw [← nC]
    exact_mod_cast (by omega : n ≠ 0)
  have gc : g z₀ = (n : ℂ) * c := by
    rw [hc, nC]
    field_simp
  have c0 : c ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (inv_ne_zero nC0) g0
  set κ₀ := 5 * (C₂ + ((m : ℝ) + 1) * C₁) + 3 * C₁ with hκ₀
  obtain ⟨r₁, r₁pos, hr₁⟩ := Metric.eventually_nhds_iff.mp (est.and (height.and (deriv.and (hLg.and harmonic))))
  -- the working radius
  set ε := min (ρ / 2) (min (r₁ / 2) (min (1 / (2 * (|C₁| + 1))) (1 / (4 * (|κ₀| + 1)))))
    with hε
  have εpos : 0 < ε := lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (by positivity)))
  have ερ : ε < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have εr₁ : ε < r₁ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have εC₁ : ε ≤ 1 / (2 * (|C₁| + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have εκ : ε ≤ 1 / (4 * (|κ₀| + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the inverse root coordinate
  obtain ⟨ψ, ψcont, hψ⟩ := branch_root_inverse approx ερ (surj ε εpos.le ερ)
  have half : ((1/2 : ℝ≥0) : ℝ) = 1/2 := by rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  have hsub : closedBall z₀ ε ⊆ ball z₀ ρ := closedBall_subset_ball ερ
  have pre : ∀ l ∈ closedBall (0:ℂ) (ε/2), ψ l ∈ ball z₀ ρ ∧ dist (ψ l) z₀ < r₁ ∧
      ζ (ψ l) = l ∧ ‖ψ l - z₀‖ ≤ 2 * ‖l‖ ∧ ‖(ψ l - z₀) - l‖ ≤ K * ‖ψ l - z₀‖ ^ 2 ∧
      dist (ψ l) z₀ ≤ ε := by
    intro l hl
    obtain ⟨hmem, hζl⟩ := hψ l hl
    have hball : ψ l ∈ ball z₀ ρ := hsub hmem
    have hd : dist (ψ l) z₀ ≤ ε := hmem
    refine ⟨hball, lt_of_le_of_lt hd εr₁, hζl, ?_, ?_, hd⟩
    · have ha := approx (ψ l) hball z₀ (mem_ball_self ρpos)
      rw [ζ0, sub_zero, ContinuousLinearMap.id_apply, half, hζl] at ha
      have h2 := norm_sub_norm_le (ψ l - z₀) l
      rw [norm_sub_rev (ψ l - z₀) l] at h2
      linarith
    · have hq := quad (ψ l) hball
      rw [hζl, norm_sub_rev l (ψ l - z₀)] at hq
      exact hq
  have ψ0 : ψ 0 = z₀ := by
    have p0 := pre 0 (mem_closedBall_self (by linarith))
    apply inj p0.1 (mem_ball_self ρpos)
    rw [p0.2.2.1, ζ0]
  -- derivative of the inverse root coordinate
  have derivExists : ∀ l : ℂ, ∃ L : ℂ →L[ℝ] ℂ, l ∈ ball (0:ℂ) (ε/2) → l ≠ 0 →
      HasFDerivAt ψ L l ∧ ∀ w, ‖L w - w‖ ≤ (4 * |κ₀|) * ‖l‖ * ‖w‖ := by
    intro l
    by_cases hl : l ∈ ball (0:ℂ) (ε/2) ∧ l ≠ 0
    · obtain ⟨hlb, hl0⟩ := hl
      have hlc : l ∈ closedBall (0:ℂ) (ε/2) := ball_subset_closedBall hlb
      obtain ⟨-, hr, hζl, d1, -, hd⟩ := pre l hlc
      have hz : ψ l ≠ z₀ := by
        intro equal
        apply hl0
        rw [← hζl, equal, ζ0]
      obtain ⟨hE, hD, hDv⟩ := (hr₁ hr).1
      have hsmall : C₁ * ‖ψ l - z₀‖ ≤ 1 / 2 := by
        have bound : ‖ψ l - z₀‖ ≤ ε := by rw [← dist_eq_norm]; exact hd
        have h1 : C₁ * ‖ψ l - z₀‖ ≤ |C₁| * ε :=
          mul_le_mul (le_abs_self C₁) bound (norm_nonneg _) (abs_nonneg _)
        have h2 : |C₁| * ε ≤ |C₁| * (1 / (2 * (|C₁| + 1))) :=
          mul_le_mul_of_nonneg_left εC₁ (abs_nonneg _)
        have h3 : |C₁| * (1 / (2 * (|C₁| + 1))) ≤ 1 / 2 := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          nlinarith [abs_nonneg C₁]
        linarith
      obtain ⟨D', hζD, hD'⟩ := branchRootCoordinate_hasFDerivAt hz hD hDv hE hsmall
      have closeD : ∀ v, ‖D' v - v‖ ≤ (κ₀ * ‖ψ l - z₀‖) * ‖v‖ := by
        intro v
        have := hD' v
        rw [← hκ₀] at this
        linarith [this]
      have smallD : κ₀ * ‖ψ l - z₀‖ ≤ 1 / 2 := by
        have bound : ‖ψ l - z₀‖ ≤ ε := by rw [← dist_eq_norm]; exact hd
        have h1 : κ₀ * ‖ψ l - z₀‖ ≤ |κ₀| * ε :=
          mul_le_mul (le_abs_self κ₀) bound (norm_nonneg _) (abs_nonneg _)
        have h2 : |κ₀| * ε ≤ |κ₀| * (1 / (4 * (|κ₀| + 1))) :=
          mul_le_mul_of_nonneg_left εκ (abs_nonneg _)
        have h3 : |κ₀| * (1 / (4 * (|κ₀| + 1))) ≤ 1 / 2 := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          nlinarith [abs_nonneg κ₀]
        linarith
      have ballNhds : closedBall (0:ℂ) (ε/2) ∈ 𝓝 l :=
        mem_of_superset (isOpen_ball.mem_nhds hlb) ball_subset_closedBall
      have inverse : ∀ᶠ y in 𝓝 l, ζ (ψ y) = y := by
        filter_upwards [ballNhds] with y hy
        exact (hψ y hy).2
      obtain ⟨L, hL, closeL⟩ := root_inverse_hasFDerivAt hζD closeD smallD
        (ψcont.continuousAt ballNhds) inverse
      refine ⟨L, fun _ _ => ⟨hL, fun w => ?_⟩⟩
      have bound := closeL w
      have step : 2 * (κ₀ * ‖ψ l - z₀‖) * ‖w‖ ≤ (4 * |κ₀|) * ‖l‖ * ‖w‖ := by
        have h1 : κ₀ * ‖ψ l - z₀‖ ≤ |κ₀| * (2 * ‖l‖) :=
          mul_le_mul (le_abs_self κ₀) d1 (norm_nonneg _) (abs_nonneg _)
        nlinarith [norm_nonneg w]
      linarith
    · exact ⟨0, fun hlb hl0 => absurd ⟨hlb, hl0⟩ hl⟩
  choose Lψ hLψ using derivExists
  -- the C¹ expansion of `h ∘ ψ`
  have expansion := root_height_expansion (h := h) (g := g) (ψ := ψ) (Lψ := Lψ) (z₀ := z₀)
    (c := c) (n := n) n2 (ρ := r₁) (r := ε / 2) (K := K) (κ := 4 * |κ₀|) (C₃ := C₃) (Lg := Lg)
    (by linarith) K0
    (fun z hz => by
      have data := (hr₁ hz).2.2.1
      have exponent : n - 1 = m + k := by omega
      rw [exponent]
      exact data)
    (fun z hz => by
      have data := (hr₁ hz).2.1
      have exponent : n + 1 = m + k + 1 + 1 := by omega
      rw [exponent]
      exact data)
    (fun z hz => (hr₁ hz).2.2.2.1) gc
    (fun l hl => by
      have p := pre l hl
      exact p.2.1)
    (fun l hl => (pre l hl).2.2.2.1) (fun l hl => (pre l hl).2.2.2.2.1)
    (fun l hl hl0 => (hLψ l hl hl0).1) (fun l hl hl0 => (hLψ l hl hl0).2)
  obtain ⟨C₄, C₅, C₄0, C₅0, valueHψ, derivHψ⟩ := expansion
  -- the root of unity and the height difference
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω (m+1) :=
    ⟨_, Complex.isPrimitiveRoot_exp (m+1) (Nat.succ_ne_zero m)⟩
  have ωn : ω ^ n ≠ 1 := fun h1 => htrue ((hω.pow_eq_one_iff_dvd n).mp h1)
  have ωnorm : ‖ω‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg ω) (Nat.succ_ne_zero m)).mp
    (by rw [← norm_pow, hω.pow_eq_one, norm_one])
  have ω1 : ω ≠ 1 := by
    rintro rfl
    exact ωn (one_pow n)
  have ω0 : ω ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at ωnorm
    exact zero_ne_one ωnorm
  set c' := c * (1 - ω ^ n) with hc'
  have c'0 : c' ≠ 0 := mul_ne_zero c0 (sub_ne_zero.mpr (Ne.symm ωn))
  have c'n : 0 < ‖c'‖ := norm_pos_iff.mpr c'0
  set D : ℂ → ℝ := fun l => h (ψ l) - h (ψ (ω * l)) with hD
  have ωball : ∀ l ∈ closedBall (0:ℂ) (ε/2), ω * l ∈ closedBall (0:ℂ) (ε/2) := by
    intro l hl
    rw [mem_closedBall, dist_zero_right, norm_mul, ωnorm, one_mul]
    rw [mem_closedBall, dist_zero_right] at hl
    exact hl
  have ωballOpen : ∀ l ∈ ball (0:ℂ) (ε/2), ω * l ∈ ball (0:ℂ) (ε/2) := by
    intro l hl
    rw [mem_ball, dist_zero_right, norm_mul, ωnorm, one_mul]
    rw [mem_ball, dist_zero_right] at hl
    exact hl
  have D0 : ∀ l ∈ closedBall (0:ℂ) (ε/2), |D l - (c' * l ^ n).re| ≤ 2 * C₄ * ‖l‖ ^ (n + 1) := by
    intro l hl
    have e1 := valueHψ l hl
    have e2 := valueHψ (ω * l) (ωball l hl)
    rw [norm_mul, ωnorm, one_mul] at e2
    have e3 : (c * l ^ n).re - (c * (ω * l) ^ n).re = (c' * l ^ n).re := by
      rw [← Complex.sub_re, hc']
      congr 1
      ring
    have a1 := abs_le.mp e1
    have a2 := abs_le.mp e2
    change |h (ψ l) - h (ψ (ω * l)) - (c' * l ^ n).re| ≤ 2 * C₄ * ‖l‖ ^ (n + 1)
    rw [abs_le]
    constructor <;> linarith
  have D1 : ∀ l ∈ ball (0:ℂ) (ε/2), l ≠ 0 → ∃ DD : ℂ →L[ℝ] ℝ, HasFDerivAt D DD l ∧
      ∀ w, |DD w - (w * (n * c' * l ^ (n - 1))).re| ≤ 2 * C₅ * ‖l‖ ^ n * ‖w‖ := by
    intro l hl hl0
    obtain ⟨Dl, hDl, bl⟩ := derivHψ l hl hl0
    have hωl : ω * l ≠ 0 := mul_ne_zero ω0 hl0
    obtain ⟨Dω, hDω, bω⟩ := derivHψ (ω * l) (ωballOpen l hl) hωl
    have mulω : HasFDerivAt (fun y : ℂ => ω * y) (ω • ContinuousLinearMap.id ℝ ℂ) l :=
      (hasFDerivAt_id (𝕜 := ℝ) l).const_mul ω
    have composite : HasFDerivAt (fun y => h (ψ (ω * y))) (Dω.comp (ω • ContinuousLinearMap.id ℝ ℂ)) l :=
      hDω.comp l mulω
    refine ⟨Dl - Dω.comp (ω • ContinuousLinearMap.id ℝ ℂ), hDl.sub composite, ?_⟩
    intro w
    have e1 := bl w
    have e2 := bω (ω * w)
    rw [norm_mul, ωnorm, one_mul, norm_mul, ωnorm, one_mul] at e2
    have apply : (Dl - Dω.comp (ω • ContinuousLinearMap.id ℝ ℂ)) w = Dl w - Dω (ω * w) := by
      simp [smul_eq_mul]
    have target : (w * (n * c' * l ^ (n - 1))).re =
        (w * (n * c * l ^ (n - 1))).re - (ω * w * (n * c * (ω * l) ^ (n - 1))).re := by
      rw [← Complex.sub_re, hc']
      congr 1
      have power : ω * ω ^ (n - 1) = ω ^ n :=
        calc ω * ω ^ (n - 1) = ω ^ (n - 1 + 1) := (pow_succ' ω (n - 1)).symm
          _ = ω ^ n := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
      rw [mul_pow]
      linear_combination (↑n * c * w * l ^ (n - 1)) * power
    rw [apply, target]
    have a1 := abs_le.mp e1
    have a2 := abs_le.mp e2
    rw [abs_le]
    constructor <;> linarith
  -- smoothness of the sheets and of the inverse root coordinate
  have Xsmooth : ∀ l ∈ closedBall (0:ℂ) (ε/2), ContDiffAt ℝ (⊤ : ℕ∞) X (ψ l) := by
    intro l hl
    have harmonicAt := (hr₁ (pre l hl).2.1).2.2.2.2
    exact (analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (harmonicAt j)).contDiffAt
  have ψsmooth : ∀ l ∈ ball (0:ℂ) (ε/2), l ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) ψ l := by
    intro l hlb hl0
    have hlc : l ∈ closedBall (0:ℂ) (ε/2) := ball_subset_closedBall hlb
    obtain ⟨-, hr, hζl, -, -, hd⟩ := pre l hlc
    have hz : ψ l ≠ z₀ := by
      intro equal
      apply hl0
      rw [← hζl, equal, ζ0]
    obtain ⟨hE, hD, hDv⟩ := (hr₁ hr).1
    have hsmall : C₁ * ‖ψ l - z₀‖ ≤ 1 / 2 := by
      have bound : ‖ψ l - z₀‖ ≤ ε := by rw [← dist_eq_norm]; exact hd
      have h1 : C₁ * ‖ψ l - z₀‖ ≤ |C₁| * ε :=
        mul_le_mul (le_abs_self C₁) bound (norm_nonneg _) (abs_nonneg _)
      have h2 : |C₁| * ε ≤ |C₁| * (1 / (2 * (|C₁| + 1))) :=
        mul_le_mul_of_nonneg_left εC₁ (abs_nonneg _)
      have h3 : |C₁| * (1 / (2 * (|C₁| + 1))) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        nlinarith [abs_nonneg C₁]
      linarith
    obtain ⟨D', hζD, hD'⟩ := branchRootCoordinate_hasFDerivAt hz hD hDv hE hsmall
    have injD' : Function.Injective D' := by
      rw [injective_iff_map_eq_zero]
      intro v zero
      have bound := hD' v
      rw [zero, zero_sub, norm_neg] at bound
      have smallκ : (5 * (C₂ + ((m : ℝ) + 1) * C₁) + 3 * C₁) * ‖ψ l - z₀‖ ≤ 1 / 2 := by
        rw [← hκ₀]
        have bound' : ‖ψ l - z₀‖ ≤ ε := by rw [← dist_eq_norm]; exact hd
        have h1 : κ₀ * ‖ψ l - z₀‖ ≤ |κ₀| * ε :=
          mul_le_mul (le_abs_self κ₀) bound' (norm_nonneg _) (abs_nonneg _)
        have h2 : |κ₀| * ε ≤ |κ₀| * (1 / (4 * (|κ₀| + 1))) :=
          mul_le_mul_of_nonneg_left εκ (abs_nonneg _)
        have h3 : |κ₀| * (1 / (4 * (|κ₀| + 1))) ≤ 1 / 2 := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          nlinarith [abs_nonneg κ₀]
        linarith
      have : ‖v‖ ≤ (1 / 2) * ‖v‖ := bound.trans (by
        nlinarith [norm_nonneg v, mul_le_mul_of_nonneg_right smallκ (norm_nonneg v)])
      exact norm_le_zero_iff.mp (by linarith [norm_nonneg v])
    have harmonicAt := (hr₁ hr).2.2.2.2
    have smoothX : ContDiffAt ℝ (⊤ : ℕ∞) X (ψ l) :=
      (analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (harmonicAt j)).contDiffAt
    have smoothF : ContDiffAt ℝ (⊤ : ℕ∞) F (ψ l) :=
      ((nullFrameProjection (Ψ z₀)).contDiff.contDiffAt.comp (ψ l)
        (smoothX.sub contDiffAt_const)).const_smul ((m:ℝ)+1)
    have slit : 1 + branchRootError F z₀ m (ψ l) ∈ slitPlane := by
      have e := (branchRootError_norm_le (F := F) (z := ψ l) hE).trans hsmall
      rw [mem_slitPlane_iff]
      left
      have re := Complex.abs_re_le_norm (branchRootError F z₀ m (ψ l))
      rw [abs_le] at re
      simp only [Complex.add_re, Complex.one_re]
      linarith [re.1]
    have smoothζ := branchRootCoordinate_contDiffAt hz smoothF slit
    have ballNhds : closedBall (0:ℂ) (ε/2) ∈ 𝓝 l :=
      mem_of_superset (isOpen_ball.mem_nhds hlb) ball_subset_closedBall
    have inverse : ∀ᶠ y in 𝓝 l, ζ (ψ y) = y := by
      filter_upwards [ballNhds] with y hy
      exact (hψ y hy).2
    exact contDiffAt_of_local_left_inverse smoothζ hζD injD' (ψcont.continuousAt ballNhds) inverse
  have projection : ∀ l ∈ closedBall (0:ℂ) (ε/2),
      ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X (ψ l) - X z₀) = l ^ (m+1) := by
    intro l hl
    have p := pre l hl
    rw [hpow _ p.1, p.2.2.1]
  have ψinj : InjOn ψ (closedBall (0:ℂ) (ε/2)) := by
    intro l hl l' hl' equal
    rw [← (pre l hl).2.2.1, ← (pre l' hl').2.2.1, equal]
  have halfBound : ∀ l ∈ ball (0:ℂ) (ε/2), l ≠ 0 →
      HasFDerivAt ψ (Lψ l) l ∧ ∀ w, ‖Lψ l w - w‖ ≤ ‖w‖ / 2 := by
    intro l hl hl0
    obtain ⟨hL, closeL⟩ := hLψ l hl hl0
    refine ⟨hL, fun w => (closeL w).trans ?_⟩
    have hlnorm : ‖l‖ ≤ ε / 2 := by
      have := hl
      rw [mem_ball, dist_zero_right] at this
      exact this.le
    have h1 : (4 * |κ₀|) * ‖l‖ ≤ (4 * |κ₀|) * (ε / 2) :=
      mul_le_mul_of_nonneg_left hlnorm (by positivity)
    have h2 : |κ₀| * ε ≤ |κ₀| * (1 / (4 * (|κ₀| + 1))) :=
      mul_le_mul_of_nonneg_left εκ (abs_nonneg _)
    have h3 : |κ₀| * (1 / (4 * (|κ₀| + 1))) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg κ₀]
    have h4 : (4 * |κ₀|) * ‖l‖ ≤ 1 / 2 := by nlinarith
    nlinarith [norm_nonneg w]
  refine ⟨ε / 2, ψ, Lψ, ω, c', 2 * C₄, 2 * C₅, by positivity, hω.pow_eq_one, ω1, ωnorm, c'0,
    by positivity, by positivity, ψ0, ψcont, ψinj, fun l hl => (pre l hl).2.2.2.1, halfBound,
    ψsmooth, Xsmooth, projection, D0, D1⟩

/-- **The Osserman double-arc data at a true branch point.** -/
theorem true_branch_arc_data {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ}
    (harmonic : ∀ᶠ z in 𝓝 z₀, ∀ j, HarmonicAt (fun w => X w j) z)
    {m : ℕ} {Ψ : ℂ → Fin 3 → ℂ} (anΨ : AnalyticAt ℂ Ψ z₀) (Ψ0 : Ψ z₀ ≠ 0)
    (nullΨ : ComplexNull (Ψ z₀))
    (fac : ∀ᶠ z in 𝓝 z₀, immersionComplexCoefficient X z = (z - z₀) ^ m • Ψ z)
    {k : ℕ} {g : ℂ → ℂ} (ang : AnalyticAt ℂ g z₀) (g0 : g z₀ ≠ 0)
    (facν : ∀ᶠ z in 𝓝 z₀, ∑ j, (nullFrameNormal (Ψ z₀) j : ℂ) * Ψ z j = (z - z₀) ^ k * g z)
    (htrue : ¬ (m + 1) ∣ (m + k + 1)) :
    ∃ (r : ℝ) (ψ : ℂ → ℂ) (Lψ : ℂ → ℂ →L[ℝ] ℂ) (ω : ℂ) (t₁ : ℝ) (θ : ℝ → ℝ),
      0 < r ∧ 0 < t₁ ∧ t₁ ≤ r / 2 ∧ ω ^ (m + 1) = 1 ∧ ω ≠ 1 ∧ ‖ω‖ = 1 ∧
      ψ 0 = z₀ ∧ ContinuousOn ψ (closedBall 0 r) ∧ InjOn ψ (closedBall 0 r) ∧
      (∀ l ∈ closedBall (0:ℂ) r, ‖ψ l - z₀‖ ≤ 2 * ‖l‖) ∧
      (∀ l ∈ ball (0:ℂ) r, l ≠ 0 → HasFDerivAt ψ (Lψ l) l ∧ ∀ w, ‖Lψ l w - w‖ ≤ ‖w‖ / 2) ∧
      (∀ l ∈ ball (0:ℂ) r, l ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) ψ l) ∧
      (∀ l ∈ closedBall (0:ℂ) r, ContDiffAt ℝ (⊤ : ℕ∞) X (ψ l)) ∧
      (∀ l ∈ closedBall (0:ℂ) r,
        ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X (ψ l) - X z₀) = l ^ (m+1)) ∧
      ContinuousOn θ (Ioc 0 t₁) ∧
      ∀ s ∈ Ioc 0 t₁,
        branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ (branchPolar s (θ s))) -
          branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ (ω * branchPolar s (θ s))) = 0 ∧
        ∃ DD : ℂ →L[ℝ] ℝ,
          HasFDerivAt (fun y => branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ y) -
            branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ (ω * y))) DD (branchPolar s (θ s)) ∧
          0 < DD (branchPolar s (θ s) * I) := by
  obtain ⟨r, ψ, Lψ, ω, c', C₄, C₅, rpos, ωpow, ω1, ωnorm, c'0, C₄0, C₅0, ψ0, ψcont, ψinj, ψnear,
    ψderiv, ψsmooth, Xsmooth, projection, D0, D1⟩ :=
    true_branch_root_data harmonic anΨ Ψ0 nullΨ fac ang g0 facν htrue
  have hm : 1 ≤ m := by
    by_contra small
    push Not at small
    have zero : m = 0 := by omega
    apply htrue
    rw [zero]
    exact one_dvd _
  obtain ⟨t₁, t₁pos, t₁r, θ, θcont, θprop⟩ := homogeneous_zero_arc (n := m + k + 1) (by omega) c'0
    rpos C₄0 C₅0 D0 D1
  exact ⟨r, ψ, Lψ, ω, t₁, θ, rpos, t₁pos, t₁r, ωpow, ω1, ωnorm, ψ0, ψcont, ψinj, ψnear, ψderiv,
    ψsmooth, Xsmooth, projection, θcont, θprop⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.contDiffAt_of_local_left_inverse
#print axioms TwoAxisHelicoid.homogeneous_zero_arc
#print axioms TwoAxisHelicoid.true_branch_root_data
#print axioms TwoAxisHelicoid.true_branch_arc_data
