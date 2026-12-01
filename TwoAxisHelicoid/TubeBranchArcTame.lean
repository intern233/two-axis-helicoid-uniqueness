import TwoAxisHelicoid.TubeBranchArcGeneral

/-!
# The Osserman arc data, exported: the root coordinate along the arcs, and the angle at `0`

The two producers of `OssermanArcDatum`, `true_branch_double_arc_charts` (non-exceptional true
branch points, TwoAxisHelicoid/TubeBranchArcCharts.lean) and `osserman_arc_datum_of_polar_expansion` (all
branch points, from a polar expansion, TwoAxisHelicoid/TubeBranchArcGeneral.lean), construct more than they
export. The V-slit exchange (study §4.16 (a), hypothesis `tame`) and the glue need two facts that
existed only inside proofs:
* the identity `ζ (γ s) = s e^{iθ(s)}`, `ζ (γ' s) = ω s e^{iθ(s)}` for the root coordinate `ζ`;
* continuity of the angle `θ` on `[0, t₁]`, **including `s = 0`**. The producers give only
  `ContinuousOn θ (Ioc 0 t₁)`, and their `θ 0` is an unspecified choice.

This file re-runs the constructions under new names, without editing existing modules.

* `tube_arc_tame_simple_zero_arc`: `perturbed_simple_zero_arc`, with `θ` redefined at `0` as the
  profile's zero `θ₁`. Then `|θ t − θ₁| ≤ (C/α) t`, so `θ` is continuous on `[0, t₁]`. Neither the
  arcs `ψ (t e^{iθ t})` nor the charts `ψ ∘ polarChart θ` change, since `branchPolar 0 _ = 0`.
* `tube_arc_tame_homogeneous_zero_arc`, `tube_arc_tame_polar_zero_arc`: `homogeneous_zero_arc` and
  `polar_zero_arc`, re-run on top of it.
* `tube_arc_tame_datum`: the root-coordinate data along an arc datum. It holds `ζ`, its inverse
  `ψ`, the angle `θ`, `ω`, the formulas `γ = ψ ∘ λ`, `γ' = ψ ∘ (ω·) ∘ λ` and the charts, `θ`
  continuous on `[0, t₁]` and Lipschitz at `0`, and the radii `2 t₁ ≤ R`, `4 R ≤ ρ`.
  * `tube_arc_tame_datum.root_arc`: `ζ (γ s) = s e^{iθ s}` and `ζ (γ' s) = ω s e^{iθ s}` on `[0, t₁]`.
  * `tube_arc_tame_datum.tame_clause`: for `2 t₁ < r < ρ`, the hypotheses `inside` and `tame` of
    `osserman_exchange_competitor` (study §4.16 (a)), verbatim up to the bound name `w` for `ω`.
  * `inverseMaps`, `inverse_left`, `root_dist`, `inverse_dist`, `inverse_lipschitzOn`: `ψ` is a
    2-Lipschitz inverse of `ζ`, which is `3/2`-Lipschitz and `1/2`-expanding on `ball z₀ ρ`.
  * `tube_arc_tame_datum.restrict`, `tube_arc_tame_datum_restrict`, `tube_arc_tame_restrict`:
    both data pass to every shorter arc `t₂ ∈ (0, t₁]`.
* `tube_arc_tame_of_zero_arc`: inverse-root data, root-coordinate data and a tame zero arc give
  `OssermanArcDatum ∧ tube_arc_tame_datum` (on top of `osserman_arc_datum_of_zero_arc`).
* `tube_arc_tame_root_inverse_data`: `branch_root_inverse_data` plus the root-coordinate facts
  (`ζ z₀ = 0`, injectivity and `ApproximatesLinearOn` on a ball of radius `ρ ≥ 4 r`), at every
  branch point.
* `tube_arc_tame_polar_expansion`: the general producer, `osserman_arc_datum_of_polar_expansion`
  with the root-coordinate data added.

The non-exceptional producer is in TwoAxisHelicoid/TubeBranchArcTameTrue.lean.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology InnerProductSpace
open scoped Topology NNReal

/-! ### A simple zero arc, continued to its starting point -/

/-- **`perturbed_simple_zero_arc`, continued to `t = 0`.** Same hypotheses. The angle function is
redefined at `t = 0` as the profile's zero `θ₁`. It is then continuous on `[0, t₁]`, including at
`0`, with `|θ t − θ₁| ≤ (C/α) t`. Proof: at the zero `θ t` of `f t`, `|a (θ t)| ≤ C t` by `close`,
and `a` grows at rate at least `α` by `steep`. -/
theorem tube_arc_tame_simple_zero_arc {f : ℝ → ℝ → ℝ} {a a' : ℝ → ℝ} {θ₁ η α C t₀ : ℝ}
    (positiveη : 0 < η) (positiveα : 0 < α) (nonnegativeC : 0 ≤ C) (positiveT₀ : 0 < t₀)
    (zero : a θ₁ = 0)
    (profileDeriv : ∀ θ ∈ Icc (θ₁ - η) (θ₁ + η), HasDerivAt a (a' θ) θ)
    (steep : ∀ θ ∈ Icc (θ₁ - η) (θ₁ + η), α ≤ a' θ)
    (close : ∀ t ∈ Ioc 0 t₀, ∀ θ ∈ Icc (θ₁ - η) (θ₁ + η), |f t θ - a θ| ≤ C * t)
    (derivative : ∀ t ∈ Ioc 0 t₀, ∀ θ ∈ Icc (θ₁ - η) (θ₁ + η),
      ∃ d, HasDerivAt (f t) d θ ∧ |d - a' θ| ≤ C * t)
    (jointly : ∀ t ∈ Ioc 0 t₀, ∀ θ ∈ Icc (θ₁ - η) (θ₁ + η),
      ContinuousWithinAt (fun p : ℝ × ℝ => f p.1 p.2) (Ioc 0 t₀ ×ˢ Icc (θ₁ - η) (θ₁ + η)) (t, θ)) :
    ∃ t₁ > 0, t₁ ≤ t₀ ∧ ∃ θ : ℝ → ℝ, θ 0 = θ₁ ∧ ContinuousOn θ (Icc 0 t₁) ∧
      (∀ t ∈ Icc 0 t₁, |θ t - θ₁| ≤ C / α * t) ∧ ∀ t ∈ Ioc 0 t₁,
        θ t ∈ Ioo (θ₁ - η) (θ₁ + η) ∧ f t (θ t) = 0 ∧
        ∀ φ ∈ Icc (θ₁ - η) (θ₁ + η), f t φ = 0 → φ = θ t := by
  obtain ⟨t₁, t₁pos, t₁t₀, θf, θcont, θprop⟩ := perturbed_simple_zero_arc positiveη positiveα
    nonnegativeC positiveT₀ zero profileDeriv steep close derivative jointly
  set I := Icc (θ₁ - η) (θ₁ + η) with hI
  have convexI : Convex ℝ I := convex_Icc _ _
  have center : θ₁ ∈ I := ⟨by linarith, by linarith⟩
  have profileContinuous : ContinuousOn a I := fun φ hφ =>
    (profileDeriv φ hφ).continuousAt.continuousWithinAt
  have profileGrowth : ∀ x ∈ I, ∀ y ∈ I, x ≤ y → α * (y - x) ≤ a y - a x := by
    apply convexI.mul_sub_le_image_sub_of_le_deriv profileContinuous
    · intro φ hφ
      exact (profileDeriv φ (interior_subset hφ)).differentiableAt.differentiableWithinAt
    · intro φ hφ
      rw [(profileDeriv φ (interior_subset hφ)).deriv]
      exact steep φ (interior_subset hφ)
  -- the angle stays within `(C/α) t` of `θ₁`
  have bound : ∀ t ∈ Ioc 0 t₁, |θf t - θ₁| ≤ C / α * t := by
    intro t ht
    obtain ⟨member, value, -⟩ := θprop t ht
    have memberI : θf t ∈ I := Ioo_subset_Icc_self member
    have near := close t ⟨ht.1, ht.2.trans t₁t₀⟩ (θf t) memberI
    rw [value, zero_sub, abs_neg] at near
    have scaled : α * |θf t - θ₁| ≤ C * t := by
      rcases le_total θ₁ (θf t) with le | le
      · have growth := profileGrowth θ₁ center (θf t) memberI le
        rw [zero, sub_zero] at growth
        rw [abs_of_nonneg (sub_nonneg.mpr le)]
        linarith [le_abs_self (a (θf t))]
      · have growth := profileGrowth (θf t) memberI θ₁ center le
        rw [zero, zero_sub] at growth
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr le)]
        linarith [neg_abs_le (a (θf t))]
    have αne : α ≠ 0 := positiveα.ne'
    calc |θf t - θ₁| = α * |θf t - θ₁| / α := (mul_div_cancel_left₀ _ αne).symm
      _ ≤ C * t / α := div_le_div_of_nonneg_right scaled positiveα.le
      _ = C / α * t := by ring
  -- the angle, redefined at `0`
  set θ' : ℝ → ℝ := Function.update θf 0 θ₁
  have atZero : θ' 0 = θ₁ := Function.update_self 0 θ₁ θf
  have away : ∀ t : ℝ, t ≠ 0 → θ' t = θf t := fun t ht => Function.update_of_ne ht θ₁ θf
  have bound' : ∀ t ∈ Icc 0 t₁, |θ' t - θ₁| ≤ C / α * t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with equal | positive
    · rw [← equal, atZero]
      simp
    · rw [away t positive.ne']
      exact bound t ⟨positive, ht.2⟩
  refine ⟨t₁, t₁pos, t₁t₀, θ', atZero, ?_, bound', fun t ht => ?_⟩
  · intro t ht
    rcases eq_or_lt_of_le ht.1 with equal | positive
    · rw [← equal, Metric.continuousWithinAt_iff]
      intro ε hε
      have Cα : 0 ≤ C / α := div_nonneg nonnegativeC positiveα.le
      have denominator : 0 < C / α + 1 := by linarith
      have δpos : 0 < ε / (C / α + 1) := div_pos hε denominator
      refine ⟨ε / (C / α + 1), δpos, fun s hs distance => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1] at distance
      rw [atZero, Real.dist_eq]
      have identity : (C / α + 1) * (ε / (C / α + 1)) = ε := mul_div_cancel₀ ε denominator.ne'
      calc |θ' s - θ₁| ≤ C / α * s := bound' s hs
        _ ≤ C / α * (ε / (C / α + 1)) := mul_le_mul_of_nonneg_left distance.le Cα
        _ < (C / α + 1) * (ε / (C / α + 1)) := by
          rw [add_mul, one_mul]
          linarith
        _ = ε := identity
    · have within : ContinuousWithinAt θf (Ioc 0 t₁) t := θcont t ⟨positive, ht.2⟩
      have within' : ContinuousWithinAt θ' (Ioc 0 t₁) t :=
        within.congr (fun s hs => away s hs.1.ne') (away t positive.ne')
      have nhds : Ioc 0 t₁ ∈ 𝓝[Icc 0 t₁] t := by
        apply mem_nhdsWithin.mpr
        exact ⟨Ioi 0, isOpen_Ioi, positive, fun x hx => ⟨hx.1, hx.2.2⟩⟩
      exact within'.mono_of_mem_nhdsWithin nhds
  · rw [away t ht.1.ne']
    exact θprop t ht

/-! ### The two zero-arc constructions, with the angle continuous at `0` -/

set_option maxHeartbeats 1600000 in
/-- **`homogeneous_zero_arc`, with the angle continuous at `0`.** Same hypotheses and the same
construction (re-run here, since the angle at `0` is not exported there). The angle function is
moreover continuous on `[0, t₁]`, including `s = 0`, and Lipschitz at `0`. -/
theorem tube_arc_tame_homogeneous_zero_arc {D : ℂ → ℝ} {c' : ℂ} {n : ℕ} (n2 : 2 ≤ n) (c'0 : c' ≠ 0)
    {r C₄ C₅ : ℝ} (positiveR : 0 < r) (C₄0 : 0 ≤ C₄) (C₅0 : 0 ≤ C₅)
    (D0 : ∀ l ∈ closedBall (0:ℂ) r, |D l - (c' * l ^ n).re| ≤ C₄ * ‖l‖ ^ (n + 1))
    (D1 : ∀ l ∈ ball (0:ℂ) r, l ≠ 0 → ∃ DD : ℂ →L[ℝ] ℝ, HasFDerivAt D DD l ∧
      ∀ w, |DD w - (w * (n * c' * l ^ (n - 1))).re| ≤ C₅ * ‖l‖ ^ n * ‖w‖) :
    ∃ t₁ > 0, t₁ ≤ r / 2 ∧ ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 t₁) ∧
      (∃ K : ℝ, ∀ s ∈ Icc 0 t₁, |θ s - θ 0| ≤ K * s) ∧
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
  obtain ⟨t₁, t₁pos, t₁t₀, θf, θf0, θcont, θbound, θprop⟩ := tube_arc_tame_simple_zero_arc ηpos αpos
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
  refine ⟨t₂, t₂pos, t₂t₁.trans t₁t₀, θf, θcont.mono (Icc_subset_Icc_right t₂t₁),
    ⟨(C₄ + C₅) / α, fun s hs => ?_⟩, ?_⟩
  · rw [θf0]
    exact θbound s ⟨hs.1, hs.2.trans t₂t₁⟩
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
/-- **`polar_zero_arc`, with the angle continuous at `0`.** Same hypotheses and the same
construction (re-run here, since the angle at `0` is not exported there). The angle function is
moreover continuous on `[0, t₁]`, including `s = 0`, and Lipschitz at `0`. -/
theorem tube_arc_tame_polar_zero_arc {D : ℂ → ℝ} {c' : ℂ} {n : ℕ} (n1 : 1 ≤ n) (c'0 : c' ≠ 0)
    {R₁ K : ℝ} (positiveR : 0 < R₁) (K0 : 0 ≤ K) {Q Q' : ℝ → ℝ → ℝ}
    (polar : ∀ t ∈ Ioo 0 R₁, ∀ φ : ℝ,
      D (branchPolar t φ) = t ^ n * ((c' * exp ((n : ℂ) * φ * I)).re + t * Q t φ))
    (boundQ : ∀ t ∈ Ioo 0 R₁, ∀ φ : ℝ, |Q t φ| ≤ K)
    (derivQ : ∀ t ∈ Ioo 0 R₁, ∀ φ : ℝ, HasDerivAt (Q t) (Q' t φ) φ ∧ |Q' t φ| ≤ K)
    (jointQ : ContinuousOn (fun p : ℝ × ℝ => Q p.1 p.2) (Ioo 0 R₁ ×ˢ univ))
    (differentiable : ∀ t ∈ Ioo 0 R₁, ∀ φ : ℝ, DifferentiableAt ℝ D (branchPolar t φ)) :
    ∃ t₁ > 0, t₁ < R₁ ∧ ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 t₁) ∧
      (∃ C : ℝ, ∀ s ∈ Icc 0 t₁, |θ s - θ 0| ≤ C * s) ∧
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
  -- the polar quotient
  set t₀ : ℝ := R₁ / 2 with ht₀
  have t₀pos : 0 < t₀ := by positivity
  have inside : ∀ t ∈ Ioc (0:ℝ) t₀, t ∈ Ioo (0:ℝ) R₁ := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  set f : ℝ → ℝ → ℝ := fun t θ => D (branchPolar t θ) / t ^ n with hf
  have fform : ∀ t ∈ Ioo (0:ℝ) R₁, ∀ θ : ℝ, f t θ = a θ + t * Q t θ := by
    intro t ht θ
    have tn : t ^ n ≠ 0 := (pow_pos ht.1 n).ne'
    change D (branchPolar t θ) / t ^ n = (c' * exp ((n : ℂ) * θ * I)).re + t * Q t θ
    rw [polar t ht θ, mul_div_cancel_left₀ _ tn]
  have close : ∀ t ∈ Ioc (0 : ℝ) t₀, ∀ θ ∈ Icc (θ₁ - η) (θ₁ + η), |f t θ - a θ| ≤ K * t := by
    intro t ht θ _
    have cancel : a θ + t * Q t θ - a θ = t * Q t θ := by ring
    rw [fform t (inside t ht) θ, cancel, abs_mul, abs_of_pos ht.1]
    calc t * |Q t θ| ≤ t * K := mul_le_mul_of_nonneg_left (boundQ t (inside t ht) θ) ht.1.le
      _ = K * t := mul_comm _ _
  have derivative : ∀ t ∈ Ioc (0 : ℝ) t₀, ∀ θ ∈ Icc (θ₁ - η) (θ₁ + η),
      ∃ d, HasDerivAt (f t) d θ ∧ |d - a' θ| ≤ K * t := by
    intro t ht θ hθ
    have tR := inside t ht
    have funEq : f t = fun φ => a φ + t * Q t φ := funext fun φ => fform t tR φ
    refine ⟨a' θ + t * Q' t θ, ?_, ?_⟩
    · rw [funEq]
      exact (profileDeriv θ hθ).add ((derivQ t tR θ).1.const_mul t)
    · have cancel : a' θ + t * Q' t θ - a' θ = t * Q' t θ := by ring
      rw [cancel, abs_mul, abs_of_pos ht.1]
      calc t * |Q' t θ| ≤ t * K := mul_le_mul_of_nonneg_left (derivQ t tR θ).2 ht.1.le
        _ = K * t := mul_comm _ _
  have aCont : Continuous a := by
    have inner : Continuous (fun φ : ℝ => (n : ℂ) * (φ : ℂ) * I) :=
      (continuous_const.mul Complex.continuous_ofReal).mul continuous_const
    exact Complex.continuous_re.comp (continuous_const.mul (Complex.continuous_exp.comp inner))
  have jointly : ∀ t ∈ Ioc (0 : ℝ) t₀, ∀ θ ∈ Icc (θ₁ - η) (θ₁ + η),
      ContinuousWithinAt (fun p : ℝ × ℝ => f p.1 p.2)
        (Ioc 0 t₀ ×ˢ Icc (θ₁ - η) (θ₁ + η)) (t, θ) := by
    intro t ht θ _
    have hQ : ContinuousWithinAt (fun p : ℝ × ℝ => Q p.1 p.2)
        (Ioc 0 t₀ ×ˢ Icc (θ₁ - η) (θ₁ + η)) (t, θ) :=
      (jointQ (t, θ) ⟨inside t ht, mem_univ _⟩).mono
        (fun p hp => ⟨inside p.1 hp.1, mem_univ _⟩)
    have model : ContinuousWithinAt (fun p : ℝ × ℝ => a p.2 + p.1 * Q p.1 p.2)
        (Ioc 0 t₀ ×ˢ Icc (θ₁ - η) (θ₁ + η)) (t, θ) :=
      ((aCont.comp continuous_snd).continuousWithinAt).add
        (continuous_fst.continuousWithinAt.mul hQ)
    refine model.congr (fun p hp => ?_) ?_
    · exact fform p.1 (inside p.1 hp.1) p.2
    · exact fform t (inside t ht) θ
  obtain ⟨t₁, t₁pos, t₁t₀, θf, θf0, θcont, θbound, θprop⟩ := tube_arc_tame_simple_zero_arc ηpos αpos K0
    t₀pos zero
    profileDeriv steep close derivative jointly
  -- shorten the arc so that the angular derivative stays positive
  set t₂ := min t₁ (α / (2 * K + 1)) with ht₂
  have t₂pos : 0 < t₂ := lt_min t₁pos (by positivity)
  have t₂t₁ : t₂ ≤ t₁ := min_le_left _ _
  have t₂small : K * t₂ ≤ α / 2 := by
    have h1 : t₂ ≤ α / (2 * K + 1) := min_le_right _ _
    have h2 : t₂ * (2 * K + 1) ≤ α := (le_div_iff₀ (by positivity)).mp h1
    nlinarith [t₂pos]
  refine ⟨t₂, t₂pos, by linarith [t₂t₁, t₁t₀], θf, θcont.mono (Icc_subset_Icc_right t₂t₁),
    ⟨K / α, fun s hs => ?_⟩, ?_⟩
  · rw [θf0]
    exact θbound s ⟨hs.1, hs.2.trans t₂t₁⟩
  intro s hs
  have hsIoc : s ∈ Ioc (0 : ℝ) t₁ := ⟨hs.1, hs.2.trans t₂t₁⟩
  have hsR : s ∈ Ioo (0 : ℝ) R₁ := ⟨hs.1, by linarith [hs.2, t₂t₁, t₁t₀]⟩
  obtain ⟨member, fzero, -⟩ := θprop s hsIoc
  have sn : 0 < s ^ n := pow_pos hs.1 n
  have heightZero : D (branchPolar s (θf s)) = 0 := by
    change D (branchPolar s (θf s)) / s ^ n = 0 at fzero
    rcases div_eq_zero_iff.mp fzero with h0 | h0
    · exact h0
    · exact absurd h0 sn.ne'
  have hDD := (differentiable s hsR (θf s)).hasFDerivAt
  refine ⟨heightZero, fderiv ℝ D (branchPolar s (θf s)), hDD, ?_⟩
  have viaD : HasDerivAt (fun φ : ℝ => D (branchPolar s φ))
      (fderiv ℝ D (branchPolar s (θf s)) (branchPolar s (θf s) * I)) (θf s) :=
    hDD.comp_hasDerivAt (θf s) (branchPolar_hasDerivAt s (θf s))
  have funEq : (fun φ : ℝ => D (branchPolar s φ)) = fun φ => s ^ n * (a φ + s * Q s φ) :=
    funext fun φ => polar s hsR φ
  have hmem : θf s ∈ Icc (θ₁ - η) (θ₁ + η) := Ioo_subset_Icc_self member
  have viaPolar : HasDerivAt (fun φ : ℝ => D (branchPolar s φ))
      (s ^ n * (a' (θf s) + s * Q' s (θf s))) (θf s) := by
    rw [funEq]
    exact ((profileDeriv (θf s) hmem).add ((derivQ s hsR (θf s)).1.const_mul s)).const_mul (s ^ n)
  rw [viaD.unique viaPolar]
  have steepS := steep (θf s) hmem
  have small : s * |Q' s (θf s)| ≤ α / 2 := by
    have h1 : s * |Q' s (θf s)| ≤ s * K :=
      mul_le_mul_of_nonneg_left (derivQ s hsR (θf s)).2 hs.1.le
    have h2 : s * K ≤ t₂ * K := mul_le_mul_of_nonneg_right hs.2 K0
    linarith [t₂small]
  have lowerQ : -(s * |Q' s (θf s)|) ≤ s * Q' s (θf s) := by
    have scaled := mul_le_mul_of_nonneg_left (neg_abs_le (Q' s (θf s))) hs.1.le
    rw [mul_neg] at scaled
    exact scaled
  have inner : 0 < a' (θf s) + s * Q' s (θf s) := by linarith
  exact mul_pos sn inner

/-! ### Shorter arcs -/

/-- **An Osserman arc datum restricts to every shorter arc.** -/
theorem tube_arc_tame_datum_restrict {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ} {t₁ t₂ : ℝ} {γ γ' : ℝ → ℂ}
    {τ₁ τ₂ : ℂ → ℂ} (datum : OssermanArcDatum X z₀ t₁ γ γ' τ₁ τ₂) (positive : 0 < t₂)
    (le : t₂ ≤ t₁) : OssermanArcDatum X z₀ t₂ γ γ' τ₁ τ₂ := by
  have sub : Icc (0:ℝ) t₂ ⊆ Icc 0 t₁ := Icc_subset_Icc_right le
  have stripSub : {z : ℂ | 0 < z.re ∧ z.re < t₂ ∧ |z.im| < Real.pi} ⊆
      {z : ℂ | 0 < z.re ∧ z.re < t₁ ∧ |z.im| < Real.pi} :=
    fun z hz => ⟨hz.1, hz.2.1.trans_le le, hz.2.2⟩
  refine ⟨positive, datum.continuous.mono sub, datum.continuous'.mono sub, datum.start,
    datum.start', datum.injective.mono sub, datum.injective'.mono sub,
    fun s hs s' hs' equal => datum.apart s (sub hs) s' (sub hs') equal,
    fun s hs => datum.double s (sub hs), ?_, fun s hs => datum.smooth s ⟨hs.1, hs.2.trans_le le⟩,
    fun s hs => datum.transverse s ⟨hs.1, hs.2.trans le⟩, datum.chart_real,
    fun z pos lt => datum.chart_smooth z pos (lt.trans_le le),
    datum.chart_injOn.mono stripSub, datum.chart_injOn'.mono stripSub,
    fun z pos lt => datum.chart_near z pos (lt.trans_le le)⟩
  intro ε hε
  obtain ⟨t, ht, near⟩ := datum.shrink ε hε
  exact ⟨min t t₂, ⟨lt_min ht.1 positive, min_le_right _ _⟩,
    fun s hs => near s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩⟩

/-! ### The root-coordinate data along an arc datum -/

/-- **Root-coordinate data along an Osserman arc datum.** These are the arc data that study
§4.16 (a) asks for in its hypothesis `tame`, and that the producers construct but did not export.
The parameters are the arcs `γ`, `γ'` and charts `τ₁`, `τ₂` of an `OssermanArcDatum`, the root
coordinate `ζ`, its inverse `ψ`, the angle `θ`, the rotation `ω`, and two radii:
* `ζ` is injective on `ball z₀ ρ`, with `ζ z₀ = 0` and derivative within `1/2` of the identity;
* `ψ` is a continuous right inverse of `ζ` on `closedBall 0 R`, with `‖ψ l − z₀‖ ≤ 2 ‖l‖`;
* `γ s = ψ (s e^{iθ s})`, `γ' s = ψ (ω s e^{iθ s})`, `τ₁ = ψ ∘ polarChart θ` and
  `τ₂ = ψ ∘ (ω·) ∘ polarChart θ`;
* `θ` is continuous on `[0, t₁]`, including `0`, and Lipschitz at `0`;
* `2 t₁ ≤ R` and `4 R ≤ ρ`. -/
structure tube_arc_tame_datum (z₀ : ℂ) (t₁ : ℝ) (γ γ' : ℝ → ℂ) (τ₁ τ₂ : ℂ → ℂ)
    (ζ ψ : ℂ → ℂ) (θ : ℝ → ℝ) (ω : ℂ) (ρ R : ℝ) : Prop where
  positiveR : 0 < R
  arcRadius : 2 * t₁ ≤ R
  rootRadius : 4 * R ≤ ρ
  rotation : ω ≠ 1
  unit : ‖ω‖ = 1
  rootZero : ζ z₀ = 0
  rootInjOn : InjOn ζ (ball z₀ ρ)
  rootApprox : ApproximatesLinearOn ζ (ContinuousLinearMap.id ℝ ℂ) (ball z₀ ρ) (1/2 : ℝ≥0)
  inverseZero : ψ 0 = z₀
  inverseCont : ContinuousOn ψ (closedBall 0 R)
  inverseRight : ∀ l ∈ closedBall (0:ℂ) R, ζ (ψ l) = l
  inverseNear : ∀ l ∈ closedBall (0:ℂ) R, ‖ψ l - z₀‖ ≤ 2 * ‖l‖
  arc : ∀ s : ℝ, γ s = ψ (branchPolar s (θ s))
  arc' : ∀ s : ℝ, γ' s = ψ (ω * branchPolar s (θ s))
  chart : ∀ z : ℂ, τ₁ z = ψ (polarChart θ z)
  chart' : ∀ z : ℂ, τ₂ z = ψ (ω * polarChart θ z)
  angleCont : ContinuousOn θ (Icc 0 t₁)
  angleTame : ∃ K : ℝ, ∀ s ∈ Icc 0 t₁, |θ s - θ 0| ≤ K * s

/-- The inverse root coordinate maps `closedBall 0 R` into `ball z₀ ρ`. -/
theorem tube_arc_tame_datum.inverseMaps {z₀ : ℂ} {t₁ : ℝ} {γ γ' : ℝ → ℂ} {τ₁ τ₂ ζ ψ : ℂ → ℂ}
    {θ : ℝ → ℝ} {ω : ℂ} {ρ R : ℝ} (T : tube_arc_tame_datum z₀ t₁ γ γ' τ₁ τ₂ ζ ψ θ ω ρ R) :
    ∀ l ∈ closedBall (0:ℂ) R, ψ l ∈ ball z₀ ρ := by
  intro l hl
  have near := T.inverseNear l hl
  rw [mem_closedBall, dist_zero_right] at hl
  rw [mem_ball, dist_eq_norm]
  linarith [T.positiveR, T.rootRadius]

/-- The polar points of the arcs lie in the domain `closedBall 0 R` of `ψ`. -/
theorem tube_arc_tame_datum.polar_mem {z₀ : ℂ} {t₁ : ℝ} {γ γ' : ℝ → ℂ} {τ₁ τ₂ ζ ψ : ℂ → ℂ}
    {θ : ℝ → ℝ} {ω : ℂ} {ρ R : ℝ} (T : tube_arc_tame_datum z₀ t₁ γ γ' τ₁ τ₂ ζ ψ θ ω ρ R)
    {s : ℝ} (hs : s ∈ Icc 0 t₁) :
    branchPolar s (θ s) ∈ closedBall (0:ℂ) R ∧ ω * branchPolar s (θ s) ∈ closedBall (0:ℂ) R ∧
      ‖branchPolar s (θ s)‖ = s ∧ ‖ω * branchPolar s (θ s)‖ = s := by
  have norm := branchPolar_norm hs.1 (θ s)
  have normω : ‖ω * branchPolar s (θ s)‖ = s := by rw [norm_mul, T.unit, one_mul, norm]
  have small : s ≤ R := by linarith [hs.1, hs.2, T.arcRadius]
  refine ⟨?_, ?_, norm, normω⟩
  · rw [mem_closedBall, dist_zero_right, norm]
    exact small
  · rw [mem_closedBall, dist_zero_right, normω]
    exact small

/-- **The root coordinate along the arcs:** `ζ (γ s) = s e^{iθ s}` and `ζ (γ' s) = ω s e^{iθ s}`
for `s ∈ [0, t₁]`. -/
theorem tube_arc_tame_datum.root_arc {z₀ : ℂ} {t₁ : ℝ} {γ γ' : ℝ → ℂ} {τ₁ τ₂ ζ ψ : ℂ → ℂ}
    {θ : ℝ → ℝ} {ω : ℂ} {ρ R : ℝ} (T : tube_arc_tame_datum z₀ t₁ γ γ' τ₁ τ₂ ζ ψ θ ω ρ R) :
    ∀ s ∈ Icc 0 t₁, ζ (γ s) = s * exp (θ s * I) ∧ ζ (γ' s) = ω * s * exp (θ s * I) := by
  intro s hs
  obtain ⟨mem, memω, -, -⟩ := T.polar_mem hs
  rw [T.arc s, T.arc' s, T.inverseRight _ mem, T.inverseRight _ memω]
  constructor
  · rfl
  · simp only [branchPolar]
    ring

/-- **The hypotheses `inside` and `tame` of the exchange step** (study §4.16 (a),
`osserman_exchange_competitor`), for every surgery radius `r` with `2 t₁ < r < ρ`. The bound
variable `ω` of §4.16 is renamed `w`, since `ω` is a token under `open scoped ContDiff`. -/
theorem tube_arc_tame_datum.tame_clause {z₀ : ℂ} {t₁ : ℝ} {γ γ' : ℝ → ℂ} {τ₁ τ₂ ζ ψ : ℂ → ℂ}
    {θ : ℝ → ℝ} {ω : ℂ} {ρ R : ℝ} (T : tube_arc_tame_datum z₀ t₁ γ γ' τ₁ τ₂ ζ ψ θ ω ρ R)
    {r : ℝ} (hr : 2 * t₁ < r) (hrρ : r < ρ) :
    (∀ s ∈ Icc 0 t₁, γ s ∈ ball z₀ r ∧ γ' s ∈ ball z₀ r) ∧
    ∃ (ζ' : ℂ → ℂ) (θ' : ℝ → ℝ) (w : ℂ), w ≠ 1 ∧ ‖w‖ = 1 ∧ InjOn ζ' (closedBall z₀ r) ∧
      ApproximatesLinearOn ζ' (ContinuousLinearMap.id ℝ ℂ) (closedBall z₀ r) (1/2 : ℝ≥0) ∧
      ContinuousOn θ' (Icc 0 t₁) ∧ ∀ s ∈ Icc 0 t₁,
        ζ' (γ s) = s * exp (θ' s * I) ∧ ζ' (γ' s) = w * s * exp (θ' s * I) := by
  refine ⟨fun s hs => ?_, ζ, θ, ω, T.rotation, T.unit,
    T.rootInjOn.mono (closedBall_subset_ball hrρ),
    T.rootApprox.mono_set (closedBall_subset_ball hrρ), T.angleCont, T.root_arc⟩
  obtain ⟨mem, memω, norm, normω⟩ := T.polar_mem hs
  have d₁ := T.inverseNear _ mem
  have d₂ := T.inverseNear _ memω
  rw [norm] at d₁
  rw [normω] at d₂
  rw [T.arc s, T.arc' s, mem_ball, mem_ball, dist_eq_norm, dist_eq_norm]
  constructor <;> linarith [hs.2]

/-- `ψ` inverts `ζ` from the left on the part of `ball z₀ ρ` that `ζ` maps into `closedBall 0 R`. -/
theorem tube_arc_tame_datum.inverse_left {z₀ : ℂ} {t₁ : ℝ} {γ γ' : ℝ → ℂ} {τ₁ τ₂ ζ ψ : ℂ → ℂ}
    {θ : ℝ → ℝ} {ω : ℂ} {ρ R : ℝ} (T : tube_arc_tame_datum z₀ t₁ γ γ' τ₁ τ₂ ζ ψ θ ω ρ R)
    {z : ℂ} (hz : z ∈ ball z₀ ρ) (hζ : ζ z ∈ closedBall (0:ℂ) R) : ψ (ζ z) = z :=
  T.rootInjOn (T.inverseMaps _ hζ) hz (T.inverseRight _ hζ)

/-- `ζ` is `3/2`-Lipschitz and `1/2`-expanding on `ball z₀ ρ`. -/
theorem tube_arc_tame_datum.root_dist {z₀ : ℂ} {t₁ : ℝ} {γ γ' : ℝ → ℂ} {τ₁ τ₂ ζ ψ : ℂ → ℂ}
    {θ : ℝ → ℝ} {ω : ℂ} {ρ R : ℝ} (T : tube_arc_tame_datum z₀ t₁ γ γ' τ₁ τ₂ ζ ψ θ ω ρ R)
    {z z' : ℂ} (hz : z ∈ ball z₀ ρ) (hz' : z' ∈ ball z₀ ρ) :
    ‖ζ z - ζ z'‖ ≤ 3 / 2 * ‖z - z'‖ ∧ ‖z - z'‖ ≤ 2 * ‖ζ z - ζ z'‖ := by
  have half : ((1/2 : ℝ≥0) : ℝ) = 1/2 := by rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  have approx := T.rootApprox z hz z' hz'
  rw [ContinuousLinearMap.id_apply, half] at approx
  have e₁ := norm_sub_norm_le (ζ z - ζ z') (z - z')
  have e₂ := norm_sub_norm_le (z - z') (ζ z - ζ z')
  rw [norm_sub_rev (z - z') (ζ z - ζ z')] at e₂
  constructor <;> linarith

/-- `ψ` is `2`-Lipschitz on `closedBall 0 R`. -/
theorem tube_arc_tame_datum.inverse_dist {z₀ : ℂ} {t₁ : ℝ} {γ γ' : ℝ → ℂ} {τ₁ τ₂ ζ ψ : ℂ → ℂ}
    {θ : ℝ → ℝ} {ω : ℂ} {ρ R : ℝ} (T : tube_arc_tame_datum z₀ t₁ γ γ' τ₁ τ₂ ζ ψ θ ω ρ R)
    {l l' : ℂ} (hl : l ∈ closedBall (0:ℂ) R) (hl' : l' ∈ closedBall (0:ℂ) R) :
    ‖ψ l - ψ l'‖ ≤ 2 * ‖l - l'‖ := by
  have bound := (T.root_dist (T.inverseMaps l hl) (T.inverseMaps l' hl')).2
  rwa [T.inverseRight l hl, T.inverseRight l' hl'] at bound

theorem tube_arc_tame_datum.inverse_lipschitzOn {z₀ : ℂ} {t₁ : ℝ} {γ γ' : ℝ → ℂ}
    {τ₁ τ₂ ζ ψ : ℂ → ℂ} {θ : ℝ → ℝ} {ω : ℂ} {ρ R : ℝ}
    (T : tube_arc_tame_datum z₀ t₁ γ γ' τ₁ τ₂ ζ ψ θ ω ρ R) :
    LipschitzOnWith 2 ψ (closedBall (0:ℂ) R) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro l hl l' hl'
  rw [dist_eq_norm, dist_eq_norm]
  have two : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  rw [two]
  exact T.inverse_dist hl hl'

/-- The root-coordinate data restrict to every shorter arc. -/
theorem tube_arc_tame_datum.restrict {z₀ : ℂ} {t₁ : ℝ} {γ γ' : ℝ → ℂ} {τ₁ τ₂ ζ ψ : ℂ → ℂ}
    {θ : ℝ → ℝ} {ω : ℂ} {ρ R : ℝ} (T : tube_arc_tame_datum z₀ t₁ γ γ' τ₁ τ₂ ζ ψ θ ω ρ R)
    {t₂ : ℝ} (le : t₂ ≤ t₁) : tube_arc_tame_datum z₀ t₂ γ γ' τ₁ τ₂ ζ ψ θ ω ρ R := by
  obtain ⟨K, hK⟩ := T.angleTame
  exact ⟨T.positiveR, by linarith [T.arcRadius], T.rootRadius, T.rotation, T.unit, T.rootZero,
    T.rootInjOn, T.rootApprox, T.inverseZero, T.inverseCont, T.inverseRight, T.inverseNear, T.arc,
    T.arc', T.chart, T.chart', T.angleCont.mono (Icc_subset_Icc_right le),
    ⟨K, fun s hs => hK s (Icc_subset_Icc_right le hs)⟩⟩

/-- **Both data pass to every shorter arc.** -/
theorem tube_arc_tame_restrict {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ} {t₁ t₂ : ℝ} {γ γ' : ℝ → ℂ}
    {τ₁ τ₂ ζ ψ : ℂ → ℂ} {θ : ℝ → ℝ} {ω : ℂ} {ρ R : ℝ}
    (datum : OssermanArcDatum X z₀ t₁ γ γ' τ₁ τ₂)
    (T : tube_arc_tame_datum z₀ t₁ γ γ' τ₁ τ₂ ζ ψ θ ω ρ R) (positive : 0 < t₂) (le : t₂ ≤ t₁) :
    OssermanArcDatum X z₀ t₂ γ γ' τ₁ τ₂ ∧ tube_arc_tame_datum z₀ t₂ γ γ' τ₁ τ₂ ζ ψ θ ω ρ R :=
  ⟨tube_arc_tame_datum_restrict datum positive le, T.restrict le⟩

/-! ### The arc datum together with the root-coordinate data -/

/-- **`osserman_arc_datum_of_zero_arc` with the root-coordinate data.** Inverse-root data `ψ`, `Lψ`,
`ω`, root-coordinate data `ζ` (with `ζ ∘ ψ = id`) and a zero arc whose angle is continuous on
`[0, t₁]` and Lipschitz at `0` give both the arc datum and `tube_arc_tame_datum`, with explicit
arcs `γ = ψ ∘ λ`, `γ' = ψ ∘ (ω·) ∘ λ` and charts `τ₁ = ψ ∘ polarChart θ`,
`τ₂ = ψ ∘ (ω·) ∘ polarChart θ`. -/
theorem tube_arc_tame_of_zero_arc {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ} {m : ℕ}
    {Ψ : ℂ → Fin 3 → ℂ} (Ψ0 : Ψ z₀ ≠ 0) (nullΨ : ComplexNull (Ψ z₀))
    {r : ℝ} {ψ : ℂ → ℂ} {Lψ : ℂ → ℂ →L[ℝ] ℂ} {ω : ℂ}
    (ωpow : ω ^ (m + 1) = 1) (ω1 : ω ≠ 1) (ωnorm : ‖ω‖ = 1)
    (ψ0 : ψ 0 = z₀) (ψcont : ContinuousOn ψ (closedBall 0 r)) (ψinj : InjOn ψ (closedBall 0 r))
    (ψnear : ∀ l ∈ closedBall (0:ℂ) r, ‖ψ l - z₀‖ ≤ 2 * ‖l‖)
    (ψderiv : ∀ l ∈ ball (0:ℂ) r, l ≠ 0 → HasFDerivAt ψ (Lψ l) l ∧ ∀ w, ‖Lψ l w - w‖ ≤ ‖w‖ / 2)
    (ψsmooth : ∀ l ∈ ball (0:ℂ) r, l ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) ψ l)
    (Xsmooth : ∀ l ∈ closedBall (0:ℂ) r, ContDiffAt ℝ (⊤ : ℕ∞) X (ψ l))
    (projection : ∀ l ∈ closedBall (0:ℂ) r,
      ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X (ψ l) - X z₀) = l ^ (m+1))
    {ζ : ℂ → ℂ} {ρ : ℝ} (rρ : 4 * r ≤ ρ) (ζ0 : ζ z₀ = 0) (ζinj : InjOn ζ (ball z₀ ρ))
    (ζapprox : ApproximatesLinearOn ζ (ContinuousLinearMap.id ℝ ℂ) (ball z₀ ρ) (1/2 : ℝ≥0))
    (ζψ : ∀ l ∈ closedBall (0:ℂ) r, ζ (ψ l) = l)
    {t₁ : ℝ} {θ : ℝ → ℝ} (t₁pos : 0 < t₁) (t₁r : t₁ ≤ r / 2) (θcont : ContinuousOn θ (Icc 0 t₁))
    (θtame : ∃ K : ℝ, ∀ s ∈ Icc 0 t₁, |θ s - θ 0| ≤ K * s)
    (θprop : ∀ s ∈ Ioc 0 t₁,
      branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ (branchPolar s (θ s))) -
          branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ (ω * branchPolar s (θ s))) = 0 ∧
        ∃ DD : ℂ →L[ℝ] ℝ,
          HasFDerivAt (fun y => branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ y) -
            branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ (ω * y))) DD (branchPolar s (θ s)) ∧
          0 < DD (branchPolar s (θ s) * I)) :
    OssermanArcDatum X z₀ t₁ (fun s => ψ (branchPolar s (θ s)))
        (fun s => ψ (ω * branchPolar s (θ s))) (fun z => ψ (polarChart θ z))
        (fun z => ψ (ω * polarChart θ z)) ∧
      tube_arc_tame_datum z₀ t₁ (fun s => ψ (branchPolar s (θ s)))
        (fun s => ψ (ω * branchPolar s (θ s))) (fun z => ψ (polarChart θ z))
        (fun z => ψ (ω * polarChart θ z)) ζ ψ θ ω ρ r :=
  ⟨osserman_arc_datum_of_zero_arc Ψ0 nullΨ ωpow ω1 ωnorm ψ0 ψcont ψinj ψnear ψderiv ψsmooth
      Xsmooth projection t₁pos t₁r (θcont.mono Ioc_subset_Icc_self) θprop,
    ⟨by linarith, by linarith, rρ, ω1, ωnorm, ζ0, ζinj, ζapprox, ψ0, ψcont, ζψ, ψnear,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, θcont, θtame⟩⟩

/-! ### All branch points: root data and the general producer -/

set_option maxHeartbeats 800000 in
/-- **`branch_root_inverse_data` with the root-coordinate facts.** At every branch point (no
divisibility hypothesis), the inverse root coordinate `ψ` comes with `ζ z₀ = 0`, injectivity of the
root coordinate `ζ = branchRootCoordinate F z₀ m` and `ApproximatesLinearOn ζ id (1/2)` on a ball of
radius `ρ ≥ 4 r`, and `ζ ∘ ψ = id` on `closedBall 0 r`. -/
theorem tube_arc_tame_root_inverse_data {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ}
    (harmonic : ∀ᶠ z in 𝓝 z₀, ∀ j, HarmonicAt (fun w => X w j) z)
    {m : ℕ} {Ψ : ℂ → Fin 3 → ℂ} (anΨ : AnalyticAt ℂ Ψ z₀) (Ψ0 : Ψ z₀ ≠ 0)
    (nullΨ : ComplexNull (Ψ z₀))
    (fac : ∀ᶠ z in 𝓝 z₀, immersionComplexCoefficient X z = (z - z₀) ^ m • Ψ z) :
    ∃ (r : ℝ) (ψ : ℂ → ℂ) (Lψ : ℂ → ℂ →L[ℝ] ℂ) (ρ : ℝ),
      0 < r ∧ 4 * r ≤ ρ ∧ ψ 0 = z₀ ∧ ContinuousOn ψ (closedBall 0 r) ∧
      InjOn ψ (closedBall 0 r) ∧
      (∀ l ∈ closedBall (0:ℂ) r, ‖ψ l - z₀‖ ≤ 2 * ‖l‖) ∧
      (∀ l ∈ ball (0:ℂ) r, l ≠ 0 → HasFDerivAt ψ (Lψ l) l ∧ ∀ w, ‖Lψ l w - w‖ ≤ ‖w‖ / 2) ∧
      (∀ l ∈ ball (0:ℂ) r, l ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) ψ l) ∧
      (∀ l ∈ closedBall (0:ℂ) r, ContDiffAt ℝ (⊤ : ℕ∞) X (ψ l)) ∧
      (∀ l ∈ closedBall (0:ℂ) r,
        ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X (ψ l) - X z₀) = l ^ (m+1)) ∧
      branchRootCoordinate (fun z => ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X z - X z₀)) z₀ m
        z₀ = 0 ∧
      InjOn (branchRootCoordinate (fun z => ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X z - X z₀))
        z₀ m) (ball z₀ ρ) ∧
      ApproximatesLinearOn (branchRootCoordinate
        (fun z => ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X z - X z₀)) z₀ m)
        (ContinuousLinearMap.id ℝ ℂ) (ball z₀ ρ) (1/2 : ℝ≥0) ∧
      ∀ l ∈ closedBall (0:ℂ) r, branchRootCoordinate
        (fun z => ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X z - X z₀)) z₀ m (ψ l) = l := by
  obtain ⟨r₀, ψ, Lψ, r₀pos, ψ0, ψcont, ψinj, ψnear, ψderiv, ψsmooth, Xsmooth, projection, ζψ,
    -⟩ := branch_root_inverse_data harmonic anΨ Ψ0 nullΨ fac
  have diffX : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ X z := harmonic.mono fun z hz =>
    (analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (hz j)).differentiableAt
  obtain ⟨C, rem⟩ := harmonic_power_normal_form diffX anΨ fac
  obtain ⟨C₁, C₂, est⟩ := branch_projection_estimates harmonic anΨ Ψ0 nullΨ fac rem
  obtain ⟨ρ, ρpos, K, K0, ζ0, hpow, quad, approx, inj, surj, -⟩ := branch_root_of_estimates
    (F := fun z => ((m:ℝ)+1)•nullFrameProjection (Ψ z₀) (X z-X z₀))
    (D := fun z => ((m:ℝ)+1)•(nullFrameProjection (Ψ z₀)).comp
      (nullRealDerivative (immersionComplexCoefficient X z))) est
  set R := min r₀ (ρ / 4)
  have Rpos : 0 < R := lt_min r₀pos (by positivity)
  have Rr₀ : R ≤ r₀ := min_le_left _ _
  have Rρ : 4 * R ≤ ρ := by
    have quarter : R ≤ ρ / 4 := min_le_right _ _
    linarith
  have closedSub : closedBall (0:ℂ) R ⊆ closedBall 0 r₀ := closedBall_subset_closedBall Rr₀
  have openSub : ball (0:ℂ) R ⊆ ball 0 r₀ := ball_subset_ball Rr₀
  exact ⟨R, ψ, Lψ, ρ, Rpos, Rρ, ψ0, ψcont.mono closedSub, ψinj.mono closedSub,
    fun l hl => ψnear l (closedSub hl), fun l hl hl0 => ψderiv l (openSub hl) hl0,
    fun l hl hl0 => ψsmooth l (openSub hl) hl0, fun l hl => Xsmooth l (closedSub hl),
    fun l hl => projection l (closedSub hl), ζ0, inj, approx, fun l hl => ζψ l (closedSub hl)⟩

/-- **The general producer, with the root-coordinate data.** `osserman_arc_datum_of_polar_expansion`
(inverse-root data and a polar expansion of `D = h∘ψ − h∘ψ∘(ω·)`), with in addition root-coordinate
data `ζ` for `ψ` (for instance from `tube_arc_tame_root_inverse_data`). It returns the arc datum
together with `tube_arc_tame_datum`: `ζ (γ s) = s e^{iθ s}` and an angle continuous on `[0, t₁]`. -/
theorem tube_arc_tame_polar_expansion {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ} {m : ℕ}
    {Ψ : ℂ → Fin 3 → ℂ} (Ψ0 : Ψ z₀ ≠ 0) (nullΨ : ComplexNull (Ψ z₀))
    {r : ℝ} {ψ : ℂ → ℂ} {Lψ : ℂ → ℂ →L[ℝ] ℂ} {ω : ℂ}
    (ωpow : ω ^ (m + 1) = 1) (ω1 : ω ≠ 1) (ωnorm : ‖ω‖ = 1)
    (ψ0 : ψ 0 = z₀) (ψcont : ContinuousOn ψ (closedBall 0 r)) (ψinj : InjOn ψ (closedBall 0 r))
    (ψnear : ∀ l ∈ closedBall (0:ℂ) r, ‖ψ l - z₀‖ ≤ 2 * ‖l‖)
    (ψderiv : ∀ l ∈ ball (0:ℂ) r, l ≠ 0 → HasFDerivAt ψ (Lψ l) l ∧ ∀ w, ‖Lψ l w - w‖ ≤ ‖w‖ / 2)
    (ψsmooth : ∀ l ∈ ball (0:ℂ) r, l ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) ψ l)
    (Xsmooth : ∀ l ∈ closedBall (0:ℂ) r, ContDiffAt ℝ (⊤ : ℕ∞) X (ψ l))
    (projection : ∀ l ∈ closedBall (0:ℂ) r,
      ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X (ψ l) - X z₀) = l ^ (m+1))
    {ζ : ℂ → ℂ} {ρ : ℝ} (rρ : 4 * r ≤ ρ) (ζ0 : ζ z₀ = 0) (ζinj : InjOn ζ (ball z₀ ρ))
    (ζapprox : ApproximatesLinearOn ζ (ContinuousLinearMap.id ℝ ℂ) (ball z₀ ρ) (1/2 : ℝ≥0))
    (ζψ : ∀ l ∈ closedBall (0:ℂ) r, ζ (ψ l) = l)
    {c' : ℂ} {n : ℕ} (n1 : 1 ≤ n) (c'0 : c' ≠ 0) {R₁ K : ℝ} (positiveR : 0 < R₁)
    (R₁r : R₁ ≤ r / 2) (K0 : 0 ≤ K) {Q Q' : ℝ → ℝ → ℝ}
    (polar : ∀ t ∈ Ioo 0 R₁, ∀ φ : ℝ,
      branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ (branchPolar t φ)) -
          branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ (ω * branchPolar t φ)) =
        t ^ n * ((c' * exp ((n : ℂ) * φ * I)).re + t * Q t φ))
    (boundQ : ∀ t ∈ Ioo 0 R₁, ∀ φ : ℝ, |Q t φ| ≤ K)
    (derivQ : ∀ t ∈ Ioo 0 R₁, ∀ φ : ℝ, HasDerivAt (Q t) (Q' t φ) φ ∧ |Q' t φ| ≤ K)
    (jointQ : ContinuousOn (fun p : ℝ × ℝ => Q p.1 p.2) (Ioo 0 R₁ ×ˢ univ)) :
    ∃ (t₁ : ℝ) (θ : ℝ → ℝ),
      OssermanArcDatum X z₀ t₁ (fun s => ψ (branchPolar s (θ s)))
        (fun s => ψ (ω * branchPolar s (θ s))) (fun z => ψ (polarChart θ z))
        (fun z => ψ (ω * polarChart θ z)) ∧
      tube_arc_tame_datum z₀ t₁ (fun s => ψ (branchPolar s (θ s)))
        (fun s => ψ (ω * branchPolar s (θ s))) (fun z => ψ (polarChart θ z))
        (fun z => ψ (ω * polarChart θ z)) ζ ψ θ ω ρ r := by
  have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have ω0 : ω ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at ωnorm
    exact zero_ne_one ωnorm
  have differentiable : ∀ t ∈ Ioo 0 R₁, ∀ φ : ℝ, DifferentiableAt ℝ
      (fun y => branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ y) -
        branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ (ω * y))) (branchPolar t φ) := by
    intro t ht φ
    have norm := branchPolar_norm ht.1.le φ
    have l₀ball : branchPolar t φ ∈ ball (0:ℂ) r := by
      rw [mem_ball, dist_zero_right, norm]
      linarith [ht.1, ht.2]
    have l₀ne : branchPolar t φ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at norm
      linarith [ht.1]
    have ωl₀ball : ω * branchPolar t φ ∈ ball (0:ℂ) r := by
      rw [mem_ball, dist_zero_right, norm_mul, ωnorm, one_mul, norm]
      linarith [ht.1, ht.2]
    exact (heightDifference_contDiffAt (z₀ := z₀) (ν := nullFrameNormal (Ψ z₀))
      (ψsmooth _ l₀ball l₀ne) (ψsmooth _ ωl₀ball (mul_ne_zero ω0 l₀ne))
      (Xsmooth _ (ball_subset_closedBall l₀ball))
      (Xsmooth _ (ball_subset_closedBall ωl₀ball))).differentiableAt hn
  obtain ⟨t₁, t₁pos, t₁R, θ, θcont, θtame, θprop⟩ :=
    tube_arc_tame_polar_zero_arc (D := fun y => branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ y) -
        branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ (ω * y)))
      n1 c'0 positiveR K0 polar boundQ derivQ jointQ differentiable
  exact ⟨t₁, θ, tube_arc_tame_of_zero_arc Ψ0 nullΨ ωpow ω1 ωnorm ψ0 ψcont ψinj ψnear ψderiv
    ψsmooth Xsmooth projection rρ ζ0 ζinj ζapprox ζψ t₁pos (by linarith) θcont θtame θprop⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_arc_tame_simple_zero_arc
#print axioms TwoAxisHelicoid.tube_arc_tame_homogeneous_zero_arc
#print axioms TwoAxisHelicoid.tube_arc_tame_polar_zero_arc
#print axioms TwoAxisHelicoid.tube_arc_tame_datum_restrict
#print axioms TwoAxisHelicoid.tube_arc_tame_datum.inverseMaps
#print axioms TwoAxisHelicoid.tube_arc_tame_datum.polar_mem
#print axioms TwoAxisHelicoid.tube_arc_tame_datum.root_arc
#print axioms TwoAxisHelicoid.tube_arc_tame_datum.tame_clause
#print axioms TwoAxisHelicoid.tube_arc_tame_datum.inverse_left
#print axioms TwoAxisHelicoid.tube_arc_tame_datum.root_dist
#print axioms TwoAxisHelicoid.tube_arc_tame_datum.inverse_dist
#print axioms TwoAxisHelicoid.tube_arc_tame_datum.inverse_lipschitzOn
#print axioms TwoAxisHelicoid.tube_arc_tame_datum.restrict
#print axioms TwoAxisHelicoid.tube_arc_tame_restrict
#print axioms TwoAxisHelicoid.tube_arc_tame_of_zero_arc
#print axioms TwoAxisHelicoid.tube_arc_tame_root_inverse_data
#print axioms TwoAxisHelicoid.tube_arc_tame_polar_expansion
