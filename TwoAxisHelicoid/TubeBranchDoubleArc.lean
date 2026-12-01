import TwoAxisHelicoid.TubeBranchRootCalculus
import TwoAxisHelicoid.TubeSectorZeroArc

/-!
# Osserman step 2: double arcs at a true branch point

At a true branch point (`(m+1) ∤ n`) of a harmonic conformal map `X`, the points
`z = ζ⁻¹(λ)` and `z' = ζ⁻¹(ωλ)` have the same tangent projection, where `ζ` is the root
coordinate and `ω` a primitive `(m+1)`-st root of unity. Their height difference is

`D(λ) = h(ζ⁻¹ λ) − h(ζ⁻¹(ωλ)) = Re(c (1 − ωⁿ) λⁿ) + O(|λ|^(n+1))`,

in C¹ by `root_height_expansion`. In polar coordinates `λ = t e^{iθ}`, the function
`D(t e^{iθ})/tⁿ` is a C¹-small perturbation of `a(θ) = Re(c (1 − ωⁿ) e^{inθ})`. At a zero of `a`
with `a′ > 0`, `perturbed_simple_zero_arc` gives a continuous arc `θ(t)` of zeros. Then

`γ(s) = ζ⁻¹(s e^{iθ(s)})`, `γ'(s) = ζ⁻¹(ω s e^{iθ(s)})`

are two arcs from `z₀` in the parameter disk with `X ∘ γ = X ∘ γ'`. They are injective and meet
only at `z₀`. These are Osserman's double curves, the input of the V-slit competitor (study
§4.16 (a)).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology InnerProductSpace
open scoped Topology NNReal

/-- The polar parametrization `t e^{iθ}`. -/
def branchPolar (t θ : ℝ) : ℂ := (t : ℂ) * exp (θ * I)

theorem branchPolar_norm {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) : ‖branchPolar t θ‖ = t := by
  rw [branchPolar, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg ht]

theorem branchPolar_pow (t θ : ℝ) (n : ℕ) :
    branchPolar t θ ^ n = ((t ^ n : ℝ) : ℂ) * exp ((n : ℂ) * θ * I) := by
  have reassoc : (n : ℂ) * θ * I = (n : ℂ) * (θ * I) := by ring
  rw [branchPolar, mul_pow, reassoc, Complex.exp_nat_mul, Complex.ofReal_pow]

theorem branchPolar_hasDerivAt (t θ : ℝ) :
    HasDerivAt (fun φ : ℝ => branchPolar t φ) (branchPolar t θ * I) θ := by
  have inner : HasDerivAt (fun w : ℂ => exp (w * I)) (exp ((θ : ℂ) * I) * I) (θ : ℂ) := by
    have base := ((hasDerivAt_id (θ : ℂ)).mul_const I).cexp
    exact base.congr_deriv (by simp)
  have real := inner.comp_ofReal
  have scaled := real.const_mul (t : ℂ)
  exact scaled.congr_deriv (by rw [branchPolar]; ring)

set_option maxHeartbeats 1600000 in
/-- **Double arcs at a true branch point** (Osserman step 2). -/
theorem true_branch_double_arc {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ}
    (harmonic : ∀ᶠ z in 𝓝 z₀, ∀ j, HarmonicAt (fun w => X w j) z)
    {m : ℕ} {Ψ : ℂ → Fin 3 → ℂ} (anΨ : AnalyticAt ℂ Ψ z₀) (Ψ0 : Ψ z₀ ≠ 0)
    (nullΨ : ComplexNull (Ψ z₀))
    (fac : ∀ᶠ z in 𝓝 z₀, immersionComplexCoefficient X z = (z - z₀) ^ m • Ψ z)
    {k : ℕ} {g : ℂ → ℂ} (ang : AnalyticAt ℂ g z₀) (g0 : g z₀ ≠ 0)
    (facν : ∀ᶠ z in 𝓝 z₀, ∑ j, (nullFrameNormal (Ψ z₀) j : ℂ) * Ψ z j = (z - z₀) ^ k * g z)
    (htrue : ¬ (m + 1) ∣ (m + k + 1)) :
    ∃ t₁ > 0, ∃ γ γ' : ℝ → ℂ,
      ContinuousOn γ (Icc 0 t₁) ∧ ContinuousOn γ' (Icc 0 t₁) ∧ γ 0 = z₀ ∧ γ' 0 = z₀ ∧
      InjOn γ (Icc 0 t₁) ∧ InjOn γ' (Icc 0 t₁) ∧
      (∀ s ∈ Icc 0 t₁, ∀ s' ∈ Icc 0 t₁, γ s = γ' s' → s = 0 ∧ s' = 0) ∧
      (∀ s ∈ Icc 0 t₁, X (γ s) = X (γ' s)) ∧
      ∀ ε > 0, ∃ t ∈ Ioc 0 t₁, ∀ s ∈ Icc 0 t, dist (γ s) z₀ < ε ∧ dist (γ' s) z₀ < ε := by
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
  obtain ⟨r₁, r₁pos, hr₁⟩ := Metric.eventually_nhds_iff.mp (est.and (height.and (deriv.and hLg)))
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
    (fun z hz => (hr₁ hz).2.2.2) gc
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
  set t₀ : ℝ := ε / 4 with ht₀
  have t₀pos : 0 < t₀ := by positivity
  set f : ℝ → ℝ → ℝ := fun t θ => D (branchPolar t θ) / t ^ n with hf
  have polarBall : ∀ t ∈ Ioc (0 : ℝ) t₀, ∀ θ : ℝ, branchPolar t θ ∈ ball (0 : ℂ) (ε / 2) := by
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
      |f t θ - a θ| ≤ (2 * C₄) * t := by
    intro t ht θ _
    have tn : 0 < t ^ n := pow_pos ht.1 n
    have bound := D0 (branchPolar t θ) (ball_subset_closedBall (polarBall t ht θ))
    rw [branchPolar_norm ht.1.le, modelValue] at bound
    change |D (branchPolar t θ) / t ^ n - a θ| ≤ 2 * C₄ * t
    have rewrite : D (branchPolar t θ) / t ^ n - a θ = (D (branchPolar t θ) - t ^ n * a θ) / t ^ n := by
      field_simp
    rw [rewrite, abs_div, abs_of_pos tn, div_le_iff₀ tn]
    calc |D (branchPolar t θ) - t ^ n * a θ| ≤ 2 * C₄ * t ^ (n + 1) := bound
      _ = 2 * C₄ * t * t ^ n := by ring
  have derivative : ∀ t ∈ Ioc (0 : ℝ) t₀, ∀ θ ∈ Icc (θ₁ - η) (θ₁ + η),
      ∃ d, HasDerivAt (f t) d θ ∧ |d - a' θ| ≤ (2 * C₅) * t := by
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
    calc |DD (branchPolar t θ * I) - t ^ n * a' θ| ≤ 2 * C₅ * t ^ n * t := bound
      _ = 2 * C₅ * t * t ^ n := by ring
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
    (by positivity : (0 : ℝ) ≤ 2 * C₄ + 2 * C₅) t₀pos zero profileDeriv steep
    (fun t ht θ hθ => (close t ht θ hθ).trans (by nlinarith [ht.1, C₅0]))
    (fun t ht θ hθ => by
      obtain ⟨d, hd, bd⟩ := derivative t ht θ hθ
      exact ⟨d, hd, bd.trans (by nlinarith [ht.1, C₄0])⟩)
    jointly
  -- the arcs
  set lam : ℝ → ℂ := fun s => branchPolar s (θf s) with hlam
  have lamNorm : ∀ s ∈ Icc (0 : ℝ) t₁, ‖lam s‖ = s := fun s hs => branchPolar_norm hs.1 _
  have lamZero : lam 0 = 0 := by
    change branchPolar 0 (θf 0) = 0
    simp [branchPolar]
  have lamBall : ∀ s ∈ Icc (0 : ℝ) t₁, lam s ∈ closedBall (0 : ℂ) (ε / 2) := by
    intro s hs
    rw [mem_closedBall, dist_zero_right, lamNorm s hs]
    linarith [hs.2]
  have ωlamBall : ∀ s ∈ Icc (0 : ℝ) t₁, ω * lam s ∈ closedBall (0 : ℂ) (ε / 2) :=
    fun s hs => ωball _ (lamBall s hs)
  have lamCont : ContinuousOn lam (Icc 0 t₁) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with equal | positive
    · rw [← equal]
      rw [Metric.continuousWithinAt_iff]
      intro e he
      refine ⟨e, he, fun x hx distance => ?_⟩
      rw [lamZero, dist_zero_right, lamNorm x hx]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1] at distance
      exact distance
    · have within : ContinuousWithinAt θf (Ioc 0 t₁) s := θcont s ⟨positive, hs.2⟩
      have nhds : Ioc 0 t₁ ∈ 𝓝[Icc 0 t₁] s := by
        apply mem_nhdsWithin.mpr
        exact ⟨Ioi 0, isOpen_Ioi, positive, fun x hx => ⟨hx.1, hx.2.2⟩⟩
      have θwithin : ContinuousWithinAt θf (Icc 0 t₁) s := within.mono_of_mem_nhdsWithin nhds
      have pathCont : Continuous (fun p : ℝ × ℝ => branchPolar p.1 p.2) :=
        (Complex.continuous_ofReal.comp continuous_fst).mul (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
      have pair : ContinuousWithinAt (fun x => (x, θf x)) (Icc 0 t₁) s :=
        continuousWithinAt_id.prodMk θwithin
      exact ContinuousAt.comp_continuousWithinAt (f := fun x => (x, θf x)) (x := s)
        pathCont.continuousAt pair
  set γ : ℝ → ℂ := fun s => ψ (lam s) with hγ
  set γ' : ℝ → ℂ := fun s => ψ (ω * lam s) with hγ'
  have γcont : ContinuousOn γ (Icc 0 t₁) := ψcont.comp lamCont (fun s hs => lamBall s hs)
  have γ'cont : ContinuousOn γ' (Icc 0 t₁) :=
    ψcont.comp (continuousOn_const.mul lamCont) (fun s hs => ωlamBall s hs)
  have γstart : γ 0 = z₀ := by
    change ψ (lam 0) = z₀
    rw [lamZero, ψ0]
  have γ'start : γ' 0 = z₀ := by
    change ψ (ω * lam 0) = z₀
    rw [lamZero, mul_zero, ψ0]
  have ζγ : ∀ s ∈ Icc (0 : ℝ) t₁, ζ (γ s) = lam s := fun s hs => (pre _ (lamBall s hs)).2.2.1
  have ζγ' : ∀ s ∈ Icc (0 : ℝ) t₁, ζ (γ' s) = ω * lam s :=
    fun s hs => (pre _ (ωlamBall s hs)).2.2.1
  refine ⟨t₁, t₁pos, γ, γ', γcont, γ'cont, γstart, γ'start, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs s' hs' equal
    have h1 : lam s = lam s' := by rw [← ζγ s hs, ← ζγ s' hs', equal]
    have h2 := congrArg norm h1
    rw [lamNorm s hs, lamNorm s' hs'] at h2
    exact h2
  · intro s hs s' hs' equal
    have h1 : ω * lam s = ω * lam s' := by rw [← ζγ' s hs, ← ζγ' s' hs', equal]
    have h2 := congrArg norm h1
    rw [norm_mul, norm_mul, ωnorm, one_mul, one_mul, lamNorm s hs, lamNorm s' hs'] at h2
    exact h2
  · intro s hs s' hs' equal
    have h1 : lam s = ω * lam s' := by rw [← ζγ s hs, ← ζγ' s' hs', equal]
    have h2 := congrArg norm h1
    rw [norm_mul, ωnorm, one_mul, lamNorm s hs, lamNorm s' hs'] at h2
    rw [← h2] at h1
    by_cases zero : s = 0
    · exact ⟨zero, by rw [← h2]; exact zero⟩
    · exfalso
      have positive : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm zero)
      have nonzero : lam s ≠ 0 := by
        intro h0
        have := lamNorm s hs
        rw [h0, norm_zero] at this
        exact positive.ne this
      have h3 : (1 - ω) * lam s = 0 := by linear_combination h1
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact ω1 (sub_eq_zero.mp h4).symm
      · exact nonzero h4
  · intro s hs
    rcases eq_or_lt_of_le hs.1 with equal | positive
    · rw [← equal, γstart, γ'start]
    · have hsIoc : s ∈ Ioc (0 : ℝ) t₁ := ⟨positive, hs.2⟩
      obtain ⟨-, fzero, -⟩ := θprop s hsIoc
      have heightZero : D (lam s) = 0 := by
        have sn : 0 < s ^ n := pow_pos positive n
        change D (branchPolar s (θf s)) / s ^ n = 0 at fzero
        rcases div_eq_zero_iff.mp fzero with h0 | h0
        · exact h0
        · exact absurd h0 sn.ne'
      have p1 := pre (lam s) (lamBall s hs)
      have p2 := pre (ω * lam s) (ωlamBall s hs)
      have h1 : ((m:ℝ)+1)•nullFrameProjection (Ψ z₀) (X (ψ (lam s))-X z₀)=
          ((m:ℝ)+1)•nullFrameProjection (Ψ z₀) (X (ψ (ω * lam s))-X z₀) := by
        rw [hpow _ p1.1, hpow _ p2.1, p1.2.2.1, p2.2.2.1, mul_pow ω (lam s) (m+1),
          hω.pow_eq_one, one_mul]
      have hπ : nullFrameProjection (Ψ z₀) (X (ψ (lam s))-X (ψ (ω * lam s)))=0 := by
        have hm' : ((m:ℝ)+1)≠0 := by positivity
        have h2 := (smul_right_inj hm').mp h1
        rw [show X (ψ (lam s))-X (ψ (ω * lam s))=(X (ψ (lam s))-X z₀)-(X (ψ (ω * lam s))-X z₀)
          by abel, map_sub, h2, sub_self]
      have hνeq : ∑ j,nullFrameNormal (Ψ z₀) j*(X (ψ (lam s))-X (ψ (ω * lam s))) j=0 := by
        have h2 : h (ψ (lam s))-h (ψ (ω * lam s))=
            ∑ j,nullFrameNormal (Ψ z₀) j*(X (ψ (lam s))-X (ψ (ω * lam s))) j := by
          simp only [hh,hν,branchHeight,Pi.sub_apply]
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [← h2]
        exact heightZero
      exact sub_eq_zero.mp (nullFrame_injective nullΨ Ψ0 hπ hνeq)
  · intro e he
    refine ⟨min t₁ (e / 3), ⟨lt_min t₁pos (by linarith), min_le_left _ _⟩, ?_⟩
    intro s hs
    have hsI : s ∈ Icc (0 : ℝ) t₁ := ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
    have small : s ≤ e / 3 := hs.2.trans (min_le_right _ _)
    have d1 := (pre (lam s) (lamBall s hsI)).2.2.2.1
    have d2 := (pre (ω * lam s) (ωlamBall s hsI)).2.2.2.1
    rw [lamNorm s hsI] at d1
    rw [norm_mul, ωnorm, one_mul, lamNorm s hsI] at d2
    constructor
    · change dist (ψ (lam s)) z₀ < e
      rw [dist_eq_norm]
      linarith
    · change dist (ψ (ω * lam s)) z₀ < e
      rw [dist_eq_norm]
      linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.branchPolar_hasDerivAt
#print axioms TwoAxisHelicoid.true_branch_double_arc
