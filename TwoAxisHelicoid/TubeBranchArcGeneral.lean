import TwoAxisHelicoid.TubeBranchArcCharts

/-!
# Preparation for exceptional branch points

The non-exceptional producer `true_branch_double_arc_charts` needs `¬ (m+1) ∣ n`. The planned
exceptional producer (branch-point-study §6, B1–B3) must instead start from a polar expansion
`D = R^N (P(Θ) + R Q)` of the height difference. This file supplies every step of B3 that does not
depend on B1–B2, so that B3 only has to establish that expansion:

* `branch_rotation_facts`, `branch_rotation_polar`: the rotation `ω = e^{2πi/(m+1)}`, which acts
  on polar coordinates by `Θ ↦ Θ + 2π/(m+1)`.
* `branch_root_inverse_data`: the inverse root coordinate `ψ` at *every* branch point, with no
  divisibility hypothesis. It is continuous, injective, C^∞ away from `0`, has derivative within
  `1/2` of the identity, carries smooth sheets, and satisfies the projection identity. It is a
  right inverse of `branchRootCoordinate` with values in a ball where that coordinate is injective,
  so any other local inverse (for instance B1's polar map) agrees with it.
* `polar_profile_cos`: `c cos(N(Θ − Θ₀)) = Re(c e^{−iNΘ₀} e^{iNΘ})`, converting B2's leading term.
* `polar_zero_arc`: a zero arc with positive angular derivative, from a polar expansion
  `D(t e^{iφ}) = tⁿ (Re(c' e^{inφ}) + t Q(t, φ))` with `Q`, `∂_φ Q` bounded.
* `osserman_arc_datum_of_polar_expansion`: inverse-root data plus such an expansion of
  `D = h∘ψ − h∘ψ∘(ω·)` gives the full `OssermanArcDatum`: double arcs, smoothness,
  transversality and straightening charts.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology InnerProductSpace
open scoped Topology NNReal

/-! ### The rotation of the sheets -/

theorem branch_rotation_facts {m : ℕ} (hm : 1 ≤ m) :
    IsPrimitiveRoot (exp (2 * Real.pi * I / ((m + 1 : ℕ) : ℂ))) (m + 1) ∧
      exp (2 * Real.pi * I / ((m + 1 : ℕ) : ℂ)) ^ (m + 1) = 1 ∧
      exp (2 * Real.pi * I / ((m + 1 : ℕ) : ℂ)) ≠ 1 ∧
      ‖exp (2 * Real.pi * I / ((m + 1 : ℕ) : ℂ))‖ = 1 := by
  have hω : IsPrimitiveRoot (exp (2 * Real.pi * I / ((m + 1 : ℕ) : ℂ))) (m + 1) :=
    Complex.isPrimitiveRoot_exp (m + 1) (Nat.succ_ne_zero m)
  refine ⟨hω, hω.pow_eq_one, hω.ne_one (by omega), ?_⟩
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero m)).mp
    (by rw [← norm_pow, hω.pow_eq_one, norm_one])

theorem branch_rotation_polar (m : ℕ) (R Θ : ℝ) :
    exp (2 * Real.pi * I / ((m + 1 : ℕ) : ℂ)) * branchPolar R Θ =
      branchPolar R (Θ + 2 * Real.pi / ((m : ℝ) + 1)) := by
  unfold branchPolar
  rw [mul_left_comm, ← Complex.exp_add]
  have arg : 2 * (Real.pi : ℂ) * I / ((m + 1 : ℕ) : ℂ) + (Θ : ℂ) * I =
      ((Θ + 2 * Real.pi / ((m : ℝ) + 1) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [arg]

/-! ### The inverse root coordinate at an arbitrary branch point -/

set_option maxHeartbeats 1600000 in
/-- **The inverse root coordinate at any branch point.** No divisibility hypothesis: this holds at
non-exceptional, exceptional and false branch points alike. -/
theorem branch_root_inverse_data {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ}
    (harmonic : ∀ᶠ z in 𝓝 z₀, ∀ j, HarmonicAt (fun w => X w j) z)
    {m : ℕ} {Ψ : ℂ → Fin 3 → ℂ} (anΨ : AnalyticAt ℂ Ψ z₀) (Ψ0 : Ψ z₀ ≠ 0)
    (nullΨ : ComplexNull (Ψ z₀))
    (fac : ∀ᶠ z in 𝓝 z₀, immersionComplexCoefficient X z = (z - z₀) ^ m • Ψ z) :
    ∃ (r : ℝ) (ψ : ℂ → ℂ) (Lψ : ℂ → ℂ →L[ℝ] ℂ),
      0 < r ∧ ψ 0 = z₀ ∧ ContinuousOn ψ (closedBall 0 r) ∧ InjOn ψ (closedBall 0 r) ∧
      (∀ l ∈ closedBall (0:ℂ) r, ‖ψ l - z₀‖ ≤ 2 * ‖l‖) ∧
      (∀ l ∈ ball (0:ℂ) r, l ≠ 0 → HasFDerivAt ψ (Lψ l) l ∧ ∀ w, ‖Lψ l w - w‖ ≤ ‖w‖ / 2) ∧
      (∀ l ∈ ball (0:ℂ) r, l ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) ψ l) ∧
      (∀ l ∈ closedBall (0:ℂ) r, ContDiffAt ℝ (⊤ : ℕ∞) X (ψ l)) ∧
      (∀ l ∈ closedBall (0:ℂ) r,
        ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X (ψ l) - X z₀) = l ^ (m+1)) ∧
      (∀ l ∈ closedBall (0:ℂ) r, branchRootCoordinate
        (fun z => ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X z - X z₀)) z₀ m (ψ l) = l) ∧
      ∃ ρ > 0, InjOn (branchRootCoordinate
          (fun z => ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X z - X z₀)) z₀ m) (ball z₀ ρ) ∧
        ∀ l ∈ closedBall (0:ℂ) r, ψ l ∈ ball z₀ ρ := by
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
  set κ₀ := 5 * (C₂ + ((m : ℝ) + 1) * C₁) + 3 * C₁ with hκ₀
  obtain ⟨r₁, r₁pos, hr₁⟩ := Metric.eventually_nhds_iff.mp (est.and harmonic)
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
  -- smoothness of the sheets and of the inverse root coordinate
  have Xsmooth : ∀ l ∈ closedBall (0:ℂ) (ε/2), ContDiffAt ℝ (⊤ : ℕ∞) X (ψ l) := by
    intro l hl
    have harmonicAt := (hr₁ (pre l hl).2.1).2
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
    have harmonicAt := (hr₁ hr).2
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
  refine ⟨ε / 2, ψ, Lψ, by positivity, ψ0, ψcont, ψinj, fun l hl => (pre l hl).2.2.2.1, halfBound,
    ψsmooth, Xsmooth, projection, fun l hl => (pre l hl).2.2.1, ρ, ρpos, inj,
    fun l hl => (pre l hl).1⟩

/-! ### A zero arc from a polar expansion -/

theorem polar_profile_cos (c Θ₀ φ : ℝ) (n : ℕ) :
    ((c : ℂ) * exp (-((n : ℂ) * Θ₀ * I)) * exp ((n : ℂ) * φ * I)).re =
      c * Real.cos (n * (φ - Θ₀)) := by
  rw [mul_assoc, ← Complex.exp_add]
  have arg : -((n : ℂ) * Θ₀ * I) + (n : ℂ) * φ * I = ((n * (φ - Θ₀) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [arg, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem polar_profile_ne_zero {c : ℝ} (hc : c ≠ 0) (Θ₀ : ℝ) (n : ℕ) :
    (c : ℂ) * exp (-((n : ℂ) * Θ₀ * I)) ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr hc) (Complex.exp_ne_zero _)

set_option maxHeartbeats 1600000 in
/-- **A zero arc from a polar expansion.** Suppose `D (t e^{iφ}) = tⁿ (Re(c' e^{inφ}) + t Q(t, φ))`
for `0 < t < R₁`, where `c' ≠ 0`, `Q` and `∂_φ Q` are bounded and `Q` is jointly continuous. Then `D`
vanishes along a continuous arc `s ↦ s e^{iθ(s)}`, and its angular derivative is positive there. -/
theorem polar_zero_arc {D : ℂ → ℝ} {c' : ℂ} {n : ℕ} (n1 : 1 ≤ n) (c'0 : c' ≠ 0)
    {R₁ K : ℝ} (positiveR : 0 < R₁) (K0 : 0 ≤ K) {Q Q' : ℝ → ℝ → ℝ}
    (polar : ∀ t ∈ Ioo 0 R₁, ∀ φ : ℝ,
      D (branchPolar t φ) = t ^ n * ((c' * exp ((n : ℂ) * φ * I)).re + t * Q t φ))
    (boundQ : ∀ t ∈ Ioo 0 R₁, ∀ φ : ℝ, |Q t φ| ≤ K)
    (derivQ : ∀ t ∈ Ioo 0 R₁, ∀ φ : ℝ, HasDerivAt (Q t) (Q' t φ) φ ∧ |Q' t φ| ≤ K)
    (jointQ : ContinuousOn (fun p : ℝ × ℝ => Q p.1 p.2) (Ioo 0 R₁ ×ˢ univ))
    (differentiable : ∀ t ∈ Ioo 0 R₁, ∀ φ : ℝ, DifferentiableAt ℝ D (branchPolar t φ)) :
    ∃ t₁ > 0, t₁ < R₁ ∧ ∃ θ : ℝ → ℝ, ContinuousOn θ (Ioc 0 t₁) ∧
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
  obtain ⟨t₁, t₁pos, t₁t₀, θf, θcont, θprop⟩ := perturbed_simple_zero_arc ηpos αpos K0 t₀pos zero
    profileDeriv steep close derivative jointly
  -- shorten the arc so that the angular derivative stays positive
  set t₂ := min t₁ (α / (2 * K + 1)) with ht₂
  have t₂pos : 0 < t₂ := lt_min t₁pos (by positivity)
  have t₂t₁ : t₂ ≤ t₁ := min_le_left _ _
  have t₂small : K * t₂ ≤ α / 2 := by
    have h1 : t₂ ≤ α / (2 * K + 1) := min_le_right _ _
    have h2 : t₂ * (2 * K + 1) ≤ α := (le_div_iff₀ (by positivity)).mp h1
    nlinarith [t₂pos]
  refine ⟨t₂, t₂pos, by linarith [t₂t₁, t₁t₀], θf, θcont.mono (Ioc_subset_Ioc_right t₂t₁), ?_⟩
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

/-! ### The arc datum from a polar expansion -/

/-- **The Osserman arc datum from a polar expansion of the height difference.** This is the
interface for the exceptional producer (branch-point-study §6, B3). Here
* `ψ`, `Lψ`, `ω` are inverse-root-coordinate data, e.g. from `branch_root_inverse_data` and
  `branch_rotation_facts`;
* the expansion `D(t e^{iφ}) = tⁿ (Re(c' e^{inφ}) + t Q(t, φ))` of
  `D = h∘ψ − h∘ψ∘(ω·)` is the output of B1–B2, converted with `polar_profile_cos` and
  `branch_rotation_polar`. -/
theorem osserman_arc_datum_of_polar_expansion {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ} {m : ℕ}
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
    {c' : ℂ} {n : ℕ} (n1 : 1 ≤ n) (c'0 : c' ≠ 0) {R₁ K : ℝ} (positiveR : 0 < R₁)
    (R₁r : R₁ ≤ r / 2) (K0 : 0 ≤ K) {Q Q' : ℝ → ℝ → ℝ}
    (polar : ∀ t ∈ Ioo 0 R₁, ∀ φ : ℝ,
      branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ (branchPolar t φ)) -
          branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ (ω * branchPolar t φ)) =
        t ^ n * ((c' * exp ((n : ℂ) * φ * I)).re + t * Q t φ))
    (boundQ : ∀ t ∈ Ioo 0 R₁, ∀ φ : ℝ, |Q t φ| ≤ K)
    (derivQ : ∀ t ∈ Ioo 0 R₁, ∀ φ : ℝ, HasDerivAt (Q t) (Q' t φ) φ ∧ |Q' t φ| ≤ K)
    (jointQ : ContinuousOn (fun p : ℝ × ℝ => Q p.1 p.2) (Ioo 0 R₁ ×ˢ univ)) :
    ∃ (t₁ : ℝ) (θ : ℝ → ℝ), OssermanArcDatum X z₀ t₁ (fun s => ψ (branchPolar s (θ s)))
      (fun s => ψ (ω * branchPolar s (θ s))) (fun z => ψ (polarChart θ z))
      (fun z => ψ (ω * polarChart θ z)) := by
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
  obtain ⟨t₁, t₁pos, t₁R, θ, θcont, θprop⟩ :=
    polar_zero_arc (D := fun y => branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ y) -
        branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ (ω * y)))
      n1 c'0 positiveR K0 polar boundQ derivQ jointQ differentiable
  exact ⟨t₁, θ, osserman_arc_datum_of_zero_arc Ψ0 nullΨ ωpow ω1 ωnorm ψ0 ψcont ψinj ψnear ψderiv
    ψsmooth Xsmooth projection t₁pos (by linarith) θcont θprop⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.branch_rotation_facts
#print axioms TwoAxisHelicoid.branch_rotation_polar
#print axioms TwoAxisHelicoid.branch_root_inverse_data
#print axioms TwoAxisHelicoid.polar_profile_cos
#print axioms TwoAxisHelicoid.polar_zero_arc
#print axioms TwoAxisHelicoid.osserman_arc_datum_of_polar_expansion
