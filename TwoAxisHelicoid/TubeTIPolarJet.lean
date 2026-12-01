import TwoAxisHelicoid.TubeBranchPolarAnalytic
import Mathlib.Analysis.Calculus.Taylor

/-!
# Polar jets of analytic functions on a strip

Branch-point-study §3, Lemma 3.2 (B2, analytic part). `F : ℝ × ℝ → ℝ` is analytic on the strip
`|R| < r` and `2π`-periodic in `Θ`. Its radial and angular partial derivatives are
`radialPartial F = ∂_R F` and `angularPartial F = ∂_Θ F`.

* `radialPartial_iterate_eq`: `∂_R^d F (R, Θ)` is the `d`-th derivative of `R ↦ F(R, Θ)`.
* `radialPartial_iterate_angular`: `∂_R^d ∂_Θ F = ∂_Θ ∂_R^d F` (mixed partials commute).
* `polar_uniform_taylor`: if `∂_R^d F(0, ·) ≡ 0` for `d < N`, then
  `|F(R, Θ) − R^N/N! · ∂_R^N F(0, Θ)| ≤ K R^{N+1}` uniformly in `Θ`, by periodicity and compactness.
* `polar_analytic_dichotomy`: either `F ≡ 0` on the strip, or there is a least `N` with
  `∂_R^N F(0, ·) ≢ 0`.
* `radial_jets_vanish_of_bound`: `|F(R, Θ)| ≤ C Rⁿ` for small `R > 0` forces `∂_R^d F(0, ·) ≡ 0`
  for `d < n`.

**Clash-free copy (2026-11-29, batch 15).** This module is a verbatim copy of
TwoAxisHelicoid/TubeBranchPolarJet.lean in the namespace `TwoAxisHelicoid.TI`. The original chain declares
`TwoAxisHelicoid.radialPartial`, which clashes with TwoAxisHelicoid/PolarLengthCalculus.lean, a dependency of
TwoAxisHelicoid/TubeStableDisk.lean and TwoAxisHelicoid/ConformalDomainRegularLocus.lean. So the original chain
cannot be imported together with the F6 Morrey-disk API. Use this `TwoAxisHelicoid.TI` chain instead.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.TI
open Complex Set Metric Filter Topology InnerProductSpace
open scoped Topology NNReal Nat

/-- The radial partial derivative `∂_R F`. -/
def radialPartial (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ F p (1, 0)

/-- The angular partial derivative `∂_Θ F`. -/
def angularPartial (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ F p (0, 1)

/-- The strip `|R| < r`. -/
def polarStrip (r : ℝ) : Set (ℝ × ℝ) := {p | |p.1| < r}

theorem polarStrip_open (r : ℝ) : IsOpen (polarStrip r) :=
  isOpen_lt (continuous_abs.comp continuous_fst) continuous_const

theorem radialPartial_analytic {F : ℝ × ℝ → ℝ} {r : ℝ}
    (analytic : AnalyticOnNhd ℝ F (polarStrip r)) :
    AnalyticOnNhd ℝ (radialPartial F) (polarStrip r) := fun p hp =>
  ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).analyticAt _).comp (analytic.fderiv p hp)

theorem angularPartial_analytic {F : ℝ × ℝ → ℝ} {r : ℝ}
    (analytic : AnalyticOnNhd ℝ F (polarStrip r)) :
    AnalyticOnNhd ℝ (angularPartial F) (polarStrip r) := fun p hp =>
  ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).analyticAt _).comp (analytic.fderiv p hp)

theorem radialPartial_iterate_analytic {F : ℝ × ℝ → ℝ} {r : ℝ}
    (analytic : AnalyticOnNhd ℝ F (polarStrip r)) (d : ℕ) :
    AnalyticOnNhd ℝ (radialPartial^[d] F) (polarStrip r) := by
  induction d with
  | zero => exact analytic
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact radialPartial_analytic ih

theorem radial_hasDerivAt {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hF : DifferentiableAt ℝ F p) :
    HasDerivAt (fun R => F (R, p.2)) (radialPartial F p) p.1 := by
  have line : HasDerivAt (fun R : ℝ => (R, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact hF.hasFDerivAt.comp_hasDerivAt_of_eq p.1 line rfl

theorem angular_hasDerivAt {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hF : DifferentiableAt ℝ F p) :
    HasDerivAt (fun Θ => F (p.1, Θ)) (angularPartial F p) p.2 := by
  have line : HasDerivAt (fun Θ : ℝ => (p.1, Θ)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact hF.hasFDerivAt.comp_hasDerivAt_of_eq p.2 line rfl

/-- **Iterated radial partials are derivatives of the radial restriction.** -/
theorem radialPartial_iterate_eq {F : ℝ × ℝ → ℝ} {r : ℝ}
    (analytic : AnalyticOnNhd ℝ F (polarStrip r)) (d : ℕ) :
    ∀ p ∈ polarStrip r, iteratedDeriv d (fun R => F (R, p.2)) p.1 = (radialPartial^[d] F) p := by
  induction d with
  | zero => intro p _; simp
  | succ d ih =>
    intro p hp
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have near : (iteratedDeriv d fun R => F (R, p.2)) =ᶠ[𝓝 p.1]
        fun R => (radialPartial^[d] F) (R, p.2) := by
      have mem : {R : ℝ | |R| < r} ∈ 𝓝 p.1 :=
        (isOpen_lt continuous_abs continuous_const).mem_nhds hp
      filter_upwards [mem] with R hR
      exact ih (R, p.2) hR
    rw [near.deriv_eq]
    exact (radial_hasDerivAt
      ((radialPartial_iterate_analytic analytic d) p hp).differentiableAt).deriv

/-- **Mixed partials commute.** -/
theorem radialPartial_angular {F : ℝ × ℝ → ℝ} {r : ℝ}
    (analytic : AnalyticOnNhd ℝ F (polarStrip r)) {p : ℝ × ℝ} (hp : p ∈ polarStrip r) :
    radialPartial (angularPartial F) p = angularPartial (radialPartial F) p := by
  have hF := analytic p hp
  have diff2 : DifferentiableAt ℝ (fderiv ℝ F) p := (hF.fderiv).differentiableAt
  have sym := (hF.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)
  unfold radialPartial angularPartial
  have e1 : fderiv ℝ (fun q => fderiv ℝ F q ((0 : ℝ), (1 : ℝ))) p =
      (fderiv ℝ (fderiv ℝ F) p).flip ((0 : ℝ), (1 : ℝ)) := by
    rw [fderiv_clm_apply diff2 (differentiableAt_const _), fderiv_const_apply,
      ContinuousLinearMap.comp_zero, zero_add]
  have e2 : fderiv ℝ (fun q => fderiv ℝ F q ((1 : ℝ), (0 : ℝ))) p =
      (fderiv ℝ (fderiv ℝ F) p).flip ((1 : ℝ), (0 : ℝ)) := by
    rw [fderiv_clm_apply diff2 (differentiableAt_const _), fderiv_const_apply,
      ContinuousLinearMap.comp_zero, zero_add]
  rw [e1, e2, ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply]
  exact sym _ _

theorem radialPartial_iterate_angular {F : ℝ × ℝ → ℝ} {r : ℝ}
    (analytic : AnalyticOnNhd ℝ F (polarStrip r)) (d : ℕ) :
    ∀ p ∈ polarStrip r,
      (radialPartial^[d] (angularPartial F)) p = angularPartial (radialPartial^[d] F) p := by
  induction d with
  | zero => intro p _; simp
  | succ d ih =>
    intro p hp
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have near : radialPartial^[d] (angularPartial F) =ᶠ[𝓝 p]
        angularPartial (radialPartial^[d] F) := by
      filter_upwards [(polarStrip_open r).mem_nhds hp] with q hq
      exact ih q hq
    have step : radialPartial (radialPartial^[d] (angularPartial F)) p =
        radialPartial (angularPartial (radialPartial^[d] F)) p := by
      show fderiv ℝ (radialPartial^[d] (angularPartial F)) p ((1 : ℝ), (0 : ℝ)) =
        fderiv ℝ (angularPartial (radialPartial^[d] F)) p ((1 : ℝ), (0 : ℝ))
      rw [near.fderiv_eq]
    rw [step]
    exact radialPartial_angular (radialPartial_iterate_analytic analytic d) hp

theorem radialPartial_periodic {F : ℝ × ℝ → ℝ} {c : ℝ}
    (periodic : ∀ p : ℝ × ℝ, F (p.1, p.2 + c) = F p) (p : ℝ × ℝ) :
    radialPartial F (p.1, p.2 + c) = radialPartial F p := by
  have shift : (fun q : ℝ × ℝ => F (q + ((0 : ℝ), c))) = F := by
    funext q
    have e : q + ((0 : ℝ), c) = (q.1, q.2 + c) := by ext <;> simp
    rw [e]
    exact periodic q
  have point : (p.1, p.2 + c) = p + ((0 : ℝ), c) := by ext <;> simp
  unfold radialPartial
  rw [point, ← fderiv_comp_add_right, shift]

theorem angularPartial_periodic {F : ℝ × ℝ → ℝ} {c : ℝ}
    (periodic : ∀ p : ℝ × ℝ, F (p.1, p.2 + c) = F p) (p : ℝ × ℝ) :
    angularPartial F (p.1, p.2 + c) = angularPartial F p := by
  have shift : (fun q : ℝ × ℝ => F (q + ((0 : ℝ), c))) = F := by
    funext q
    have e : q + ((0 : ℝ), c) = (q.1, q.2 + c) := by ext <;> simp
    rw [e]
    exact periodic q
  have point : (p.1, p.2 + c) = p + ((0 : ℝ), c) := by ext <;> simp
  unfold angularPartial
  rw [point, ← fderiv_comp_add_right, shift]

theorem radialPartial_iterate_periodic {F : ℝ × ℝ → ℝ} {c : ℝ}
    (periodic : ∀ p : ℝ × ℝ, F (p.1, p.2 + c) = F p) (d : ℕ) (p : ℝ × ℝ) :
    (radialPartial^[d] F) (p.1, p.2 + c) = (radialPartial^[d] F) p := by
  induction d generalizing p with
  | zero => exact periodic p
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact radialPartial_periodic (fun q => ih q) p

/-- **A uniform radial Taylor bound.** -/
theorem polar_uniform_taylor {F : ℝ × ℝ → ℝ} {r R₁ : ℝ}
    (analytic : AnalyticOnNhd ℝ F (polarStrip r)) (R₁pos : 0 < R₁) (R₁r : R₁ < r)
    (periodic : ∀ p : ℝ × ℝ, F (p.1, p.2 + 2 * Real.pi) = F p) (N : ℕ)
    (vanish : ∀ d < N, ∀ Θ, (radialPartial^[d] F) (0, Θ) = 0) :
    ∃ K ≥ 0, ∀ R ∈ Icc 0 R₁, ∀ Θ,
      |F (R, Θ) - R ^ N / (N ! : ℝ) * (radialPartial^[N] F) (0, Θ)| ≤ K * R ^ (N + 1) := by
  have compact : IsCompact (Icc (0 : ℝ) R₁ ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  have inStrip : ∀ y ∈ Icc (0 : ℝ) R₁, ∀ Θ : ℝ, (y, Θ) ∈ polarStrip r := by
    intro y hy Θ
    change |y| < r
    rw [abs_of_nonneg hy.1]
    linarith [hy.2]
  have cont : ContinuousOn (radialPartial^[N + 1] F) (Icc (0 : ℝ) R₁ ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    fun q hq => ((radialPartial_iterate_analytic analytic (N + 1)) q
      (inStrip q.1 hq.1 q.2)).continuousAt.continuousWithinAt
  obtain ⟨K₀, hK₀⟩ := compact.exists_bound_of_continuousOn cont
  have bound : ∀ y ∈ Icc (0 : ℝ) R₁, ∀ Θ : ℝ, |(radialPartial^[N + 1] F) (y, Θ)| ≤ K₀ := by
    intro y hy Θ
    have per : Function.Periodic (fun ang => (radialPartial^[N + 1] F) (y, ang)) (2 * Real.pi) :=
      fun ang => radialPartial_iterate_periodic periodic (N + 1) (y, ang)
    obtain ⟨ang, hang, e⟩ := per.exists_mem_Ico₀ (by positivity) Θ
    rw [e]
    exact hK₀ (y, ang) ⟨hy, Ico_subset_Icc_self hang⟩
  have K₀nonneg : 0 ≤ K₀ := (abs_nonneg _).trans (bound 0 ⟨le_rfl, R₁pos.le⟩ 0)
  refine ⟨K₀ / (N ! : ℝ), by positivity, ?_⟩
  intro R hR Θ
  set g : ℝ → ℝ := fun y => F (y, Θ) with hg
  have smooth : ∀ y ∈ Icc (0 : ℝ) R₁, ContDiffAt ℝ (⊤ : ℕ∞) g y := by
    intro y hy
    exact ((analytic (y, Θ) (inStrip y hy Θ)).comp_of_eq
      (analyticAt_id.prod analyticAt_const) rfl).contDiffAt
  have within : ∀ k, ∀ y ∈ Icc (0 : ℝ) R₁,
      iteratedDerivWithin k g (Icc 0 R₁) y = (radialPartial^[k] F) (y, Θ) := by
    intro k y hy
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc R₁pos)
      ((smooth y hy).of_le (by exact_mod_cast le_top)) hy]
    exact radialPartial_iterate_eq analytic k (y, Θ) (inStrip y hy Θ)
  have taylor := taylor_mean_remainder_bound (f := g) (n := N) R₁pos.le
    (fun y hy => ((smooth y hy).of_le (by exact_mod_cast le_top)).contDiffWithinAt) hR
    (fun y hy => by
      rw [within (N + 1) y hy, Real.norm_eq_abs]
      exact bound y hy Θ)
  have zero₀ : (0 : ℝ) ∈ Icc (0 : ℝ) R₁ := ⟨le_rfl, R₁pos.le⟩
  have poly : taylorWithinEval g N (Icc 0 R₁) 0 R =
      R ^ N / (N ! : ℝ) * (radialPartial^[N] F) (0, Θ) := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, within N 0 zero₀]
    · rw [smul_eq_mul, sub_zero]
      field_simp
    · intro k hk
      rw [within k 0 zero₀, vanish k (Finset.mem_range.mp hk) Θ, smul_zero]
  rw [poly, Real.norm_eq_abs, sub_zero] at taylor
  calc |F (R, Θ) - R ^ N / (N ! : ℝ) * (radialPartial^[N] F) (0, Θ)|
      ≤ K₀ * R ^ (N + 1) / (N ! : ℝ) := taylor
    _ = K₀ / (N ! : ℝ) * R ^ (N + 1) := by ring

/-- **The dichotomy for analytic functions on the strip.** -/
theorem polar_analytic_dichotomy {F : ℝ × ℝ → ℝ} {r : ℝ}
    (analytic : AnalyticOnNhd ℝ F (polarStrip r)) :
    (∀ p ∈ polarStrip r, F p = 0) ∨
      ∃ N : ℕ, (∀ d < N, ∀ Θ, (radialPartial^[d] F) (0, Θ) = 0) ∧
        ∃ Θ, (radialPartial^[N] F) (0, Θ) ≠ 0 := by
  classical
  by_cases h : ∃ N : ℕ, ∃ Θ, (radialPartial^[N] F) (0, Θ) ≠ 0
  · right
    refine ⟨Nat.find h, fun d hd Θ => ?_, Nat.find_spec h⟩
    by_contra hne
    exact Nat.find_min h hd ⟨Θ, hne⟩
  · left
    push Not at h
    intro p hp
    have rpos : 0 < r := lt_of_le_of_lt (abs_nonneg _) hp
    set g : ℝ → ℝ := fun R => F (R, p.2) with hg
    have analyticg : AnalyticOnNhd ℝ g (Ioo (-r) r) := by
      intro R hR
      have mem : (R, p.2) ∈ polarStrip r := by
        change |R| < r
        exact abs_lt.mpr hR
      exact (analytic _ mem).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    have zero₀ : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, rpos⟩
    have allLe : ∀ n : ℕ, (n : ℕ∞) ≤ analyticOrderAt g 0 := by
      intro n
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (analyticg 0 zero₀)]
      intro i _
      have mem : ((0 : ℝ), p.2) ∈ polarStrip r := by
        change |(0 : ℝ)| < r
        simpa using rpos
      rw [radialPartial_iterate_eq analytic i (0, p.2) mem]
      exact h i p.2
    have top : analyticOrderAt g 0 = ⊤ := by
      by_contra hne
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
      have := allLe (k + 1)
      rw [← hk] at this
      have : k + 1 ≤ k := by exact_mod_cast this
      omega
    have eventually := analyticOrderAt_eq_top.mp top
    have eqOn := analyticg.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo
      zero₀ eventually
    have mem : p.1 ∈ Ioo (-r) r := abs_lt.mp hp
    have := eqOn mem
    simpa [hg] using this

/-- **Radial jets vanish below a power bound.** -/
theorem radial_jets_vanish_of_bound {F : ℝ × ℝ → ℝ} {r : ℝ} (rpos : 0 < r)
    (analytic : AnalyticOnNhd ℝ F (polarStrip r)) {n : ℕ} {C ρ : ℝ} (ρpos : 0 < ρ)
    (bound : ∀ R Θ, 0 < R → R < ρ → |F (R, Θ)| ≤ C * R ^ n) :
    ∀ d < n, ∀ Θ, (radialPartial^[d] F) (0, Θ) = 0 := by
  intro d hd Θ
  set g : ℝ → ℝ := fun R => F (R, Θ) with hg
  have mem₀ : ((0 : ℝ), Θ) ∈ polarStrip r := by
    change |(0 : ℝ)| < r
    simpa using rpos
  have analyticg : AnalyticAt ℝ g 0 :=
    (analytic _ mem₀).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have orderLe : (n : ℕ∞) ≤ analyticOrderAt g 0 := by
    by_contra hlt
    push Not at hlt
    have hne : analyticOrderAt g 0 ≠ ⊤ := ne_top_of_lt hlt
    obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.mp hne
    have jn : j < n := by
      rw [← hj] at hlt
      exact_mod_cast hlt
    obtain ⟨G, anG, G0, hG⟩ := (analyticg.analyticOrderAt_eq_natCast (n := j)).mp hj.symm
    -- near `0`, `|G| ≥ |G 0| / 2`
    have Gnear : ∀ᶠ R in 𝓝 (0 : ℝ), |G 0| / 2 ≤ |G R| := by
      have tend := (anG.continuousAt.abs).tendsto
      have half : |G 0| / 2 < |G 0| := by
        have := abs_pos.mpr G0
        linarith
      exact (tend.eventually (lt_mem_nhds half)).mono fun R hR => hR.le
    obtain ⟨δ, δpos, hδ⟩ := Metric.eventually_nhds_iff.mp (hG.and Gnear)
    -- pick a small positive radius
    have Gpos : 0 < |G 0| / 2 := by
      have := abs_pos.mpr G0
      linarith
    set t := min (min (δ / 2) (ρ / 2)) (min 1 ((|G 0| / 2) / (|C| + 1))) with ht
    have tpos : 0 < t := lt_min (lt_min (by positivity) (by positivity)) (lt_min one_pos (by positivity))
    have tδ : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos tpos]
      have h1 : t ≤ δ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith
    have tρ : t < ρ := by
      have h1 : t ≤ ρ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
      linarith
    have tsmall : t ≤ (|G 0| / 2) / (|C| + 1) := le_trans (min_le_right _ _) (min_le_right _ _)
    obtain ⟨value, lower⟩ := hδ tδ
    have upper := bound t Θ tpos tρ
    rw [show F (t, Θ) = g t from rfl, value, sub_zero, smul_eq_mul, abs_mul,
      abs_of_pos (pow_pos tpos j)] at upper
    -- `t^j |G t| ≤ C t^n` with `n > j` gives `|G 0|/2 ≤ |C| t`, contradicting the choice of `t`
    have tj : 0 < t ^ j := pow_pos tpos j
    have split : t ^ n = t ^ j * t ^ (n - j) := by
      rw [← pow_add, Nat.add_sub_cancel' jn.le]
    have tle1 : t ^ (n - j) ≤ t := by
      have t1 : t ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
      calc t ^ (n - j) ≤ t ^ 1 := pow_le_pow_of_le_one tpos.le t1 (by omega)
        _ = t := pow_one t
    have step1 : |G t| ≤ C * t ^ (n - j) := by
      have h : t ^ j * |G t| ≤ t ^ j * (C * t ^ (n - j)) := by
        calc t ^ j * |G t| ≤ C * t ^ n := upper
          _ = t ^ j * (C * t ^ (n - j)) := by rw [split]; ring
      exact le_of_mul_le_mul_left h tj
    have step2 : C * t ^ (n - j) ≤ |C| * t := by
      have h1 : C * t ^ (n - j) ≤ |C| * t ^ (n - j) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg tpos.le _)
      have h2 : |C| * t ^ (n - j) ≤ |C| * t := mul_le_mul_of_nonneg_left tle1 (abs_nonneg C)
      linarith
    have step3 : |C| * t < |G 0| / 2 := by
      have h1 : |C| * t ≤ |C| * ((|G 0| / 2) / (|C| + 1)) :=
        mul_le_mul_of_nonneg_left tsmall (abs_nonneg C)
      have h2 : |C| * ((|G 0| / 2) / (|C| + 1)) < |G 0| / 2 := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg C]
      linarith
    exact absurd (lower.trans (step1.trans step2)) (not_le.mpr step3)
  have := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero analyticg).mp orderLe d hd
  rw [radialPartial_iterate_eq analytic d (0, Θ) mem₀] at this
  exact this

end TwoAxisHelicoid.TI

#print axioms TwoAxisHelicoid.TI.radialPartial_iterate_eq
#print axioms TwoAxisHelicoid.TI.radialPartial_iterate_angular
#print axioms TwoAxisHelicoid.TI.polar_uniform_taylor
#print axioms TwoAxisHelicoid.TI.polar_analytic_dichotomy
#print axioms TwoAxisHelicoid.TI.radial_jets_vanish_of_bound
