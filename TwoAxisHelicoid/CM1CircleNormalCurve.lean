import TwoAxisHelicoid.CM1GraphCurvature
import TwoAxisHelicoid.AlmostFlatSubsectorFermiChart
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# CM I Spacer-Route: Smooth Periodic Racetrack Curve & Circle Normal Curve on a Multigraph

Constructs a globally smooth (`ContMDiff ∞`), unit-speed `AlmostFlatNormalCurve` along any
horizontal circle `r = ρ_γ` of a horizontal `AlmostFlatMultigraph` inside a conformal/isometric
minimal surface `(M, g, Y)` (e.g. `barrierRegularLocus Q` with `barrierRegularMetric hQ`):

* `cm1_racetrack_in_rectangle`: given any open rectangle `(a₀, b₀) × (c₀, d₀) ⊂ ℂ` containing the
  vertical segment `{r₀} × [θ₀, θ₀ + T]`, constructs a smooth (`ContDiff ℝ ∞`), periodic
  unit-speed curve `c : ℝ → ℂ` staying strictly inside `(a₀, b₀) × (c₀, d₀)` for ALL `t : ℝ`,
  with `‖deriv c t‖ = 1` everywhere and `c t = (r₀ : ℂ) + (θ₀ + t : ℂ) * I` for all `t ∈ Icc 0 T`.
* `cm1_circle_arclength_normal_curve`: reparametrizes `Ψ ∘ c` by Riemannian arc length on `M`
  and equips it with its outward unit normal `ν : ℝ → TangentBundle 𝓘(ℝ, ℂ) M` forming an
  `AlmostFlatNormalCurve g ν` whose geodesic curvature along `[0, L]` (`L ≤ ρ_γ * T`) satisfies
  `1 / (2 * ρ_γ) ≤ almostFlatGeodesicCurvature Y ν s ≤ 2 / ρ_γ` whenever the multigraph slope
  satisfies `τ ≤ 1 / 10000` (discharging the curve hypotheses of
  `spacer_corII31_barrier_walls_from_corII123` / CM I Corollary II.1.23).
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter MeasureTheory Metric Topology Manifold Bundle intervalIntegral
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open scoped Topology ContDiff Manifold RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ## Part 1: Smooth symmetric step function & periodic racetrack in a rectangle -/

/-- Smooth symmetric transition function (`0` for `u ≤ 0`, `1` for `u ≥ 1`, `b(1 - u) = 1 - b(u)`). -/
def cm1SmoothStep (u : ℝ) : ℝ :=
  (Real.smoothTransition u + (1 - Real.smoothTransition (1 - u))) / 2

theorem cm1SmoothStep_contDiff : ContDiff ℝ ∞ cm1SmoothStep := by
  unfold cm1SmoothStep
  have h1 : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h2 : ContDiff ℝ ∞ (fun u : ℝ => Real.smoothTransition (1 - u)) :=
    h1.comp (contDiff_const.sub contDiff_id)
  exact (h1.add (contDiff_const.sub h2)).div_const 2

theorem cm1SmoothStep_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) : cm1SmoothStep u = 0 := by
  unfold cm1SmoothStep
  rw [Real.smoothTransition.zero_of_nonpos hu, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem cm1SmoothStep_one_of_one_le {u : ℝ} (hu : 1 ≤ u) : cm1SmoothStep u = 1 := by
  unfold cm1SmoothStep
  rw [Real.smoothTransition.one_of_one_le hu, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem cm1SmoothStep_mem_Icc (u : ℝ) : cm1SmoothStep u ∈ Icc (0 : ℝ) 1 := by
  unfold cm1SmoothStep
  have h10 := Real.smoothTransition.nonneg u
  have h11 := Real.smoothTransition.le_one u
  have h20 := Real.smoothTransition.nonneg (1 - u)
  have h21 := Real.smoothTransition.le_one (1 - u)
  exact ⟨by linarith, by linarith⟩

theorem cm1SmoothStep_symm (u : ℝ) : cm1SmoothStep (1 - u) = 1 - cm1SmoothStep u := by
  unfold cm1SmoothStep
  rw [sub_sub_cancel]
  ring

/-- Base tangent-angle profile on one period `P = 2 * (T + 2) + 2 * δ` (with flat seam zone
`[0, 1] ∪ [P - 1, P]` where velocity is identically `(0, 1)`). -/
def cm1RacetrackAngleBase (T δ τ : ℝ) : ℝ :=
  Real.pi / 2 - Real.pi * cm1SmoothStep ((τ - (T + 1)) / δ) -
    Real.pi * cm1SmoothStep ((τ - (2 * T + 3 + δ)) / δ)

/-- Period of the smooth racetrack curve. -/
def cm1RacetrackPeriod (T δ : ℝ) : ℝ := 2 * (T + 2) + 2 * δ

/-- Periodic unit-speed tangent velocity `v : ℝ → ℂ` of the racetrack curve. -/
def cm1RacetrackVel (T δ t : ℝ) : ℂ :=
  let P := cm1RacetrackPeriod T δ
  let τ := t - (Int.floor (t / P) : ℝ) * P
  let ψ := cm1RacetrackAngleBase T δ τ
  ⟨Real.cos ψ, Real.sin ψ⟩

private lemma cm1RacetrackPeriod_pos {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) :
    0 < cm1RacetrackPeriod T δ := by
  unfold cm1RacetrackPeriod; linarith

private lemma cm1RacetrackVel_periodic {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) (t : ℝ) :
    cm1RacetrackVel T δ (t + cm1RacetrackPeriod T δ) = cm1RacetrackVel T δ t := by
  have hP := cm1RacetrackPeriod_pos hT hδ
  unfold cm1RacetrackVel
  have hdiv : (t + cm1RacetrackPeriod T δ) / cm1RacetrackPeriod T δ =
      t / cm1RacetrackPeriod T δ + 1 := by
    rw [add_div, div_self hP.ne']
  have hfl : Int.floor ((t + cm1RacetrackPeriod T δ) / cm1RacetrackPeriod T δ) =
      Int.floor (t / cm1RacetrackPeriod T δ) + 1 := by
    rw [hdiv, Int.floor_add_one]
  have htau : t + cm1RacetrackPeriod T δ -
      ((Int.floor (t / cm1RacetrackPeriod T δ) + 1 : ℤ) : ℝ) * cm1RacetrackPeriod T δ =
      t - (Int.floor (t / cm1RacetrackPeriod T δ) : ℝ) * cm1RacetrackPeriod T δ := by
    push_cast; ring
  simp only [hfl, htau]

private lemma cm1RacetrackAngleBase_contDiff (T δ : ℝ) :
    ContDiff ℝ ∞ (cm1RacetrackAngleBase T δ) := by
  unfold cm1RacetrackAngleBase
  have h1 : ContDiff ℝ ∞ (fun τ : ℝ => (τ - (T + 1)) / δ) :=
    (contDiff_id.sub contDiff_const).div_const δ
  have h2 : ContDiff ℝ ∞ (fun τ : ℝ => (τ - (2 * T + 3 + δ)) / δ) :=
    (contDiff_id.sub contDiff_const).div_const δ
  exact (contDiff_const.sub (contDiff_const.mul (cm1SmoothStep_contDiff.comp h1))).sub
    (contDiff_const.mul (cm1SmoothStep_contDiff.comp h2))

private lemma cm1RacetrackAngleBase_eq_pi_div_two {T δ τ : ℝ} (hδ : 0 < δ) (hT : 0 < T)
    (hτ : τ ≤ T + 1) : cm1RacetrackAngleBase T δ τ = Real.pi / 2 := by
  unfold cm1RacetrackAngleBase
  have h1 : (τ - (T + 1)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  have h2 : (τ - (2 * T + 3 + δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [cm1SmoothStep_zero_of_nonpos h1, cm1SmoothStep_zero_of_nonpos h2]
  ring

private lemma cm1RacetrackAngleBase_eq_neg_three_pi_div_two {T δ τ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hτ : 2 * T + 3 + 2 * δ ≤ τ) : cm1RacetrackAngleBase T δ τ = -(3 * Real.pi / 2) := by
  unfold cm1RacetrackAngleBase
  have h1 : 1 ≤ (τ - (T + 1)) / δ := by
    rw [one_le_div hδ]; linarith
  have h2 : 1 ≤ (τ - (2 * T + 3 + δ)) / δ := by
    rw [one_le_div hδ]; linarith
  rw [cm1SmoothStep_one_of_one_le h1, cm1SmoothStep_one_of_one_le h2]
  ring

private lemma cm1RacetrackVel_norm (T δ t : ℝ) : ‖cm1RacetrackVel T δ t‖ = 1 := by
  set ψ := cm1RacetrackAngleBase T δ
    (t - (Int.floor (t / cm1RacetrackPeriod T δ) : ℝ) * cm1RacetrackPeriod T δ)
  change ‖(⟨Real.cos ψ, Real.sin ψ⟩ : ℂ)‖ = 1
  have hsq : ‖(⟨Real.cos ψ, Real.sin ψ⟩ : ℂ)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp only
    simpa [sq] using Real.cos_sq_add_sin_sq ψ
  nlinarith [hsq, norm_nonneg (⟨Real.cos ψ, Real.sin ψ⟩ : ℂ)]

private lemma cm1RacetrackVel_eq_I_of_flat {T δ τ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (h0 : 0 ≤ τ) (h1 : τ ≤ T + 1) :
    cm1RacetrackVel T δ τ = I := by
  have hP := cm1RacetrackPeriod_pos hT hδ
  have hltP : τ < cm1RacetrackPeriod T δ := by unfold cm1RacetrackPeriod; linarith
  have hfl : Int.floor (τ / cm1RacetrackPeriod T δ) = 0 := by
    rw [Int.floor_eq_iff, Int.cast_zero, zero_add, le_div_iff₀ hP, div_lt_iff₀ hP, zero_mul, one_mul]
    exact ⟨h0, hltP⟩
  dsimp only [cm1RacetrackVel]
  rw [hfl]
  simp only [Int.cast_zero, zero_mul, sub_zero, cm1RacetrackAngleBase_eq_pi_div_two hδ hT h1,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  apply Complex.ext <;> simp

private lemma cm1RacetrackVel_eq_I_of_tail {T δ τ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (h0 : cm1RacetrackPeriod T δ - 1 ≤ τ) (h1 : τ < cm1RacetrackPeriod T δ) :
    cm1RacetrackVel T δ τ = I := by
  have hP := cm1RacetrackPeriod_pos hT hδ
  have h0' : 0 ≤ τ := by unfold cm1RacetrackPeriod at h0; linarith
  have hfl : Int.floor (τ / cm1RacetrackPeriod T δ) = 0 := by
    rw [Int.floor_eq_iff, Int.cast_zero, zero_add, le_div_iff₀ hP, div_lt_iff₀ hP, zero_mul, one_mul]
    exact ⟨h0', h1⟩
  have hge : 2 * T + 3 + 2 * δ ≤ τ := by unfold cm1RacetrackPeriod at h0; linarith
  dsimp only [cm1RacetrackVel]
  rw [hfl]
  simp only [Int.cast_zero, zero_mul, sub_zero,
    cm1RacetrackAngleBase_eq_neg_three_pi_div_two hT hδ hge]
  have hcos : Real.cos (-(3 * Real.pi / 2)) = 0 := by
    rw [Real.cos_neg, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hsin : Real.sin (-(3 * Real.pi / 2)) = 1 := by
    rw [Real.sin_neg, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two, neg_neg]
  rw [hcos, hsin]
  apply Complex.ext <;> simp

private lemma cm1RacetrackVel_contDiff {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) :
    ContDiff ℝ ∞ (cm1RacetrackVel T δ) := by
  set P := cm1RacetrackPeriod T δ with hP_def
  have hP : 0 < P := cm1RacetrackPeriod_pos hT hδ
  rw [contDiff_iff_contDiffAt]
  intro t
  set m : ℤ := Int.floor (t / P) with hm_def
  set τ : ℝ := t - (m : ℝ) * P with hτ_def
  have hτ_ge : 0 ≤ τ := by
    have h1 : (m : ℝ) ≤ t / P := Int.floor_le (t / P)
    have h2 := (le_div_iff₀ hP).mp h1
    linarith only [h2]
  have hτ_lt : τ < P := by
    have h1 : t / P < (m : ℝ) + 1 := Int.lt_floor_add_one (t / P)
    have h2 := (div_lt_iff₀ hP).mp h1
    linarith only [h2]
  by_cases hτ0 : τ = 0
  · -- At seam `t = m * P`, `cm1RacetrackVel` is identically `I` on `Ioo (t - 1/2) (t + 1/2)`.
    have ht_eq : t = (m : ℝ) * P := by linarith only [hτ0, hτ_def]
    have hev : cm1RacetrackVel T δ =ᶠ[𝓝 t] fun _ => I := by
      filter_upwards [Ioo_mem_nhds (by linarith : t - 1 / 2 < t) (by linarith : t < t + 1 / 2)] with x hx
      rcases le_or_gt ((m : ℝ) * P) x with hge | hlt
      · have hx_fl : Int.floor (x / P) = m := by
          rw [Int.floor_eq_iff, le_div_iff₀ hP, div_lt_iff₀ hP]
          have hP1 : 1 < P := by unfold cm1RacetrackPeriod at hP_def; linarith
          exact ⟨hge, by linarith only [hx.2, ht_eq, hP1]⟩
        have hsub : x - (m : ℝ) * P ∈ Icc (0 : ℝ) (T + 1) :=
          ⟨by linarith, by linarith only [hx.2, ht_eq, hT]⟩
        have hper : cm1RacetrackVel T δ x = cm1RacetrackVel T δ (x - (m : ℝ) * P) := by
          unfold cm1RacetrackVel
          have hfl0 : Int.floor ((x - (m : ℝ) * P) / P) = 0 := by
            rw [Int.floor_eq_iff, Int.cast_zero, zero_add, le_div_iff₀ hP, div_lt_iff₀ hP,
              zero_mul, one_mul]
            have hP1 : 1 < P := by unfold cm1RacetrackPeriod at hP_def; linarith
            exact ⟨by linarith, by linarith only [hx.2, ht_eq, hP1]⟩
          simp only [← hP_def, hx_fl, hfl0, Int.cast_zero, zero_mul, sub_zero]
        rw [hper]
        exact cm1RacetrackVel_eq_I_of_flat hT hδ hsub.1 hsub.2
      · have hx_fl : Int.floor (x / P) = m - 1 := by
          rw [Int.floor_eq_iff, le_div_iff₀ hP, div_lt_iff₀ hP]
          have hP1 : 1 < P := by unfold cm1RacetrackPeriod at hP_def; linarith
          push_cast
          exact ⟨by linarith only [hx.1, ht_eq, hP1], by linarith only [hlt]⟩
        have hshift : x - ((m - 1 : ℤ) : ℝ) * P ∈ Ico (P - 1) P := by
          push_cast; exact ⟨by linarith only [hx.1, ht_eq], by linarith only [hlt]⟩
        have hper : cm1RacetrackVel T δ x = cm1RacetrackVel T δ (x - ((m - 1 : ℤ) : ℝ) * P) := by
          unfold cm1RacetrackVel
          have hfl0 : Int.floor ((x - ((m - 1 : ℤ) : ℝ) * P) / P) = 0 := by
            rw [Int.floor_eq_iff, Int.cast_zero, zero_add, le_div_iff₀ hP, div_lt_iff₀ hP,
              zero_mul, one_mul]
            have hP1 : 1 < P := by unfold cm1RacetrackPeriod at hP_def; linarith
            exact ⟨by linarith only [hshift.1, hP1], by linarith only [hshift.2]⟩
          simp only [← hP_def, hx_fl, hfl0, Int.cast_zero, zero_mul, sub_zero]
        rw [hper]
        exact cm1RacetrackVel_eq_I_of_tail hT hδ hshift.1 hshift.2
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · -- Strictly inside `(m * P, (m + 1) * P)`, `floor(x / P)` is locally constant `= m`.
    have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_ge (Ne.symm hτ0)
    have hsm : ContDiffAt ℝ ∞
        (fun x : ℝ => (⟨Real.cos (cm1RacetrackAngleBase T δ (x - (m : ℝ) * P)),
          Real.sin (cm1RacetrackAngleBase T δ (x - (m : ℝ) * P))⟩ : ℂ)) t := by
      have hψ : ContDiff ℝ ∞ (fun x : ℝ => cm1RacetrackAngleBase T δ (x - (m : ℝ) * P)) :=
        (cm1RacetrackAngleBase_contDiff T δ).comp (contDiff_id.sub contDiff_const)
      have hc : ContDiff ℝ ∞ (fun x : ℝ => Real.cos (cm1RacetrackAngleBase T δ (x - (m : ℝ) * P))) :=
        Real.contDiff_cos.comp hψ
      have hs : ContDiff ℝ ∞ (fun x : ℝ => Real.sin (cm1RacetrackAngleBase T δ (x - (m : ℝ) * P))) :=
        Real.contDiff_sin.comp hψ
      have hsum : ContDiff ℝ ∞ (fun x : ℝ =>
          ((Real.cos (cm1RacetrackAngleBase T δ (x - (m : ℝ) * P)) : ℝ) : ℂ) +
          ((Real.sin (cm1RacetrackAngleBase T δ (x - (m : ℝ) * P)) : ℝ) : ℂ) * I) :=
        (Complex.ofRealCLM.contDiff.comp hc).add
          ((Complex.ofRealCLM.contDiff.comp hs).mul contDiff_const)
      refine hsum.contDiffAt.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      apply Complex.ext
      · simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
      · simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
    refine hsm.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by linarith : (m : ℝ) * P < t)
      (by linarith : t < ((m : ℝ) + 1) * P)] with x hx
    have hx_fl : Int.floor (x / P) = m := by
      rw [Int.floor_eq_iff, le_div_iff₀ hP, div_lt_iff₀ hP]
      exact ⟨hx.1.le, hx.2⟩
    unfold cm1RacetrackVel
    simp only [← hP_def, hx_fl]

/-- Helper: zero net displacement over one period (`∫_0^P cm1RacetrackVel = 0`). -/
private lemma cm1RacetrackVel_integral_period {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) :
    (∫ t in (0 : ℝ)..(cm1RacetrackPeriod T δ), (cm1RacetrackVel T δ t).re) = 0 ∧
    (∫ t in (0 : ℝ)..(cm1RacetrackPeriod T δ), (cm1RacetrackVel T δ t).im) = 0 := by
  set P := cm1RacetrackPeriod T δ with hP_def
  have hP := cm1RacetrackPeriod_pos hT hδ
  have hcont := (cm1RacetrackVel_contDiff hT hδ).continuous
  have hre_cont : Continuous (fun t => (cm1RacetrackVel T δ t).re) := Complex.continuous_re.comp hcont
  have him_cont : Continuous (fun t => (cm1RacetrackVel T δ t).im) := Complex.continuous_im.comp hcont
  -- On `[0, P)`, `cm1RacetrackVel T δ t = ⟨cos (ψ₀ t), sin (ψ₀ t)⟩`.
  have hbase_eq : ∀ t ∈ Ico (0 : ℝ) P,
      (cm1RacetrackVel T δ t).re = Real.cos (cm1RacetrackAngleBase T δ t) ∧
      (cm1RacetrackVel T δ t).im = Real.sin (cm1RacetrackAngleBase T δ t) := by
    intro t ht
    have hfl : Int.floor (t / P) = 0 := by
      rw [Int.floor_eq_iff, Int.cast_zero, zero_add, le_div_iff₀ hP, div_lt_iff₀ hP, zero_mul, one_mul]
      exact ⟨ht.1, ht.2⟩
    dsimp only [cm1RacetrackVel]
    simp only [← hP_def, hfl, Int.cast_zero, zero_mul, sub_zero, and_self]
  have hψ_cont := (cm1RacetrackAngleBase_contDiff T δ).continuous
  have hneP : ∀ᵐ t ∂volume, t ≠ P := by rw [ae_iff]; simp
  have hre_int_eq : (∫ t in (0 : ℝ)..P, (cm1RacetrackVel T δ t).re) =
      ∫ t in (0 : ℝ)..P, Real.cos (cm1RacetrackAngleBase T δ t) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hneP] with t ht hmem
    have hlt : t < P := by
      rw [uIoc_of_le hP.le] at hmem
      exact lt_of_le_of_ne hmem.2 ht
    have hge : 0 ≤ t := by
      rw [uIoc_of_le hP.le] at hmem; exact hmem.1.le
    exact (hbase_eq t ⟨hge, hlt⟩).1
  have him_int_eq : (∫ t in (0 : ℝ)..P, (cm1RacetrackVel T δ t).im) =
      ∫ t in (0 : ℝ)..P, Real.sin (cm1RacetrackAngleBase T δ t) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hneP] with t ht hmem
    have hlt : t < P := by
      rw [uIoc_of_le hP.le] at hmem
      exact lt_of_le_of_ne hmem.2 ht
    have hge : 0 ≤ t := by
      rw [uIoc_of_le hP.le] at hmem; exact hmem.1.le
    exact (hbase_eq t ⟨hge, hlt⟩).2
  -- Key half-period anti-symmetry: `ψ₀(t + (T + 2 + δ)) = ψ₀(t) - π` on `[0, T + 2 + δ]`!
  set H : ℝ := T + 2 + δ with hH_def
  have hP2H : P = 2 * H := by rw [hP_def, hH_def]; unfold cm1RacetrackPeriod; ring
  have hhalf_shift : ∀ t ∈ Icc (0 : ℝ) H,
      cm1RacetrackAngleBase T δ (t + H) = cm1RacetrackAngleBase T δ t - Real.pi := by
    intro t ht
    unfold cm1RacetrackAngleBase
    have h1_t : (t - (2 * T + 3 + δ)) / δ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2, hT, hδ]) hδ.le
    have h1_tH : 1 ≤ ((t + H) - (T + 1)) / δ := by
      rw [one_le_div hδ]; rw [hH_def]; linarith [ht.1]
    have h2_eq : ((t + H) - (2 * T + 3 + δ)) / δ = (t - (T + 1)) / δ := by
      rw [hH_def]; ring
    rw [cm1SmoothStep_zero_of_nonpos h1_t, cm1SmoothStep_one_of_one_le h1_tH, h2_eq]
    ring
  have hcos_int : ∀ a b : ℝ, IntervalIntegrable (fun t => Real.cos (cm1RacetrackAngleBase T δ t)) volume a b :=
    fun a b => (Real.continuous_cos.comp hψ_cont).intervalIntegrable a b
  have hsin_int : ∀ a b : ℝ, IntervalIntegrable (fun t => Real.sin (cm1RacetrackAngleBase T δ t)) volume a b :=
    fun a b => (Real.continuous_sin.comp hψ_cont).intervalIntegrable a b
  constructor
  · rw [hre_int_eq, hP2H, show (2 * H : ℝ) = H + H by ring,
      ← intervalIntegral.integral_add_adjacent_intervals (hcos_int 0 H) (hcos_int H (H + H))]
    have hshift : (∫ t in H..(H + H), Real.cos (cm1RacetrackAngleBase T δ t)) =
        ∫ t in (0 : ℝ)..H, Real.cos (cm1RacetrackAngleBase T δ (t + H)) := by
      simpa [zero_add] using
        (intervalIntegral.integral_comp_add_right (fun t => Real.cos (cm1RacetrackAngleBase T δ t)) H (a := 0) (b := H)).symm
    rw [hshift]
    have hneg : (∫ t in (0 : ℝ)..H, Real.cos (cm1RacetrackAngleBase T δ (t + H))) =
        -(∫ t in (0 : ℝ)..H, Real.cos (cm1RacetrackAngleBase T δ t)) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by rw [hH_def]; linarith)] at ht
      dsimp only
      rw [hhalf_shift t ht, Real.cos_sub_pi]
    rw [hneg, add_neg_cancel]
  · rw [him_int_eq, hP2H, show (2 * H : ℝ) = H + H by ring,
      ← intervalIntegral.integral_add_adjacent_intervals (hsin_int 0 H) (hsin_int H (H + H))]
    have hshift : (∫ t in H..(H + H), Real.sin (cm1RacetrackAngleBase T δ t)) =
        ∫ t in (0 : ℝ)..H, Real.sin (cm1RacetrackAngleBase T δ (t + H)) := by
      simpa [zero_add] using
        (intervalIntegral.integral_comp_add_right (fun t => Real.sin (cm1RacetrackAngleBase T δ t)) H (a := 0) (b := H)).symm
    rw [hshift]
    have hneg : (∫ t in (0 : ℝ)..H, Real.sin (cm1RacetrackAngleBase T δ (t + H))) =
        -(∫ t in (0 : ℝ)..H, Real.sin (cm1RacetrackAngleBase T δ t)) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by rw [hH_def]; linarith)] at ht
      dsimp only
      rw [hhalf_shift t ht, Real.sin_sub_pi]
    rw [hneg, add_neg_cancel]

/-- **Smooth periodic unit-speed racetrack inside an open rectangle `(a₀, b₀) × (c₀, d₀) ⊂ ℂ`**:
agrees identically with `(r₀ : ℂ) + (θ₀ + t : ℂ) * I` on `t ∈ Icc 0 T`, has `‖deriv c t‖ = 1`
everywhere on `ℝ`, is `ContDiff ℝ ∞`, is periodic, and stays strictly inside the rectangle for
ALL `t : ℝ`. -/
theorem cm1_racetrack_in_rectangle {a₀ b₀ c₀ d₀ r₀ θ₀ T : ℝ}
    (hT : 0 < T) (hr_lo : a₀ < r₀) (hr_hi : r₀ < b₀)
    (hθ_lo : c₀ < θ₀) (hθ_hi : θ₀ + T < d₀) :
    ∃ (c : ℝ → ℂ) (P : ℝ), 0 < P ∧
      ContDiff ℝ ∞ c ∧
      (∀ t, c (t + P) = c t) ∧
      (∀ t, ‖deriv c t‖ = 1) ∧
      (∀ t ∈ Icc (0 : ℝ) T, c t = (r₀ : ℂ) + ((θ₀ + t : ℝ) : ℂ) * I) ∧
      (∀ t, a₀ < (c t).re ∧ (c t).re < b₀ ∧ c₀ < (c t).im ∧ (c t).im < d₀) := by
  -- Choose `δ > 0` small enough so the racetrack stays strictly inside `(a₀, b₀) × (c₀, d₀)`.
  -- We scale the flat overshoot from `1` to `s` by scaling the parameter: use `δ = min ... / 4`,
  -- and rescale `(T, δ)` by `λ = min 1 (min (θ₀ - c₀) (d₀ - (θ₀ + T)) / 4)` so the flat buffer
  -- length `1` becomes `λ`!
  set m_θ : ℝ := min (θ₀ - c₀) (d₀ - (θ₀ + T)) with hmθ_def
  have hmθ_pos : 0 < m_θ := lt_min (by linarith) (by linarith)
  set m_r : ℝ := b₀ - r₀ with hmr_def
  have hmr_pos : 0 < m_r := by linarith
  set lam : ℝ := min 1 (min (m_θ / 4) (m_r / 4)) with hlam_def
  have hlam_pos : 0 < lam := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hlam_le_θ : lam ≤ m_θ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hlam_le_r : lam ≤ m_r / 4 := (min_le_right _ _).trans (min_le_right _ _)
  set T' : ℝ := T / lam with hT'_def
  have hT'_pos : 0 < T' := div_pos hT hlam_pos
  -- With `δ' = 1`, the unscaled curve has `x ∈ [0, 1]` and `y ∈ [-1, T' + 2]`.
  -- Multiplying the curve by `lam` and evaluating at `t / lam` preserves unit speed (`‖c'‖ = 1`),
  -- gives `c(t) = r₀ + (θ₀ + t) I` on `[0, T]`, and keeps `x ∈ [r₀, r₀ + lam]`, `y ∈ [θ₀ - lam, θ₀ + T + 2 lam]`!
  set P' : ℝ := cm1RacetrackPeriod T' 1 with hP'_def
  have hP'_pos : 0 < P' := cm1RacetrackPeriod_pos hT'_pos one_pos
  set v : ℝ → ℂ := cm1RacetrackVel T' 1 with hv_def
  have hv_sm : ContDiff ℝ ∞ v := cm1RacetrackVel_contDiff hT'_pos one_pos
  have hv_per : ∀ u, v (u + P') = v u := cm1RacetrackVel_periodic hT'_pos one_pos
  have hv_int := cm1RacetrackVel_integral_period hT'_pos one_pos
  let x₀ : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, (v s).re
  let y₀ : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, (v s).im
  have hx₀_deriv : ∀ u, HasDerivAt x₀ (v u).re u := fun u =>
    intervalIntegral.integral_hasDerivAt_right
      ((Complex.continuous_re.comp hv_sm.continuous).intervalIntegrable 0 u)
      ((Complex.continuous_re.comp hv_sm.continuous).stronglyMeasurableAtFilter volume (𝓝 u))
      (Complex.continuous_re.comp hv_sm.continuous).continuousAt
  have hy₀_deriv : ∀ u, HasDerivAt y₀ (v u).im u := fun u =>
    intervalIntegral.integral_hasDerivAt_right
      ((Complex.continuous_im.comp hv_sm.continuous).intervalIntegrable 0 u)
      ((Complex.continuous_im.comp hv_sm.continuous).stronglyMeasurableAtFilter volume (𝓝 u))
      (Complex.continuous_im.comp hv_sm.continuous).continuousAt
  have hx₀_sm : ContDiff ℝ ∞ x₀ := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun u => (hx₀_deriv u).differentiableAt, ?_⟩
    have hdeq : deriv x₀ = fun u => (v u).re := funext fun u => (hx₀_deriv u).deriv
    rw [hdeq]
    exact Complex.reCLM.contDiff.comp hv_sm
  have hy₀_sm : ContDiff ℝ ∞ y₀ := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun u => (hy₀_deriv u).differentiableAt, ?_⟩
    have hdeq : deriv y₀ = fun u => (v u).im := funext fun u => (hy₀_deriv u).deriv
    rw [hdeq]
    exact Complex.imCLM.contDiff.comp hv_sm
  have hv_re_cont : Continuous fun s => (v s).re := Complex.continuous_re.comp hv_sm.continuous
  have hv_im_cont : Continuous fun s => (v s).im := Complex.continuous_im.comp hv_sm.continuous
  have hx₀_per : ∀ u, x₀ (u + P') = x₀ u := by
    intro u
    dsimp only [x₀]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hv_re_cont.intervalIntegrable 0 P') (hv_re_cont.intervalIntegrable P' (u + P')),
      hv_int.1, zero_add]
    have h1 := intervalIntegral.integral_comp_add_right (fun s => (v s).re) P' (a := 0) (b := u)
    simp only [zero_add] at h1
    rw [← h1]
    exact intervalIntegral.integral_congr fun s _ => by rw [hv_per s]
  have hy₀_per : ∀ u, y₀ (u + P') = y₀ u := by
    intro u
    dsimp only [y₀]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hv_im_cont.intervalIntegrable 0 P') (hv_im_cont.intervalIntegrable P' (u + P')),
      hv_int.2, zero_add]
    have h1 := intervalIntegral.integral_comp_add_right (fun s => (v s).im) P' (a := 0) (b := u)
    simp only [zero_add] at h1
    rw [← h1]
    exact intervalIntegral.integral_congr fun s _ => by rw [hv_per s]
  -- Bounds on `x₀(u)` and `y₀(u)` for `u ∈ [0, P']`, hence for all `u : ℝ` by periodicity!
  have hxy_period_bounds : ∀ u ∈ Icc (0 : ℝ) P',
      0 ≤ x₀ u ∧ x₀ u ≤ 1 ∧ -2 ≤ y₀ u ∧ y₀ u ≤ T' + 2 := by
    intro u hu
    have hre_cont : Continuous fun s => (v s).re := hv_re_cont
    have him_cont : Continuous fun s => (v s).im := hv_im_cont
    have hbase : ∀ s ∈ Ico (0 : ℝ) P',
        (v s).re = Real.cos (cm1RacetrackAngleBase T' 1 s) ∧
        (v s).im = Real.sin (cm1RacetrackAngleBase T' 1 s) := by
      intro s hs
      have hfl : Int.floor (s / P') = 0 := by
        rw [Int.floor_eq_iff, Int.cast_zero, zero_add, le_div_iff₀ hP'_pos, div_lt_iff₀ hP'_pos,
          zero_mul, one_mul]
        exact ⟨hs.1, hs.2⟩
      dsimp only [v, cm1RacetrackVel]
      simp only [← hP'_def, hfl, Int.cast_zero, zero_mul, sub_zero, and_self]
    have hneP' : ∀ᵐ s ∂volume, s ≠ P' := by rw [ae_iff]; simp
    have hre_eq (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ P') :
        (∫ s in a..b, (v s).re) = ∫ s in a..b, Real.cos (cm1RacetrackAngleBase T' 1 s) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hneP'] with s hs hmem
      rw [uIoc_of_le hab] at hmem
      exact (hbase s ⟨by linarith [ha, hmem.1], lt_of_le_of_ne (hmem.2.trans hb) hs⟩).1
    have him_eq (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ P') :
        (∫ s in a..b, (v s).im) = ∫ s in a..b, Real.sin (cm1RacetrackAngleBase T' 1 s) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hneP'] with s hs hmem
      rw [uIoc_of_le hab] at hmem
      exact (hbase s ⟨by linarith [ha, hmem.1], lt_of_le_of_ne (hmem.2.trans hb) hs⟩).2
    have hψ_cont := (cm1RacetrackAngleBase_contDiff T' 1).continuous
    have hc_int : ∀ a b : ℝ, IntervalIntegrable (fun s => Real.cos (cm1RacetrackAngleBase T' 1 s)) volume a b :=
      fun a b => (Real.continuous_cos.comp hψ_cont).intervalIntegrable a b
    have hs_int : ∀ a b : ℝ, IntervalIntegrable (fun s => Real.sin (cm1RacetrackAngleBase T' 1 s)) volume a b :=
      fun a b => (Real.continuous_sin.comp hψ_cont).intervalIntegrable a b
    have hP'_eq : P' = 2 * T' + 6 := by rw [hP'_def]; unfold cm1RacetrackPeriod; ring
    -- First prove `x₀(u) ∈ [0, 1]`.
    have hcos_nonneg_first : ∀ s ∈ Icc (0 : ℝ) (2 * T' + 4),
        0 ≤ Real.cos (cm1RacetrackAngleBase T' 1 s) := by
      intro s hs
      have h2 : (s - (2 * T' + 3 + 1)) / 1 ≤ 0 := by linarith [hs.2]
      have hψ_eq : cm1RacetrackAngleBase T' 1 s =
          Real.pi / 2 - Real.pi * cm1SmoothStep ((s - (T' + 1)) / 1) := by
        unfold cm1RacetrackAngleBase; rw [cm1SmoothStep_zero_of_nonpos h2]; ring
      rw [hψ_eq]
      have hstep := cm1SmoothStep_mem_Icc ((s - (T' + 1)) / 1)
      exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [hstep.2, Real.pi_pos], by nlinarith [hstep.1, Real.pi_pos]⟩
    have hcos_nonpos_second : ∀ s ∈ Icc (2 * T' + 4) P',
        Real.cos (cm1RacetrackAngleBase T' 1 s) ≤ 0 := by
      intro s hs
      have h1 : 1 ≤ (s - (T' + 1)) / 1 := by linarith [hs.1, hT'_pos]
      have hψ_eq : cm1RacetrackAngleBase T' 1 s =
          -(Real.pi / 2) - Real.pi * cm1SmoothStep ((s - (2 * T' + 3 + 1)) / 1) := by
        unfold cm1RacetrackAngleBase; rw [cm1SmoothStep_one_of_one_le h1]; ring
      rw [hψ_eq]
      have hstep := cm1SmoothStep_mem_Icc ((s - (2 * T' + 3 + 1)) / 1)
      have heq : -(Real.pi / 2) - Real.pi * cm1SmoothStep ((s - (2 * T' + 3 + 1)) / 1) =
          (Real.pi / 2 - Real.pi * cm1SmoothStep ((s - (2 * T' + 3 + 1)) / 1)) - Real.pi := by ring
      rw [heq, Real.cos_sub_pi]
      have hpos : 0 ≤ Real.cos (Real.pi / 2 - Real.pi * cm1SmoothStep ((s - (2 * T' + 3 + 1)) / 1)) :=
        Real.cos_nonneg_of_mem_Icc
          ⟨by nlinarith [hstep.2, Real.pi_pos], by nlinarith [hstep.1, Real.pi_pos]⟩
      linarith
    have hcos_zero_flat1 : ∀ s ∈ Icc (0 : ℝ) (T' + 1), Real.cos (cm1RacetrackAngleBase T' 1 s) = 0 := by
      intro s hs
      rw [cm1RacetrackAngleBase_eq_pi_div_two one_pos hT'_pos hs.2, Real.cos_pi_div_two]
    have hcos_zero_flat2 : ∀ s ∈ Icc (T' + 2) (2 * T' + 4), Real.cos (cm1RacetrackAngleBase T' 1 s) = 0 := by
      intro s hs
      have h1 : 1 ≤ (s - (T' + 1)) / 1 := by linarith [hs.1]
      have h2 : (s - (2 * T' + 3 + 1)) / 1 ≤ 0 := by linarith [hs.2]
      unfold cm1RacetrackAngleBase
      rw [cm1SmoothStep_one_of_one_le h1, cm1SmoothStep_zero_of_nonpos h2]
      have : Real.pi / 2 - Real.pi * 1 - Real.pi * 0 = -(Real.pi / 2) := by ring
      rw [this, Real.cos_neg, Real.cos_pi_div_two]
    have hx_le_one_at_mid : x₀ (2 * T' + 4) ≤ 1 := by
      dsimp only [x₀]
      rw [hre_eq 0 (2 * T' + 4) le_rfl (by linarith) (by rw [hP'_eq]; linarith)]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc_int 0 (T' + 1)) (hc_int (T' + 1) (2 * T' + 4)),
        ← intervalIntegral.integral_add_adjacent_intervals (hc_int (T' + 1) (T' + 2)) (hc_int (T' + 2) (2 * T' + 4))]
      have h0a : (∫ s in (0 : ℝ)..(T' + 1), Real.cos (cm1RacetrackAngleBase T' 1 s)) = 0 := by
        calc (∫ s in (0 : ℝ)..(T' + 1), Real.cos (cm1RacetrackAngleBase T' 1 s))
            = ∫ _ in (0 : ℝ)..(T' + 1), (0 : ℝ) :=
              intervalIntegral.integral_congr fun s hs => by
                rw [uIcc_of_le (by linarith)] at hs; exact hcos_zero_flat1 s hs
          _ = 0 := intervalIntegral.integral_zero
      have h0b : (∫ s in (T' + 2)..(2 * T' + 4), Real.cos (cm1RacetrackAngleBase T' 1 s)) = 0 := by
        calc (∫ s in (T' + 2)..(2 * T' + 4), Real.cos (cm1RacetrackAngleBase T' 1 s))
            = ∫ _ in (T' + 2)..(2 * T' + 4), (0 : ℝ) :=
              intervalIntegral.integral_congr fun s hs => by
                rw [uIcc_of_le (by linarith)] at hs; exact hcos_zero_flat2 s hs
          _ = 0 := intervalIntegral.integral_zero
      rw [h0a, h0b, zero_add, add_zero]
      calc (∫ s in (T' + 1)..(T' + 2), Real.cos (cm1RacetrackAngleBase T' 1 s))
          ≤ ∫ _ in (T' + 1)..(T' + 2), (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith) (hc_int _ _) intervalIntegrable_const
              (fun s _ => Real.cos_le_one _)
        _ = 1 := by rw [intervalIntegral.integral_const]; norm_num
    have hx_bounds : 0 ≤ x₀ u ∧ x₀ u ≤ 1 := by
      rcases le_or_gt u (2 * T' + 4) with hle | hgt
      · constructor
        · dsimp only [x₀]
          rw [hre_eq 0 u le_rfl hu.1 (by rw [hP'_eq]; linarith)]
          exact intervalIntegral.integral_nonneg hu.1 fun s hs =>
            hcos_nonneg_first s ⟨hs.1, hs.2.trans hle⟩
        · have hsub : 0 ≤ x₀ (2 * T' + 4) - x₀ u := by
            dsimp only [x₀]
            rw [← intervalIntegral.integral_add_adjacent_intervals
              (hre_cont.intervalIntegrable 0 u) (hre_cont.intervalIntegrable u (2 * T' + 4)),
              add_sub_cancel_left, hre_eq u (2 * T' + 4) hu.1 hle (by rw [hP'_eq]; linarith)]
            exact intervalIntegral.integral_nonneg hle fun s hs =>
              hcos_nonneg_first s ⟨hu.1.trans hs.1, hs.2⟩
          linarith only [hsub, hx_le_one_at_mid]
      · constructor
        · have hsub : x₀ P' - x₀ u ≤ 0 := by
            dsimp only [x₀]
            rw [← intervalIntegral.integral_add_adjacent_intervals
              (hre_cont.intervalIntegrable 0 u) (hre_cont.intervalIntegrable u P'),
              add_sub_cancel_left, hre_eq u P' hu.1 hu.2 le_rfl]
            calc (∫ s in u..P', Real.cos (cm1RacetrackAngleBase T' 1 s))
                ≤ ∫ _ in u..P', (0 : ℝ) :=
                  intervalIntegral.integral_mono_on hu.2 (hc_int u P') intervalIntegrable_const
                    fun s hs => hcos_nonpos_second s ⟨hgt.le.trans hs.1, hs.2⟩
              _ = 0 := intervalIntegral.integral_zero
          have hxP : x₀ P' = 0 := hv_int.1
          linarith only [hsub, hxP]
        · have hsub : x₀ u - x₀ (2 * T' + 4) ≤ 0 := by
            dsimp only [x₀]
            rw [← intervalIntegral.integral_add_adjacent_intervals
              (hre_cont.intervalIntegrable 0 (2 * T' + 4)) (hre_cont.intervalIntegrable (2 * T' + 4) u),
              add_sub_cancel_left, hre_eq (2 * T' + 4) u (by linarith) hgt.le hu.2]
            calc (∫ s in (2 * T' + 4)..u, Real.cos (cm1RacetrackAngleBase T' 1 s))
                ≤ ∫ _ in (2 * T' + 4)..u, (0 : ℝ) :=
                  intervalIntegral.integral_mono_on hgt.le (hc_int (2 * T' + 4) u)
                    intervalIntegrable_const
                    fun s hs => hcos_nonpos_second s ⟨hs.1, hs.2.trans hu.2⟩
              _ = 0 := intervalIntegral.integral_zero
          linarith only [hsub, hx_le_one_at_mid]
    have hy_turn1 : (∫ s in (T' + 1)..(T' + 2), Real.sin (cm1RacetrackAngleBase T' 1 s)) = 0 := by
      have h1 : ∀ s ∈ Icc (T' + 1) (T' + 2),
          Real.sin (cm1RacetrackAngleBase T' 1 s) =
            Real.cos (Real.pi * cm1SmoothStep (s - (T' + 1))) := by
        intro s hs
        unfold cm1RacetrackAngleBase
        have h2 : (s - (2 * T' + 3 + 1)) / 1 ≤ 0 := by linarith [hs.2, hT'_pos]
        rw [cm1SmoothStep_zero_of_nonpos h2, div_one]
        have heq : Real.pi / 2 - Real.pi * cm1SmoothStep (s - (T' + 1)) - Real.pi * 0 =
            Real.pi / 2 - Real.pi * cm1SmoothStep (s - (T' + 1)) := by ring
        rw [heq, Real.sin_pi_div_two_sub]
      have heq_int : (∫ s in (T' + 1)..(T' + 2), Real.sin (cm1RacetrackAngleBase T' 1 s)) =
          ∫ u in (0 : ℝ)..1, Real.cos (Real.pi * cm1SmoothStep u) := by
        have hsub := intervalIntegral.integral_comp_add_right
          (fun s => Real.cos (Real.pi * cm1SmoothStep (s - (T' + 1)))) (T' + 1) (a := 0) (b := 1)
        simp only [zero_add, add_sub_cancel_right] at hsub
        rw [show (1 + (T' + 1) : ℝ) = T' + 2 by ring] at hsub
        rw [hsub]
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le (by linarith)] at hs
        exact h1 s hs
      rw [heq_int]
      have hflip := intervalIntegral.integral_comp_sub_left
        (fun u => Real.cos (Real.pi * cm1SmoothStep u)) (1 : ℝ) (a := 0) (b := 1)
      simp only [sub_zero, sub_self] at hflip
      have hneg : (∫ u in (0 : ℝ)..1, Real.cos (Real.pi * cm1SmoothStep (1 - u))) =
          -(∫ u in (0 : ℝ)..1, Real.cos (Real.pi * cm1SmoothStep u)) := by
        rw [← intervalIntegral.integral_neg]
        apply intervalIntegral.integral_congr
        intro u _
        dsimp only
        rw [cm1SmoothStep_symm, mul_sub, mul_one, Real.cos_pi_sub]
      linarith only [hflip, hneg]
    have hy_at_T1 : y₀ (T' + 1) = T' + 1 := by
      dsimp only [y₀]
      rw [him_eq 0 (T' + 1) le_rfl (by linarith) (by rw [hP'_eq]; linarith)]
      have hcon : (∫ s in (0 : ℝ)..(T' + 1), Real.sin (cm1RacetrackAngleBase T' 1 s)) =
          ∫ _ in (0 : ℝ)..(T' + 1), (1 : ℝ) :=
        intervalIntegral.integral_congr fun s hs => by
          rw [uIcc_of_le (by linarith)] at hs
          rw [cm1RacetrackAngleBase_eq_pi_div_two one_pos hT'_pos hs.2, Real.sin_pi_div_two]
      rw [hcon, intervalIntegral.integral_const]; ring
    have hy_at_T2 : y₀ (T' + 2) = T' + 1 := by
      dsimp only [y₀]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (him_cont.intervalIntegrable 0 (T' + 1)) (him_cont.intervalIntegrable (T' + 1) (T' + 2))]
      change y₀ (T' + 1) + ∫ s in (T' + 1)..(T' + 2), (v s).im = T' + 1
      rw [hy_at_T1, him_eq (T' + 1) (T' + 2) (by linarith) (by linarith) (by rw [hP'_eq]; linarith),
        hy_turn1, add_zero]
    have hy_at_2T4 : y₀ (2 * T' + 4) = -1 := by
      dsimp only [y₀]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (him_cont.intervalIntegrable 0 (T' + 2)) (him_cont.intervalIntegrable (T' + 2) (2 * T' + 4))]
      change y₀ (T' + 2) + ∫ s in (T' + 2)..(2 * T' + 4), (v s).im = -1
      rw [hy_at_T2, him_eq (T' + 2) (2 * T' + 4) (by linarith) (by linarith) (by rw [hP'_eq]; linarith)]
      have hcon : (∫ s in (T' + 2)..(2 * T' + 4), Real.sin (cm1RacetrackAngleBase T' 1 s)) =
          ∫ _ in (T' + 2)..(2 * T' + 4), (-1 : ℝ) :=
        intervalIntegral.integral_congr fun s hs => by
          rw [uIcc_of_le (by linarith)] at hs
          have h1 : 1 ≤ (s - (T' + 1)) / 1 := by linarith [hs.1]
          have h2 : (s - (2 * T' + 3 + 1)) / 1 ≤ 0 := by linarith [hs.2]
          unfold cm1RacetrackAngleBase
          rw [cm1SmoothStep_one_of_one_le h1, cm1SmoothStep_zero_of_nonpos h2]
          have : Real.pi / 2 - Real.pi * 1 - Real.pi * 0 = -(Real.pi / 2) := by ring
          rw [this, Real.sin_neg, Real.sin_pi_div_two]
      rw [hcon, intervalIntegral.integral_const]; ring
    have hy_at_2T5 : y₀ (2 * T' + 5) = -1 := by
      have hyP : y₀ P' = 0 := hv_int.2
      have htail : (∫ s in (2 * T' + 5)..P', (v s).im) = 1 := by
        rw [him_eq (2 * T' + 5) P' (by linarith) (by rw [hP'_eq]; linarith) le_rfl]
        have hcon : (∫ s in (2 * T' + 5)..P', Real.sin (cm1RacetrackAngleBase T' 1 s)) =
            ∫ _ in (2 * T' + 5)..P', (1 : ℝ) :=
          intervalIntegral.integral_congr fun s hs => by
            rw [uIcc_of_le (by rw [hP'_eq]; linarith)] at hs
            rw [cm1RacetrackAngleBase_eq_neg_three_pi_div_two hT'_pos one_pos (by linarith [hs.1]),
              Real.sin_neg, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
              Real.sin_add_pi, Real.sin_pi_div_two, neg_neg]
        rw [hcon, intervalIntegral.integral_const, hP'_eq]; ring
      have hsum : y₀ (2 * T' + 5) + ∫ s in (2 * T' + 5)..P', (v s).im = y₀ P' := by
        dsimp only [y₀]
        exact intervalIntegral.integral_add_adjacent_intervals
          (him_cont.intervalIntegrable 0 (2 * T' + 5)) (him_cont.intervalIntegrable (2 * T' + 5) P')
      linarith only [hyP, htail, hsum]
    -- Bound `y₀(u) ∈ [-2, T' + 2]` on each of the 5 subintervals of `[0, P']`.
    have hy_lip : ∀ a b : ℝ, a ≤ b → |y₀ b - y₀ a| ≤ b - a := by
      intro a b hab
      have hdiff : y₀ b - y₀ a = ∫ s in a..b, (v s).im := by
        dsimp only [y₀]
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (him_cont.intervalIntegrable 0 a) (him_cont.intervalIntegrable a b),
          add_sub_cancel_left]
      rw [hdiff]
      have hbd : ∀ s ∈ uIoc a b, ‖(v s).im‖ ≤ (1 : ℝ) := by
        intro s _
        rw [Real.norm_eq_abs]
        exact (Complex.abs_im_le_norm (v s)).trans (le_of_eq (cm1RacetrackVel_norm T' 1 s))
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h1
      linarith only [h1]
    have hy_bounds : -2 ≤ y₀ u ∧ y₀ u ≤ T' + 2 := by
      by_cases hu1 : u ≤ T' + 1
      · have hval : y₀ u = u := by
          dsimp only [y₀]
          rw [him_eq 0 u le_rfl hu.1 (by rw [hP'_eq]; linarith)]
          have hcon : (∫ s in (0 : ℝ)..u, Real.sin (cm1RacetrackAngleBase T' 1 s)) =
              ∫ _ in (0 : ℝ)..u, (1 : ℝ) :=
            intervalIntegral.integral_congr fun s hs => by
              rw [uIcc_of_le hu.1] at hs
              rw [cm1RacetrackAngleBase_eq_pi_div_two one_pos hT'_pos (hs.2.trans hu1),
                Real.sin_pi_div_two]
          rw [hcon, intervalIntegral.integral_const]; ring
        rw [hval]; exact ⟨by linarith [hu.1], by linarith⟩
      · push Not at hu1
        by_cases hu2 : u ≤ T' + 2
        · have h1 := abs_le.mp (hy_lip (T' + 1) u hu1.le)
          rw [hy_at_T1] at h1
          exact ⟨by linarith [h1.1, hT'_pos], by linarith [h1.2]⟩
        · push Not at hu2
          by_cases hu3 : u ≤ 2 * T' + 4
          · have hval : y₀ u = (T' + 1) - (u - (T' + 2)) := by
              have hdiff : y₀ u - y₀ (T' + 2) = ∫ s in (T' + 2)..u, (v s).im := by
                dsimp only [y₀]
                rw [← intervalIntegral.integral_add_adjacent_intervals
                  (him_cont.intervalIntegrable 0 (T' + 2)) (him_cont.intervalIntegrable (T' + 2) u),
                  add_sub_cancel_left]
              rw [hy_at_T2, him_eq (T' + 2) u (by linarith) hu2.le (by rw [hP'_eq]; linarith)] at hdiff
              have hcon : (∫ s in (T' + 2)..u, Real.sin (cm1RacetrackAngleBase T' 1 s)) =
                  ∫ _ in (T' + 2)..u, (-1 : ℝ) :=
                intervalIntegral.integral_congr fun s hs => by
                  rw [uIcc_of_le hu2.le] at hs
                  have h1 : 1 ≤ (s - (T' + 1)) / 1 := by linarith [hs.1]
                  have h2 : (s - (2 * T' + 3 + 1)) / 1 ≤ 0 := by linarith [hs.2]
                  unfold cm1RacetrackAngleBase
                  rw [cm1SmoothStep_one_of_one_le h1, cm1SmoothStep_zero_of_nonpos h2]
                  have : Real.pi / 2 - Real.pi * 1 - Real.pi * 0 = -(Real.pi / 2) := by ring
                  rw [this, Real.sin_neg, Real.sin_pi_div_two]
              rw [hcon, intervalIntegral.integral_const, smul_eq_mul] at hdiff
              linarith
            rw [hval]; exact ⟨by linarith, by linarith⟩
          · push Not at hu3
            by_cases hu4 : u ≤ 2 * T' + 5
            · have h1 := abs_le.mp (hy_lip (2 * T' + 4) u hu3.le)
              rw [hy_at_2T4] at h1
              exact ⟨by linarith [h1.1], by linarith [h1.2, hT'_pos]⟩
            · push Not at hu4
              have h1 := abs_le.mp (hy_lip (2 * T' + 5) u hu4.le)
              rw [hy_at_2T5] at h1
              exact ⟨by linarith [h1.1, hu.2, hP'_eq], by linarith [h1.2, hu.2, hP'_eq, hT'_pos]⟩
    exact ⟨hx_bounds.1, hx_bounds.2, hy_bounds.1, hy_bounds.2⟩
  -- Extend periodicity bounds to ALL `u : ℝ` via `m = ⌊u / P'⌋`.
  have hxy_all_bounds : ∀ u : ℝ, 0 ≤ x₀ u ∧ x₀ u ≤ 1 ∧ -2 ≤ y₀ u ∧ y₀ u ≤ T' + 2 := by
    have hx_zper : ∀ (m : ℤ) (u : ℝ), x₀ (u + (m : ℝ) * P') = x₀ u := by
      intro m
      induction m using Int.induction_on with
      | zero => intro u; simp
      | succ k ih =>
        intro u
        rw [show ((k + 1 : ℤ) : ℝ) = ((k : ℤ) : ℝ) + 1 by push_cast; ring,
          show u + (((k : ℤ) : ℝ) + 1) * P' = (u + ((k : ℤ) : ℝ) * P') + P' by ring,
          hx₀_per, ih]
      | pred k ih =>
        intro u
        rw [show ((-(k : ℤ) - 1 : ℤ) : ℝ) = ((-(k : ℤ) : ℤ) : ℝ) - 1 by push_cast; ring]
        have h1 := ih (u - P')
        rw [show u - P' + ((-(k : ℤ) : ℤ) : ℝ) * P' =
          u + (((-(k : ℤ) : ℤ) : ℝ) - 1) * P' by ring] at h1
        rw [h1]
        have h2 := hx₀_per (u - P')
        rw [sub_add_cancel] at h2
        exact h2.symm
    have hy_zper : ∀ (m : ℤ) (u : ℝ), y₀ (u + (m : ℝ) * P') = y₀ u := by
      intro m
      induction m using Int.induction_on with
      | zero => intro u; simp
      | succ k ih =>
        intro u
        rw [show ((k + 1 : ℤ) : ℝ) = ((k : ℤ) : ℝ) + 1 by push_cast; ring,
          show u + (((k : ℤ) : ℝ) + 1) * P' = (u + ((k : ℤ) : ℝ) * P') + P' by ring,
          hy₀_per, ih]
      | pred k ih =>
        intro u
        rw [show ((-(k : ℤ) - 1 : ℤ) : ℝ) = ((-(k : ℤ) : ℤ) : ℝ) - 1 by push_cast; ring]
        have h1 := ih (u - P')
        rw [show u - P' + ((-(k : ℤ) : ℤ) : ℝ) * P' =
          u + (((-(k : ℤ) : ℤ) : ℝ) - 1) * P' by ring] at h1
        rw [h1]
        have h2 := hy₀_per (u - P')
        rw [sub_add_cancel] at h2
        exact h2.symm
    intro u
    set m : ℤ := Int.floor (u / P')
    set τ : ℝ := u - (m : ℝ) * P'
    have hτ_mem : τ ∈ Icc (0 : ℝ) P' := by
      have h1 : (m : ℝ) ≤ u / P' := Int.floor_le (u / P')
      have h2 : u / P' < (m : ℝ) + 1 := Int.lt_floor_add_one (u / P')
      rw [le_div_iff₀ hP'_pos] at h1
      rw [div_lt_iff₀ hP'_pos] at h2
      exact ⟨by linarith, by linarith⟩
    have hu_eq : u = τ + (m : ℝ) * P' := by dsimp [τ]; ring
    rw [hu_eq, hx_zper, hy_zper]
    exact hxy_period_bounds τ hτ_mem
  -- Define the rescaled racetrack `c(t) = (r₀ + lam * x₀(t / lam)) + (θ₀ + lam * y₀(t / lam)) * I`.
  let c : ℝ → ℂ := fun t =>
    ((r₀ + lam * x₀ (t / lam) : ℝ) : ℂ) + ((θ₀ + lam * y₀ (t / lam) : ℝ) : ℂ) * I
  let P : ℝ := lam * P'
  have hP_pos : 0 < P := mul_pos hlam_pos hP'_pos
  have hc_sm : ContDiff ℝ ∞ c := by
    have hdiv : ContDiff ℝ ∞ (fun t : ℝ => t / lam) := contDiff_id.div_const lam
    have hx : ContDiff ℝ ∞ (fun t : ℝ => r₀ + lam * x₀ (t / lam)) :=
      contDiff_const.add (contDiff_const.mul (hx₀_sm.comp hdiv))
    have hy : ContDiff ℝ ∞ (fun t : ℝ => θ₀ + lam * y₀ (t / lam)) :=
      contDiff_const.add (contDiff_const.mul (hy₀_sm.comp hdiv))
    exact (Complex.ofRealCLM.contDiff.comp hx).add
      ((Complex.ofRealCLM.contDiff.comp hy).mul contDiff_const)
  have hc_deriv (t : ℝ) : HasDerivAt c (v (t / lam)) t := by
    have hd : HasDerivAt (fun s : ℝ => s / lam) (1 / lam) t := (hasDerivAt_id t).div_const lam
    have hdx : HasDerivAt (fun s : ℝ => r₀ + lam * x₀ (s / lam)) (v (t / lam)).re t := by
      have h1 := (((hx₀_deriv (t / lam)).comp t hd).const_mul lam).const_add r₀
      have hmul : lam * ((v (t / lam)).re * (1 / lam)) = (v (t / lam)).re := by
        field_simp [hlam_pos.ne']
      rwa [hmul] at h1
    have hdy : HasDerivAt (fun s : ℝ => θ₀ + lam * y₀ (s / lam)) (v (t / lam)).im t := by
      have h1 := (((hy₀_deriv (t / lam)).comp t hd).const_mul lam).const_add θ₀
      have hmul : lam * ((v (t / lam)).im * (1 / lam)) = (v (t / lam)).im := by
        field_simp [hlam_pos.ne']
      rwa [hmul] at h1
    have hcx : HasDerivAt (fun s : ℝ => ((r₀ + lam * x₀ (s / lam) : ℝ) : ℂ))
        (((v (t / lam)).re : ℝ) : ℂ) t :=
      hdx.ofReal_comp
    have hcy : HasDerivAt (fun s : ℝ => ((θ₀ + lam * y₀ (s / lam) : ℝ) : ℂ) * I)
        ((((v (t / lam)).im : ℝ) : ℂ) * I) t :=
      (hdy.ofReal_comp).mul_const I
    have hsum := hcx.add hcy
    rwa [Complex.re_add_im (v (t / lam))] at hsum
  refine ⟨c, P, hP_pos, hc_sm, ?_, ?_, ?_, ?_⟩
  · intro t
    have hdiv : (t + P) / lam = t / lam + P' := by dsimp [P]; field_simp [hlam_pos.ne']
    dsimp only [c]
    rw [hdiv, hx₀_per, hy₀_per]
  · intro t
    rw [(hc_deriv t).deriv]
    exact cm1RacetrackVel_norm T' 1 (t / lam)
  · intro t ht
    have hu_le : t / lam ≤ T' := by
      rw [hT'_def]; exact div_le_div_of_nonneg_right ht.2 hlam_pos.le
    have hu_ge : 0 ≤ t / lam := div_nonneg ht.1 hlam_pos.le
    have hx0 : x₀ (t / lam) = 0 := by
      dsimp only [x₀]
      calc (∫ s in (0 : ℝ)..(t / lam), (v s).re)
          = ∫ _ in (0 : ℝ)..(t / lam), (0 : ℝ) :=
            intervalIntegral.integral_congr fun s hs => by
              rw [uIcc_of_le hu_ge] at hs
              dsimp only [v]
              rw [cm1RacetrackVel_eq_I_of_flat hT'_pos one_pos hs.1 (by linarith [hs.2, hu_le]),
                Complex.I_re]
        _ = 0 := intervalIntegral.integral_zero
    have hy0 : y₀ (t / lam) = t / lam := by
      dsimp only [y₀]
      have hcon : (∫ s in (0 : ℝ)..(t / lam), (v s).im) = ∫ _ in (0 : ℝ)..(t / lam), (1 : ℝ) :=
        intervalIntegral.integral_congr fun s hs => by
          rw [uIcc_of_le hu_ge] at hs
          dsimp only [v]
          rw [cm1RacetrackVel_eq_I_of_flat hT'_pos one_pos hs.1 (by linarith [hs.2, hu_le]),
            Complex.I_im]
      rw [hcon, intervalIntegral.integral_const]; ring
    dsimp only [c]
    rw [hx0, hy0, mul_zero, add_zero, mul_div_cancel₀ _ hlam_pos.ne']
  · intro t
    have hb := hxy_all_bounds (t / lam)
    have hre : (c t).re = r₀ + lam * x₀ (t / lam) := by simp [c]
    have him : (c t).im = θ₀ + lam * y₀ (t / lam) := by simp [c]
    rw [hre, him]
    have hmθ1 : m_θ ≤ θ₀ - c₀ := min_le_left _ _
    have hmθ2 : m_θ ≤ d₀ - (θ₀ + T) := min_le_right _ _
    have hlamT : lam * T' = T := mul_div_cancel₀ T hlam_pos.ne'
    refine ⟨by nlinarith only [hb.1, hlam_pos, hr_lo],
      by nlinarith only [hb.2.1, hlam_le_r, hmr_def, hmr_pos, hlam_pos],
      by nlinarith only [hb.2.2.1, hlam_le_θ, hmθ1, hmθ_pos, hlam_pos], ?_⟩
    have hup : lam * y₀ (t / lam) ≤ lam * (T' + 2) := mul_le_mul_of_nonneg_left hb.2.2.2 hlam_pos.le
    have hup2 : lam * (T' + 2) = T + 2 * lam := by rw [mul_add, hlamT]; ring
    linarith only [hup, hup2, hlam_le_θ, hmθ2, hmθ_pos]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_racetrack_in_rectangle
