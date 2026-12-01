import TwoAxisHelicoid.TubeTISeparationEstimate
import TwoAxisHelicoid.TubeTILeadingHarmonic
import TwoAxisHelicoid.TubeBranchArcTame

/-!
# The tame branch-point dichotomy, with the root coordinate (batch 15, item 1)

`osserman_branch_dichotomy` (TwoAxisHelicoid/TubeBranchExceptionalArc.lean) exports only part of the inverse
root chart `ψ` and neither the root coordinate nor the V-slit data. This module re-runs it, on the
clash-free `TwoAxisHelicoid.TI` chain, on top of `tube_arc_tame_root_inverse_data` and
`tube_arc_tame_polar_expansion` (TwoAxisHelicoid/TubeBranchArcTame.lean, workflow osserman-vslit):

* `branch_polar_height_analytic_tame`: Lemma D_ω for the same `ψ`, with the root-coordinate data
  `ζ z₀ = 0`, `InjOn ζ (ball z₀ ρ)`, `ApproximatesLinearOn ζ id (ball z₀ ρ) (1/2)`, `4 r ≤ ρ` and
  `ζ (ψ l) = l` on `closedBall 0 r`, where `ζ = branchRootCoordinate F z₀ m`.
* `osserman_branch_dichotomy_tame`: every branch point (harmonic, conformal, normal form) has an
  inverse root chart `ψ` with all of the chart data that `tube_twin_not_fully_false`
  (TwoAxisHelicoid/TubeFalseBranchTwin.lean) consumes, and `ζ (ψ l) = l`. Either
  * (F) `X (ψ (ω l)) = X (ψ l)` on `ball 0 r` (fully false), or
  * (O) there is an `OssermanArcDatum` together with its `tube_arc_tame_datum` for `ζ`, the
    input format of the V-slit exchange.

The helper lemmas of TwoAxisHelicoid/TubeBranchExceptionalArc.lean are copied into `TwoAxisHelicoid.TI` (that module
imports the original chain, which clashes with TwoAxisHelicoid/PolarLengthCalculus.lean).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.TI
open Complex Set Metric Filter Topology InnerProductSpace
open scoped Topology

/-- The normal `Re p × Im p` is orthogonal to the null vector `p`. -/
theorem nullFrameNormal_dot_null (p : Fin 3 → ℂ) :
    ∑ j, (nullFrameNormal p j : ℂ) * p j = 0 := by
  have e0 : nullFrameNormal p 0 = (p 1).re * (p 2).im - (p 2).re * (p 1).im := rfl
  have e1 : nullFrameNormal p 1 = (p 2).re * (p 0).im - (p 0).re * (p 2).im := rfl
  have e2 : nullFrameNormal p 2 = (p 0).re * (p 1).im - (p 1).re * (p 0).im := rfl
  rw [Fin.sum_univ_three, e0, e1, e2]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.zero_re]
    ring
  · simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.zero_im]
    ring

/-- **The height over the tangent plane vanishes to order `m + 2`.** -/
theorem branch_height_order_bound {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ}
    (harmonic : ∀ᶠ z in 𝓝 z₀, ∀ j, HarmonicAt (fun w => X w j) z)
    {m : ℕ} {Ψ : ℂ → Fin 3 → ℂ} (anΨ : AnalyticAt ℂ Ψ z₀)
    (fac : ∀ᶠ z in 𝓝 z₀, immersionComplexCoefficient X z = (z - z₀) ^ m • Ψ z) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 z₀,
      |branchHeight X z₀ (nullFrameNormal (Ψ z₀)) z| ≤ C * ‖z - z₀‖ ^ (m + 2) := by
  have diffX : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ X z := harmonic.mono fun z hz =>
    (analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (hz j)).differentiableAt
  obtain ⟨C, rem⟩ := harmonic_power_normal_form diffX anΨ fac
  set ν := nullFrameNormal (Ψ z₀) with hν
  refine ⟨(∑ j, |ν j|) * C, ?_⟩
  filter_upwards [rem] with z hz
  set E := X z - X z₀ - coordinateRealPart ((z - z₀) ^ (m + 1) • (((m:ℂ) + 1)⁻¹ • Ψ z₀)) with hE
  have zero : ∑ j, ν j * ((z - z₀) ^ (m + 1) * (((m:ℂ) + 1)⁻¹ * Ψ z₀ j)).re = 0 := by
    have h : ∑ j, ν j * ((z - z₀) ^ (m + 1) * (((m:ℂ) + 1)⁻¹ * Ψ z₀ j)).re =
        ((z - z₀) ^ (m + 1) * ((m:ℂ) + 1)⁻¹ * ∑ j, (ν j : ℂ) * Ψ z₀ j).re := by
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (z - z₀) ^ (m + 1) * ((m:ℂ) + 1)⁻¹ * ((ν j : ℂ) * Ψ z₀ j) =
          (ν j : ℂ) * ((z - z₀) ^ (m + 1) * (((m:ℂ) + 1)⁻¹ * Ψ z₀ j)) by ring,
        Complex.re_ofReal_mul]
    rw [h, hν, nullFrameNormal_dot_null, mul_zero, Complex.zero_re]
  have hEj : ∀ j, E j = X z j - X z₀ j - ((z - z₀) ^ (m + 1) * (((m:ℂ) + 1)⁻¹ * Ψ z₀ j)).re := by
    intro j
    simp [hE, coordinateRealPart_apply]
  have term : ∀ j, ν j * (X z j - X z₀ j) =
      ν j * E j + ν j * ((z - z₀) ^ (m + 1) * (((m:ℂ) + 1)⁻¹ * Ψ z₀ j)).re := by
    intro j
    rw [hEj]
    ring
  have split : branchHeight X z₀ ν z = ∑ j, ν j * E j := by
    unfold branchHeight
    rw [Finset.sum_congr rfl fun j _ => term j, Finset.sum_add_distrib, zero, add_zero]
  rw [split]
  calc |∑ j, ν j * E j| ≤ ∑ j, |ν j * E j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |ν j| * ‖E‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((Real.norm_eq_abs (E j)).symm.le.trans (norm_le_pi_norm E j)) (abs_nonneg _)
    _ = (∑ j, |ν j|) * ‖E‖ := by rw [Finset.sum_mul]
    _ ≤ (∑ j, |ν j|) * (C * ‖z - z₀‖ ^ (m + 2)) :=
        mul_le_mul_of_nonneg_left hz (Finset.sum_nonneg fun j _ => abs_nonneg _)
    _ = (∑ j, |ν j|) * C * ‖z - z₀‖ ^ (m + 2) := by ring

/-- The height in the root coordinate is `O(|λ|^{m+2})`. -/
theorem branch_root_height_bound {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ}
    (harmonic : ∀ᶠ z in 𝓝 z₀, ∀ j, HarmonicAt (fun w => X w j) z)
    {m : ℕ} {Ψ : ℂ → Fin 3 → ℂ} (anΨ : AnalyticAt ℂ Ψ z₀)
    (fac : ∀ᶠ z in 𝓝 z₀, immersionComplexCoefficient X z = (z - z₀) ^ m • Ψ z)
    {ψ : ℂ → ℂ} {r : ℝ} (ψnear : ∀ l ∈ closedBall (0:ℂ) r, ‖ψ l - z₀‖ ≤ 2 * ‖l‖) :
    ∃ C ≥ 0, ∃ ρ > 0, ∀ l : ℂ, ‖l‖ < ρ → ‖l‖ ≤ r →
      |branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ l)| ≤ C * ‖l‖ ^ (m + 2) := by
  obtain ⟨C, hC⟩ := branch_height_order_bound harmonic anΨ fac
  obtain ⟨δ, δpos, hδ⟩ := Metric.eventually_nhds_iff.mp hC
  refine ⟨max C 0 * 2 ^ (m + 2), mul_nonneg (le_max_right _ _) (by positivity), δ / 2,
    by positivity, fun l hl hlr => ?_⟩
  have hn := ψnear l (mem_closedBall_zero_iff.mpr hlr)
  have hdist : dist (ψ l) z₀ < δ := by
    rw [dist_eq_norm]
    linarith
  have hb := hδ hdist
  calc |branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ l)| ≤ C * ‖ψ l - z₀‖ ^ (m + 2) := hb
    _ ≤ max C 0 * ‖ψ l - z₀‖ ^ (m + 2) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 * (2 * ‖l‖) ^ (m + 2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn _) (le_max_right _ _)
    _ = max C 0 * 2 ^ (m + 2) * ‖l‖ ^ (m + 2) := by
        rw [mul_pow (2:ℝ) ‖l‖ (m + 2)]
        ring

end TwoAxisHelicoid.TI

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology InnerProductSpace TwoAxisHelicoid.TI
open scoped Topology NNReal ComplexConjugate

/-- **Lemma D_ω with the root-coordinate data.** `branch_polar_height_analytic`, re-run on top of
`tube_arc_tame_root_inverse_data`: the same inverse root chart `ψ` and polar analyticity of
`h(ψ(R e^{iΘ}))` on the strip `|R| < r`, together with `ζ z₀ = 0`, injectivity and
`ApproximatesLinearOn ζ id (1/2)` of the root coordinate `ζ` on `ball z₀ ρ` (`4 r ≤ ρ`), and
`ζ (ψ l) = l` on `closedBall 0 r`. -/
theorem branch_polar_height_analytic_tame {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ}
    (harmonic : ∀ᶠ z in 𝓝 z₀, ∀ j, HarmonicAt (fun w => X w j) z)
    {m : ℕ} {Ψ : ℂ → Fin 3 → ℂ} (anΨ : AnalyticAt ℂ Ψ z₀) (Ψ0 : Ψ z₀ ≠ 0)
    (nullΨ : ComplexNull (Ψ z₀))
    (fac : ∀ᶠ z in 𝓝 z₀, immersionComplexCoefficient X z = (z - z₀) ^ m • Ψ z) :
    ∃ (r : ℝ) (ψ : ℂ → ℂ) (Lψ : ℂ → ℂ →L[ℝ] ℂ) (ρ : ℝ),
      0 < r ∧ 4 * r ≤ ρ ∧ ψ 0 = z₀ ∧ ContinuousOn ψ (closedBall 0 r) ∧ InjOn ψ (closedBall 0 r) ∧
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
      (∀ l ∈ closedBall (0:ℂ) r, branchRootCoordinate
        (fun z => ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X z - X z₀)) z₀ m (ψ l) = l) ∧
      (∀ l ∈ closedBall (0:ℂ) r, ∀ j, HarmonicAt (fun w => X w j) (ψ l)) ∧
      (∀ l ∈ ball (0:ℂ) r, l ≠ 0 → AnalyticAt ℝ ψ l) ∧
      AnalyticOnNhd ℝ (fun p : ℝ × ℝ =>
        branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ (branchPolar p.1 p.2)))
        {p : ℝ × ℝ | |p.1| < r} := by
  obtain ⟨r₀, ψ, Lψ, ρ, r₀pos, r₀ρ, ψ0, ψcont, ψinj, ψnear, ψderiv, ψsmooth, Xsmooth, projection,
    ζ0, injζ, ζapprox, ζψ⟩ := tube_arc_tame_root_inverse_data harmonic anΨ Ψ0 nullΨ fac
  have ρpos : 0 < ρ := by linarith
  have ψball : ∀ l ∈ closedBall (0:ℂ) r₀, ψ l ∈ ball z₀ ρ := by
    intro l hl
    have b := ψnear l hl
    rw [mem_closedBall, dist_zero_right] at hl
    rw [mem_ball, dist_eq_norm]
    linarith
  obtain ⟨Ah, Bh, anAh, anBh, Ah0, splitEv⟩ := branch_holomorphic_split harmonic anΨ Ψ0 nullΨ fac
  have diffX : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ X z := harmonic.mono fun z hz =>
    (analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (hz j)).differentiableAt
  obtain ⟨C, rem⟩ := harmonic_power_normal_form diffX anΨ fac
  obtain ⟨C₁, C₂, est⟩ := branch_projection_estimates harmonic anΨ Ψ0 nullΨ fac rem
  obtain ⟨ρ₁, ρ₁pos, hρ₁⟩ := Metric.eventually_nhds_iff.mp (est.and (harmonic.and splitEv))
  set F : ℂ → ℂ := fun z => ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X z - X z₀) with hF
  set ζ := branchRootCoordinate F z₀ m with hζ
  set ν := nullFrameNormal (Ψ z₀) with hν
  set h := branchHeight X z₀ ν with hh
  -- the working radius
  set r := min r₀ (min (ρ₁ / 4) (1 / (4 * (|C₁| + 1)))) with hr
  have rpos : 0 < r := lt_min r₀pos (lt_min (by positivity) (by positivity))
  have rr₀ : r ≤ r₀ := min_le_left _ _
  have rρ₁ : r ≤ ρ₁ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have rC₁ : r ≤ 1 / (4 * (|C₁| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have closedSub : closedBall (0:ℂ) r ⊆ closedBall (0:ℂ) r₀ := closedBall_subset_closedBall rr₀
  have openSub : ball (0:ℂ) r ⊆ ball (0:ℂ) r₀ := ball_subset_ball rr₀
  have near : ∀ l ∈ closedBall (0:ℂ) r, dist (ψ l) z₀ < ρ₁ := by
    intro l hl
    have b := ψnear l (closedSub hl)
    rw [mem_closedBall, dist_zero_right] at hl
    rw [dist_eq_norm]
    linarith
  -- the height is analytic where the surface is harmonic
  have anX : ∀ z, (∀ j, HarmonicAt (fun w => X w j) z) → AnalyticAt ℝ X z := fun z hz =>
    analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (hz j)
  have anh : ∀ z, (∀ j, HarmonicAt (fun w => X w j) z) → AnalyticAt ℝ h z := by
    intro z hz
    have form : h = fun w => ∑ j, ν j * (X w j - X z₀ j) := rfl
    rw [form]
    exact Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul
      ((_root_.HarmonicAt.analyticAt (hz j)).sub analyticAt_const)
  -- the inverse root coordinate is analytic away from 0
  have ψanalytic : ∀ l ∈ ball (0:ℂ) r, l ≠ 0 → AnalyticAt ℝ ψ l := by
    intro l hlb hl0
    have hlc : l ∈ closedBall (0:ℂ) r := ball_subset_closedBall hlb
    have hz : ψ l ≠ z₀ := by
      intro equal
      apply hl0
      have := ζψ l (closedSub hlc)
      rw [equal] at this
      rw [← this]
      change branchRootCoordinate F z₀ m z₀ = 0
      simp [branchRootCoordinate]
    obtain ⟨hE, -, -⟩ := (hρ₁ (near l hlc)).1
    have harmonicAt := (hρ₁ (near l hlc)).2.1
    have analyticF : AnalyticAt ℝ F (ψ l) := by
      have h1 : AnalyticAt ℝ (fun z => nullFrameProjection (Ψ z₀) (X z - X z₀)) (ψ l) :=
        ((nullFrameProjection (Ψ z₀)).analyticAt _).comp ((anX _ harmonicAt).sub analyticAt_const)
      exact (analyticAt_const (v := ((m:ℝ)+1))).smul h1
    have slit : 1 + branchRootError F z₀ m (ψ l) ∈ slitPlane := by
      have e := branchRootError_norm_le (F := F) (z := ψ l) hE
      have small : C₁ * ‖ψ l - z₀‖ ≤ 1 / 2 := by
        have b := ψnear l (closedSub hlc)
        rw [mem_closedBall, dist_zero_right] at hlc
        have h1 : C₁ * ‖ψ l - z₀‖ ≤ |C₁| * (2 * r) :=
          mul_le_mul (le_abs_self C₁) (b.trans (by linarith)) (norm_nonneg _) (abs_nonneg _)
        have h2 : |C₁| * (2 * r) ≤ |C₁| * (2 * (1 / (4 * (|C₁| + 1)))) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        have h3 : |C₁| * (2 * (1 / (4 * (|C₁| + 1)))) ≤ 1 / 2 := by
          rw [show |C₁| * (2 * (1 / (4 * (|C₁| + 1)))) = |C₁| / (2 * (|C₁| + 1)) by
            field_simp; ring]
          rw [div_le_iff₀ (by positivity)]
          nlinarith [abs_nonneg C₁]
        linarith
      rw [mem_slitPlane_iff]
      left
      have re := Complex.abs_re_le_norm (branchRootError F z₀ m (ψ l))
      rw [abs_le] at re
      simp only [Complex.add_re, Complex.one_re]
      linarith [re.1, e.trans small]
    have analyticζ : AnalyticAt ℝ ζ (ψ l) := branchRootCoordinate_analyticAt hz analyticF slit
    obtain ⟨hψl, closeψ⟩ := ψderiv l (openSub hlb) hl0
    have ballNhds : closedBall (0:ℂ) r₀ ∈ 𝓝 l :=
      mem_of_superset (isOpen_ball.mem_nhds (openSub hlb)) ball_subset_closedBall
    have inverse : ∀ᶠ y in 𝓝 l, ζ (ψ y) = y := by
      filter_upwards [ballNhds] with y hy
      exact ζψ y hy
    have chain : HasFDerivAt (fun y => ζ (ψ y)) ((fderiv ℝ ζ (ψ l)).comp (Lψ l)) l :=
      analyticζ.differentiableAt.hasFDerivAt.comp l hψl
    have identity : HasFDerivAt (fun y => ζ (ψ y)) (ContinuousLinearMap.id ℝ ℂ) l :=
      (hasFDerivAt_id l).congr_of_eventuallyEq inverse
    have compId := chain.unique identity
    have surjective : Function.Surjective (fderiv ℝ ζ (ψ l)) := by
      intro v
      refine ⟨Lψ l v, ?_⟩
      have := congrArg (fun T : ℂ →L[ℝ] ℂ => T v) compId
      simpa using this
    have injective : Function.Injective (fderiv ℝ ζ (ψ l)) :=
      (LinearMap.injective_iff_surjective (f := ((fderiv ℝ ζ (ψ l)) : ℂ →ₗ[ℝ] ℂ))).mpr surjective
    exact analyticAt_of_local_left_inverse analyticζ injective
      (ψcont.continuousAt ballNhds) inverse
  -- the height away from the axis
  have offAxis : ∀ p : ℝ × ℝ, |p.1| < r → p.1 ≠ 0 →
      AnalyticAt ℝ (fun q : ℝ × ℝ => h (ψ (branchPolar q.1 q.2))) p := by
    intro p hp hp0
    have hl : branchPolar p.1 p.2 ∈ ball (0:ℂ) r := by
      rw [mem_ball, dist_zero_right, branchPolar_norm_abs]
      exact hp
    have hl0 : branchPolar p.1 p.2 ≠ 0 := by
      intro h0
      have := branchPolar_norm_abs p.1 p.2
      rw [h0, norm_zero] at this
      exact hp0 (abs_eq_zero.mp this.symm)
    have harmonicAt := (hρ₁ (near _ (ball_subset_closedBall hl))).2.1
    exact (anh _ harmonicAt).comp_of_eq
      ((ψanalytic _ hl hl0).comp_of_eq (branchPolar_analyticAt p) rfl) rfl
  -- the height across the axis
  have onAxis : ∀ θ₀ : ℝ,
      AnalyticAt ℝ (fun q : ℝ × ℝ => h (ψ (branchPolar q.1 q.2))) (0, θ₀) := by
    intro θ₀
    set G := branchPolarRatio Ah Bh z₀ m with hG
    have one : ∀ θ, G (0, θ) = 1 := fun θ => by rw [hG, branchPolarRatio_zero, Ah0]
    have anG : AnalyticAt ℝ G (0, θ₀) := branchPolarRatio_analyticAt m anAh anBh θ₀
    have slit : G (0, θ₀) ∈ slitPlane := by
      rw [one]
      exact one_mem_slitPlane
    set P := branchPolarRoot G m with hP
    have anP : AnalyticAt ℝ P (0, θ₀) := branchPolarRoot_analyticAt m anG slit
    have injP : Function.Injective (fderiv ℝ P (0, θ₀)) :=
      branchPolarRoot_fderiv_injective m anG one
    let A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      ((fderiv ℝ P (0, θ₀)).toLinearMap.linearEquivOfInjective injP rfl).toContinuousLinearEquiv
    have coe : (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) = fderiv ℝ P (0, θ₀) :=
      ContinuousLinearMap.ext fun v => rfl
    have strict : HasStrictFDerivAt P (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) (0, θ₀) := by
      rw [coe]
      exact anP.hasStrictFDerivAt
    set Φ := strict.toOpenPartialHomeomorph P with hΦ
    have source : ((0 : ℝ), θ₀) ∈ Φ.source := strict.mem_toOpenPartialHomeomorph_source
    have Pθ₀ : P (0, θ₀) = (0, θ₀) := branchPolarRoot_axis m one θ₀
    have Φθ₀ : Φ (0, θ₀) = (0, θ₀) := Pθ₀
    have target : ((0 : ℝ), θ₀) ∈ Φ.target := by
      rw [← Φθ₀]
      exact Φ.map_source source
    have anQ : AnalyticAt ℝ Φ.symm (0, θ₀) := by
      have := Φ.analyticAt_symm' source anP coe.symm
      rw [Φθ₀] at this
      exact this
    have Qθ₀ : Φ.symm (0, θ₀) = (0, θ₀) := by
      have := Φ.left_inv source
      rw [Φθ₀] at this
      exact this
    have contQ : ContinuousAt Φ.symm (0, θ₀) := anQ.continuousAt
    -- the image of the inverse is close to the branch point
    have smallImage : ∀ᶠ y in 𝓝 ((0 : ℝ), θ₀),
        ‖branchPolar (Φ.symm y).1 (Φ.symm y).2‖ < min ρ ρ₁ := by
      have tend : Tendsto (fun y => (Φ.symm y).1) (𝓝 ((0 : ℝ), θ₀)) (𝓝 0) := by
        have h := (continuous_fst.continuousAt.comp contQ).tendsto
        have e : (Prod.fst ∘ Φ.symm) ((0:ℝ), θ₀) = 0 := by simp [Qθ₀]
        rw [e] at h
        exact h
      have absTend : Tendsto (fun y => |(Φ.symm y).1|) (𝓝 ((0 : ℝ), θ₀)) (𝓝 0) := by
        simpa using tend.abs
      filter_upwards [absTend.eventually (gt_mem_nhds (lt_min ρpos ρ₁pos))] with y hy
      rw [branchPolar_norm_abs]
      exact hy
    have smallPoint : ∀ᶠ y in 𝓝 ((0 : ℝ), θ₀), |y.1| < r := by
      have tend : Tendsto (fun y : ℝ × ℝ => |y.1|) (𝓝 ((0 : ℝ), θ₀)) (𝓝 0) := by
        have := (continuous_fst.abs.tendsto ((0 : ℝ), θ₀))
        simpa using this
      exact tend.eventually (gt_mem_nhds rpos)
    have identify : ∀ᶠ y in 𝓝 ((0 : ℝ), θ₀),
        ψ (branchPolar y.1 y.2) = z₀ + branchPolar (Φ.symm y).1 (Φ.symm y).2 := by
      filter_upwards [Φ.open_target.mem_nhds target, smallImage, smallPoint] with y hyt hsmall hy
      have right : P (Φ.symm y) = y := Φ.right_inv hyt
      set q := Φ.symm y with hq
      have qρ : ‖branchPolar q.1 q.2‖ < ρ := hsmall.trans_le (min_le_left _ _)
      have qρ₁ : ‖branchPolar q.1 q.2‖ < ρ₁ := hsmall.trans_le (min_le_right _ _)
      have yball : branchPolar y.1 y.2 ∈ closedBall (0:ℂ) r₀ := by
        rw [mem_closedBall, dist_zero_right, branchPolar_norm_abs]
        linarith
      by_cases hq0 : q.1 = 0
      · have y0 : y.1 = 0 := by
          have := congrArg Prod.fst right
          rw [← this]
          simp [hP, branchPolarRoot, hq0]
        have bq : branchPolar q.1 q.2 = 0 := by simp [branchPolar, hq0]
        have by0 : branchPolar y.1 y.2 = 0 := by simp [branchPolar, y0]
        rw [bq, by0, add_zero, ψ0]
      · have zball : z₀ + branchPolar q.1 q.2 ∈ ball z₀ ρ := by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
          exact qρ
        have splitq := (hρ₁ (show dist (z₀ + branchPolar q.1 q.2) z₀ < ρ₁ by
          rw [dist_eq_norm, add_sub_cancel_left]
          exact qρ₁)).2.2
        rw [add_sub_cancel_left] at splitq
        have polar := branchRootCoordinate_polar (F := F) (Ah := Ah) (Bh := Bh) hq0 splitq
        have rootValue : ζ (z₀ + branchPolar q.1 q.2) = branchPolar y.1 y.2 := by
          change branchRootCoordinate F z₀ m (z₀ + branchPolar q.1 q.2) = _
          rw [polar, ← branchPolarRoot_polar, ← hG, ← hP, right]
        apply injζ (ψball _ yball) zball
        rw [ζψ _ yball, rootValue]
    have composite : AnalyticAt ℝ (fun y => h (z₀ + branchPolar (Φ.symm y).1 (Φ.symm y).2))
        (0, θ₀) := by
      have inner : AnalyticAt ℝ (fun y => z₀ + branchPolar (Φ.symm y).1 (Φ.symm y).2) (0, θ₀) :=
        analyticAt_const.add ((branchPolar_analyticAt (Φ.symm (0, θ₀))).comp anQ)
      have value : z₀ + branchPolar (Φ.symm (0, θ₀)).1 (Φ.symm (0, θ₀)).2 = z₀ := by
        rw [Qθ₀]
        simp [branchPolar]
      have harmonic₀ := (hρ₁ (show dist z₀ z₀ < ρ₁ by rw [dist_self]; exact ρ₁pos)).2.1
      exact (anh z₀ harmonic₀).comp_of_eq inner value
    exact composite.congr (identify.mono fun y hy => congrArg h hy.symm)
  refine ⟨r, ψ, Lψ, ρ, rpos, by linarith, ψ0, ψcont.mono closedSub, ψinj.mono closedSub,
    fun l hl => ψnear l (closedSub hl), fun l hl hl0 => ψderiv l (openSub hl) hl0,
    fun l hl hl0 => ψsmooth l (openSub hl) hl0, fun l hl => Xsmooth l (closedSub hl),
    fun l hl => projection l (closedSub hl), ζ0, injζ, ζapprox, fun l hl => ζψ l (closedSub hl),
    fun l hl => (hρ₁ (near l hl)).2.1, ψanalytic, ?_⟩
  intro p hp
  by_cases hp0 : p.1 = 0
  · have e : p = (0, p.2) := Prod.ext hp0 rfl
    rw [e]
    exact onAxis p.2
  · exact offAxis p hp hp0

/-- **The tame dichotomy (batch 15, item 1).** `osserman_branch_dichotomy` with the inverse
root chart exported in full (`Lψ`, the derivative bound, `‖ψ l − z₀‖ ≤ 2‖l‖`) and with the root
coordinate `ζ = branchRootCoordinate F z₀ m`: `ζ z₀ = 0`, injective and within `1/2` of the identity
in derivative on `ball z₀ ρ` (`4 r ≤ ρ`), and `ζ (ψ l) = l` on `closedBall 0 r`. Either the point
is fully false, `X (ψ (ω l)) = X (ψ l)` on `ball 0 r`, or it carries an `OssermanArcDatum`
together with the `tube_arc_tame_datum` of the V-slit exchange (study §4.16 (a), `tame`). -/
theorem osserman_branch_dichotomy_tame {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ}
    (harmonic : ∀ᶠ z in 𝓝 z₀, ∀ j, HarmonicAt (fun w => X w j) z)
    (conformal : ∀ᶠ z in 𝓝 z₀, ConformalCoordinateDerivatives X z)
    {m : ℕ} (hm : 1 ≤ m) {Ψ : ℂ → Fin 3 → ℂ} (anΨ : AnalyticAt ℂ Ψ z₀) (Ψ0 : Ψ z₀ ≠ 0)
    (nullΨ : ComplexNull (Ψ z₀))
    (fac : ∀ᶠ z in 𝓝 z₀, immersionComplexCoefficient X z = (z - z₀) ^ m • Ψ z) :
    ∃ (r : ℝ) (ψ : ℂ → ℂ) (Lψ : ℂ → ℂ →L[ℝ] ℂ) (ρ : ℝ),
      0 < r ∧ 4 * r ≤ ρ ∧ ψ 0 = z₀ ∧ ContinuousOn ψ (closedBall 0 r) ∧
      InjOn ψ (closedBall 0 r) ∧
      (∀ l ∈ closedBall (0:ℂ) r, ‖ψ l - z₀‖ ≤ 2 * ‖l‖) ∧
      (∀ l ∈ ball (0:ℂ) r, l ≠ 0 → HasFDerivAt ψ (Lψ l) l ∧ ∀ w, ‖Lψ l w - w‖ ≤ ‖w‖ / 2) ∧
      (∀ l ∈ closedBall (0:ℂ) r,
        ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X (ψ l) - X z₀) = l ^ (m+1)) ∧
      branchRootCoordinate (fun z => ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X z - X z₀)) z₀ m
        z₀ = 0 ∧
      InjOn (branchRootCoordinate (fun z => ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X z - X z₀))
        z₀ m) (ball z₀ ρ) ∧
      ApproximatesLinearOn (branchRootCoordinate
        (fun z => ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X z - X z₀)) z₀ m)
        (ContinuousLinearMap.id ℝ ℂ) (ball z₀ ρ) (1/2 : ℝ≥0) ∧
      (∀ l ∈ closedBall (0:ℂ) r, branchRootCoordinate
        (fun z => ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X z - X z₀)) z₀ m (ψ l) = l) ∧
      ((∀ l ∈ ball (0:ℂ) r,
          X (ψ (exp (2 * Real.pi * I / ((m + 1 : ℕ) : ℂ)) * l)) = X (ψ l)) ∨
        ∃ (t₁ : ℝ) (θ : ℝ → ℝ),
          OssermanArcDatum X z₀ t₁ (fun s => ψ (branchPolar s (θ s)))
            (fun s => ψ (exp (2 * Real.pi * I / ((m + 1 : ℕ) : ℂ)) * branchPolar s (θ s)))
            (fun z => ψ (polarChart θ z))
            (fun z => ψ (exp (2 * Real.pi * I / ((m + 1 : ℕ) : ℂ)) * polarChart θ z)) ∧
          tube_arc_tame_datum z₀ t₁ (fun s => ψ (branchPolar s (θ s)))
            (fun s => ψ (exp (2 * Real.pi * I / ((m + 1 : ℕ) : ℂ)) * branchPolar s (θ s)))
            (fun z => ψ (polarChart θ z))
            (fun z => ψ (exp (2 * Real.pi * I / ((m + 1 : ℕ) : ℂ)) * polarChart θ z))
            (branchRootCoordinate
              (fun z => ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X z - X z₀)) z₀ m)
            ψ θ (exp (2 * Real.pi * I / ((m + 1 : ℕ) : ℂ))) ρ r) := by
  obtain ⟨r, ψ, Lψ, ρ, rpos, rρ, ψ0, ψcont, ψinj, ψnear, ψderiv, ψsmooth, Xsmooth, projection,
    ζ0, ζinj, ζapprox, ζψ, harmonicψ, ψan, Hpolar⟩ :=
    branch_polar_height_analytic_tame harmonic anΨ Ψ0 nullΨ fac
  obtain ⟨-, ωpow, ω1, ωnorm⟩ := branch_rotation_facts hm
  set ω := exp (2 * Real.pi * I / ((m + 1 : ℕ) : ℂ)) with hω
  refine ⟨r, ψ, Lψ, ρ, rpos, rρ, ψ0, ψcont, ψinj, ψnear, ψderiv, projection, ζ0, ζinj, ζapprox,
    ζψ, ?_⟩
  have ω0 : ω ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at ωnorm
    exact zero_ne_one ωnorm
  have ωball : ∀ l ∈ ball (0:ℂ) r, ω * l ∈ ball (0:ℂ) r := by
    intro l hl
    rw [mem_ball, dist_zero_right, norm_mul, ωnorm, one_mul]
    rwa [mem_ball, dist_zero_right] at hl
  set ν := nullFrameNormal (Ψ z₀) with hν
  set σ := Real.sqrt (nullFrameScale (Ψ z₀)) with hσ
  have spos : 0 < nullFrameScale (Ψ z₀) := complexNull_real_pos nullΨ Ψ0
  have σpos : 0 < σ := Real.sqrt_pos.mpr spos
  -- the height is analytic off the branch point
  have anH : ∀ l ∈ ball (0:ℂ) r, l ≠ 0 →
      AnalyticAt ℝ (fun l => branchHeight X z₀ ν (ψ l)) l := by
    intro l hl hl0
    have hh : AnalyticAt ℝ (branchHeight X z₀ ν) (ψ l) := by
      have form : branchHeight X z₀ ν = fun w => ∑ j, ν j * (X w j - X z₀ j) := rfl
      rw [form]
      exact Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul
        ((_root_.HarmonicAt.analyticAt (harmonicψ l (ball_subset_closedBall hl) j)).sub
          analyticAt_const)
    exact hh.comp_of_eq (ψan l hl hl0) rfl
  have an₁ : ∀ l ∈ ball (0:ℂ) r, l ≠ 0 →
      AnalyticAt ℝ (fun l => branchHeight X z₀ ν (ψ l) / σ) l :=
    fun l hl hl0 => (anH l hl hl0).div_const
  have an₂ : ∀ l ∈ ball (0:ℂ) r, l ≠ 0 →
      AnalyticAt ℝ (fun l => branchHeight X z₀ ν (ψ (ω * l)) / σ) l := by
    intro l hl hl0
    have hmul : AnalyticAt ℝ (fun l : ℂ => ω * l) l := analyticAt_const.mul analyticAt_id
    exact ((anH (ω * l) (ωball l hl) (mul_ne_zero ω0 hl0)).comp_of_eq hmul rfl).div_const
  -- polar analyticity of the two sheets and of their difference
  have rot : ∀ q : ℝ × ℝ, ω * branchPolar q.1 q.2 =
      branchPolar q.1 (q.2 + 2 * Real.pi / ((m:ℝ) + 1)) := fun q => branch_rotation_polar m q.1 q.2
  have polar₁ : AnalyticOnNhd ℝ
      (fun p : ℝ × ℝ => branchHeight X z₀ ν (ψ (branchPolar p.1 p.2)) / σ) (TI.polarStrip r) :=
    fun p hp => (Hpolar p hp).div_const
  have polar₂ : AnalyticOnNhd ℝ
      (fun p : ℝ × ℝ => branchHeight X z₀ ν (ψ (ω * branchPolar p.1 p.2)) / σ) (TI.polarStrip r) := by
    intro p hp
    have hs : AnalyticAt ℝ (fun q : ℝ × ℝ => (q.1, q.2 + 2 * Real.pi / ((m:ℝ) + 1))) p :=
      analyticAt_fst.prod (analyticAt_snd.add analyticAt_const)
    have hmem : (p.1, p.2 + 2 * Real.pi / ((m:ℝ) + 1)) ∈ TI.polarStrip r := hp
    have h := ((Hpolar _ hmem).comp_of_eq hs rfl).div_const (c := σ)
    have e : (fun p : ℝ × ℝ => branchHeight X z₀ ν (ψ (ω * branchPolar p.1 p.2)) / σ) =
        fun q : ℝ × ℝ => ((fun q : ℝ × ℝ => branchHeight X z₀ ν (ψ (branchPolar q.1 q.2))) ∘
          (fun q : ℝ × ℝ => (q.1, q.2 + 2 * Real.pi / ((m:ℝ) + 1)))) q / σ := by
      funext q
      simp only [Function.comp_apply, rot]
    rw [e]
    exact h
  set F : ℝ × ℝ → ℝ := fun p => branchHeight X z₀ ν (ψ (branchPolar p.1 p.2)) / σ -
    branchHeight X z₀ ν (ψ (ω * branchPolar p.1 p.2)) / σ with hF
  have polarF : AnalyticOnNhd ℝ F (TI.polarStrip r) := fun p hp => (polar₁ p hp).sub (polar₂ p hp)
  have periodicF : ∀ p : ℝ × ℝ, F (p.1, p.2 + 2 * Real.pi) = F p := by
    intro p
    show branchHeight X z₀ ν (ψ (branchPolar p.1 (p.2 + 2 * Real.pi))) / σ -
        branchHeight X z₀ ν (ψ (ω * branchPolar p.1 (p.2 + 2 * Real.pi))) / σ =
      branchHeight X z₀ ν (ψ (branchPolar p.1 p.2)) / σ -
        branchHeight X z₀ ν (ψ (ω * branchPolar p.1 p.2)) / σ
    rw [branchPolar_periodic]
  -- the height has order `m + 2`
  obtain ⟨C₀, C₀0, ρh, ρhpos, hbound⟩ := branch_root_height_bound harmonic anΨ fac ψnear
  set ρ₁ := min ρh r with hρ₁
  have ρ₁pos : 0 < ρ₁ := lt_min ρhpos rpos
  have sheetBound : ∀ l : ℂ, ‖l‖ < ρ₁ →
      |branchHeight X z₀ ν (ψ l) / σ| ≤ C₀ / σ * ‖l‖ ^ (m + 2) := by
    intro l hl
    have hb := hbound l (lt_of_lt_of_le hl (min_le_left _ _))
      (lt_of_lt_of_le hl (min_le_right _ _)).le
    calc |branchHeight X z₀ ν (ψ l) / σ| = |branchHeight X z₀ ν (ψ l)| * σ⁻¹ := by
          rw [abs_div, abs_of_pos σpos, div_eq_mul_inv]
      _ ≤ C₀ * ‖l‖ ^ (m + 2) * σ⁻¹ := mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr σpos.le)
      _ = C₀ / σ * ‖l‖ ^ (m + 2) := by ring
  have bound₁ : ∀ R Θ, 0 < R → R < ρ₁ →
      |branchHeight X z₀ ν (ψ (branchPolar R Θ)) / σ| ≤ C₀ / σ * R ^ (m + 2) := by
    intro R Θ hR hRρ
    have nl : ‖branchPolar R Θ‖ = R := branchPolar_norm hR.le Θ
    have h := sheetBound (branchPolar R Θ) (by rw [nl]; exact hRρ)
    rwa [nl] at h
  have bound₂ : ∀ R Θ, 0 < R → R < ρ₁ →
      |branchHeight X z₀ ν (ψ (ω * branchPolar R Θ)) / σ| ≤ C₀ / σ * R ^ (m + 2) := by
    intro R Θ hR hRρ
    have nl : ‖ω * branchPolar R Θ‖ = R := by
      rw [norm_mul, ωnorm, one_mul, branchPolar_norm hR.le Θ]
    have h := sheetBound (ω * branchPolar R Θ) (by rw [nl]; exact hRρ)
    rwa [nl] at h
  have boundF : ∀ R Θ, 0 < R → R < ρ₁ → |F (R, Θ)| ≤ 2 * (C₀ / σ) * R ^ (m + 2) := by
    intro R Θ hR hRρ
    have b1 := abs_le.mp (bound₁ R Θ hR hRρ)
    have b2 := abs_le.mp (bound₂ R Θ hR hRρ)
    show |branchHeight X z₀ ν (ψ (branchPolar R Θ)) / σ -
      branchHeight X z₀ ν (ψ (ω * branchPolar R Θ)) / σ| ≤ 2 * (C₀ / σ) * R ^ (m + 2)
    rw [abs_le]
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  have vanish₁ := radial_jets_vanish_of_bound rpos polar₁ ρ₁pos bound₁
  have vanish₂ := radial_jets_vanish_of_bound rpos polar₂ ρ₁pos bound₂
  have vanishF := radial_jets_vanish_of_bound rpos polarF ρ₁pos boundF
  rcases polar_analytic_dichotomy polarF with zero | ⟨N, vanishN, Θ₀, hΘ₀⟩
  · -- the fully false case
    left
    intro l hl
    have hl' : ‖l‖ < r := by rwa [mem_ball, dist_zero_right] at hl
    have hpolar : branchPolar ‖l‖ (arg l) = l := Complex.norm_mul_exp_arg_mul_I l
    have hz := zero (‖l‖, arg l) (by
      show |‖l‖| < r
      rw [abs_of_nonneg (norm_nonneg l)]
      exact hl')
    have heq : branchHeight X z₀ ν (ψ l) = branchHeight X z₀ ν (ψ (ω * l)) := by
      have h : branchHeight X z₀ ν (ψ (branchPolar ‖l‖ (arg l))) / σ -
          branchHeight X z₀ ν (ψ (ω * branchPolar ‖l‖ (arg l))) / σ = 0 := hz
      rw [hpolar, sub_eq_zero] at h
      exact (div_left_inj' σpos.ne').mp h
    have hl₀ : l ∈ closedBall (0:ℂ) r := ball_subset_closedBall hl
    have hωl : ω * l ∈ closedBall (0:ℂ) r := ball_subset_closedBall (ωball l hl)
    have h1 : ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X (ψ (ω * l)) - X z₀) =
        ((m:ℝ)+1) • nullFrameProjection (Ψ z₀) (X (ψ l) - X z₀) := by
      rw [projection _ hωl, projection _ hl₀, mul_pow ω l (m + 1), ωpow, one_mul]
    have hπ : nullFrameProjection (Ψ z₀) (X (ψ (ω * l)) - X (ψ l)) = 0 := by
      have hm' : ((m:ℝ)+1) ≠ 0 := by positivity
      have h2 := (smul_right_inj hm').mp h1
      rw [show X (ψ (ω * l)) - X (ψ l) = (X (ψ (ω * l)) - X z₀) - (X (ψ l) - X z₀) by abel,
        map_sub, h2, sub_self]
    have hνeq : ∑ j, ν j * (X (ψ (ω * l)) - X (ψ l)) j = 0 := by
      have h : branchHeight X z₀ ν (ψ (ω * l)) - branchHeight X z₀ ν (ψ l) =
          ∑ j, ν j * (X (ψ (ω * l)) - X (ψ l)) j := by
        simp only [branchHeight, Pi.sub_apply]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [← h, heq, sub_self]
    exact sub_eq_zero.mp (nullFrame_injective nullΨ Ψ0 hπ hνeq)
  · -- the Osserman case
    right
    have Nm : m + 2 ≤ N := by
      by_contra hlt
      push Not at hlt
      exact hΘ₀ (vanishF N hlt Θ₀)
    have N2 : 2 ≤ N := by omega
    -- the separation estimate, on a disk where the sheets are conformal
    obtain ⟨ρc, ρcpos, hconf⟩ := Metric.eventually_nhds_iff.mp conformal
    set ρ := min r (ρc / 2) with hρ
    have ρpos : 0 < ρ := lt_min rpos (by positivity)
    have ρr : ρ ≤ r := min_le_left _ _
    have ρc2 : ρ ≤ ρc / 2 := min_le_right _ _
    have c₀pos : 0 < nullFrameScale (Ψ z₀) / ((m:ℝ) + 1) := by positivity
    have conf : ∀ l ∈ ball (0:ℂ) ρ, ConformalCoordinateDerivatives X (ψ l) := by
      intro l hl
      apply hconf
      have hl' : ‖l‖ < ρ := by rwa [mem_ball, dist_zero_right] at hl
      rw [dist_eq_norm]
      calc ‖ψ l - z₀‖ ≤ 2 * ‖l‖ :=
            ψnear l (closedBall_subset_closedBall ρr (ball_subset_closedBall hl))
        _ < ρc := by linarith
    have minimal : ∀ l₀ ∈ ball (0:ℂ) ρ, l₀ ≠ 0 →
        MinimalGraphEquation ((fun l => branchHeight X z₀ ν (ψ l) / σ) ∘
            rootLocalInverse m l₀ (((nullFrameScale (Ψ z₀) / ((m:ℝ) + 1) : ℝ) : ℂ) * l₀ ^ (m + 1)))
          (((nullFrameScale (Ψ z₀) / ((m:ℝ) + 1) : ℝ) : ℂ) * l₀ ^ (m + 1)) ∧
        MinimalGraphEquation ((fun l => branchHeight X z₀ ν (ψ (ω * l)) / σ) ∘
            rootLocalInverse m l₀ (((nullFrameScale (Ψ z₀) / ((m:ℝ) + 1) : ℝ) : ℂ) * l₀ ^ (m + 1)))
          (((nullFrameScale (Ψ z₀) / ((m:ℝ) + 1) : ℝ) : ℂ) * l₀ ^ (m + 1)) := by
      intro l₀ hl₀ hne
      have hωl₀ : ω * l₀ ∈ ball (0:ℂ) ρ := by
        rw [mem_ball, dist_zero_right, norm_mul, ωnorm, one_mul]
        rwa [mem_ball, dist_zero_right] at hl₀
      exact sheets_minimal_graph nullΨ Ψ0 projection ψan harmonicψ ωpow ωnorm
        (ball_subset_ball ρr hl₀) hne (conf l₀ hl₀) (conf _ hωl₀)
    obtain ⟨K, K0, R₂, R₂pos, lapBound⟩ := branch_sheet_laplacian_power_bound (n := m + 2)
      c₀pos ρpos le_rfl N2
      (fun l hl h0 => an₁ l (ball_subset_ball ρr hl) h0)
      (fun l hl h0 => an₂ l (ball_subset_ball ρr hl) h0)
      (fun p hp => polar₁ p (show |p.1| < r from lt_of_lt_of_le (show |p.1| < ρ from hp) ρr))
      (fun p hp => polar₂ p (show |p.1| < r from lt_of_lt_of_le (show |p.1| < ρ from hp) ρr))
      vanish₁ vanish₂ vanishN minimal
    -- the polar Laplacian of the difference
    set D : ℂ → ℝ := fun l => branchHeight X z₀ ν (ψ l) / σ -
      branchHeight X z₀ ν (ψ (ω * l)) / σ with hD
    have anD : ∀ l ∈ ball (0:ℂ) r, l ≠ 0 → AnalyticAt ℝ D l :=
      fun l hl h0 => (an₁ l hl h0).sub (an₂ l hl h0)
    have R₃pos : 0 < min (min R₂ 1) r := lt_min (lt_min R₂pos one_pos) rpos
    have laplacian : ∀ R ∈ Ioo 0 (min (min R₂ 1) r), ∀ Θ : ℝ,
        |R ^ 2 * TI.radialPartial (TI.radialPartial F) (R, Θ) + R * TI.radialPartial F (R, Θ) +
          TI.angularPartial (TI.angularPartial F) (R, Θ)| ≤ K * R ^ (N + 1) := by
      intro R hR Θ
      have Rpos : 0 < R := hR.1
      have hR₂ : R < R₂ := lt_of_lt_of_le hR.2 ((min_le_left _ _).trans (min_le_left _ _))
      have hR1 : R < 1 := lt_of_lt_of_le hR.2 ((min_le_left _ _).trans (min_le_right _ _))
      have hRr : R < r := lt_of_lt_of_le hR.2 (min_le_right _ _)
      have nl : ‖branchPolar R Θ‖ = R := branchPolar_norm hR.1.le Θ
      have hball : branchPolar R Θ ∈ ball (0:ℂ) r := by
        rw [mem_ball, dist_zero_right, nl]
        exact hRr
      have hne : branchPolar R Θ ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at nl
        exact hR.1.ne' nl.symm
      have lap := polar_laplacian (anD _ hball hne)
      have hDF : (fun q : ℝ × ℝ => D (branchPolar q.1 q.2)) = F := rfl
      rw [hDF] at lap
      rw [← lap, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ R ^ 2)]
      have hb := lapBound R ⟨hR.1, hR₂⟩ Θ
      calc R ^ 2 * |fderiv ℝ (fderiv ℝ D) (branchPolar R Θ) 1 1 +
            fderiv ℝ (fderiv ℝ D) (branchPolar R Θ) I I| ≤ R ^ 2 * (K * R ^ N) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = K * R ^ (N + 1) * R := by ring
        _ ≤ K * R ^ (N + 1) * 1 := mul_le_mul_of_nonneg_left hR1.le (by positivity)
        _ = K * R ^ (N + 1) := by ring
    -- the leading coefficient is a nonzero harmonic mode
    obtain ⟨c', c'0, profile⟩ := polar_leading_profile_mode rpos polarF periodicF N2 vanishN
      ⟨Θ₀, hΘ₀⟩ R₃pos laplacian
    obtain ⟨R₁, R₁pos, R₁r, K', K'0, Q, Q', expansion, boundQ, derivQ, jointQ⟩ :=
      polar_leading_expansion rpos polarF periodicF vanishN profile
    -- undo the normalisation by `σ`
    have σ0 : (σ : ℂ) ≠ 0 := by exact_mod_cast σpos.ne'
    have polarExp : ∀ t ∈ Ioo 0 R₁, ∀ φ : ℝ,
        branchHeight X z₀ ν (ψ (branchPolar t φ)) - branchHeight X z₀ ν (ψ (ω * branchPolar t φ)) =
          t ^ N * ((((σ : ℂ) * c') * exp ((N : ℂ) * φ * I)).re + t * (σ * Q t φ)) := by
      intro t ht φ
      have e := expansion t ht φ
      have hFt : F (t, φ) = (branchHeight X z₀ ν (ψ (branchPolar t φ)) -
          branchHeight X z₀ ν (ψ (ω * branchPolar t φ))) / σ := by
        show branchHeight X z₀ ν (ψ (branchPolar t φ)) / σ -
          branchHeight X z₀ ν (ψ (ω * branchPolar t φ)) / σ = _
        rw [sub_div]
      rw [hFt, div_eq_iff σpos.ne'] at e
      rw [e, mul_assoc (σ : ℂ), Complex.re_ofReal_mul]
      ring
    have boundQ' : ∀ t ∈ Ioo 0 R₁, ∀ φ : ℝ, |σ * Q t φ| ≤ σ * K' := by
      intro t ht φ
      rw [abs_mul, abs_of_pos σpos]
      exact mul_le_mul_of_nonneg_left (boundQ t ht φ) σpos.le
    have derivQ' : ∀ t ∈ Ioo 0 R₁, ∀ φ : ℝ,
        HasDerivAt (fun φ => σ * Q t φ) (σ * Q' t φ) φ ∧ |σ * Q' t φ| ≤ σ * K' := by
      intro t ht φ
      refine ⟨(derivQ t ht φ).1.const_mul σ, ?_⟩
      rw [abs_mul, abs_of_pos σpos]
      exact mul_le_mul_of_nonneg_left (derivQ t ht φ).2 σpos.le
    have jointQ' : ContinuousOn (fun p : ℝ × ℝ => σ * Q p.1 p.2) (Ioo 0 R₁ ×ˢ univ) :=
      continuousOn_const.mul jointQ
    exact tube_arc_tame_polar_expansion Ψ0 nullΨ ωpow ω1 ωnorm ψ0 ψcont ψinj ψnear
      ψderiv ψsmooth Xsmooth projection rρ ζ0 ζinj ζapprox ζψ (n := N) (by omega)
      (mul_ne_zero σ0 c'0) R₁pos R₁r
      (mul_nonneg σpos.le K'0) (Q := fun t φ => σ * Q t φ) (Q' := fun t φ => σ * Q' t φ)
      polarExp boundQ' derivQ' jointQ'

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.TI.nullFrameNormal_dot_null
#print axioms TwoAxisHelicoid.TI.branch_height_order_bound
#print axioms TwoAxisHelicoid.TI.branch_root_height_bound
#print axioms TwoAxisHelicoid.branch_polar_height_analytic_tame
#print axioms TwoAxisHelicoid.osserman_branch_dichotomy_tame
