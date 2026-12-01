import TwoAxisHelicoid.TubeBranchPolarSplit

/-!
# Polar analyticity at a branch point, II: Lemma D_ω

Branch-point-study §3, Lemma 3.1 (B1). Let `ψ` be the inverse root coordinate and `h` the height.
`H̄(R, Θ) = h(ψ(R e^{iΘ}))` is real-analytic on the whole strip `|R| < r`, including across `R = 0`.

* Away from `R = 0`: `ζ` is analytic away from `z₀`, so its continuous local inverse `ψ` is analytic
  (`analyticAt_of_local_left_inverse`).
* Near `(0, Θ₀)`: `ζ(z₀ + r e^{iθ}) = branchPolar (P(r, θ))` with the polar root map
  `P(r, θ) = (r |G|^{1/(m+1)}, θ + arg G/(m+1))`. `P` is analytic, and `P(0, θ) = (0, θ)` because
  `G(0, ·) ≡ 1`. Its derivative at `(0, Θ₀)` is `[[1, 0], [c, 1]]`. So `P` has an analytic local
  inverse `Q` there, and `ψ(R e^{iΘ}) = z₀ + branchPolar (Q(R, Θ))` (injectivity of `ζ`). Hence
  `H̄ = h ∘ (z₀ + branchPolar ∘ Q)` near `(0, Θ₀)`.

No uniform strip inverse is needed: analyticity is local, and the strip radius is the radius of the
root data.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology InnerProductSpace
open scoped Topology NNReal ComplexConjugate

/-- The polar root map `(r, θ) ↦ (r |G|^{1/(m+1)}, θ + arg G/(m+1))`. -/
def branchPolarRoot (G : ℝ × ℝ → ℂ) (m : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * Real.exp ((((m:ℂ)+1)⁻¹ * log (G p)).re), p.2 + (((m:ℂ)+1)⁻¹ * log (G p)).im)

theorem branchPolarRoot_polar (G : ℝ × ℝ → ℂ) (m : ℕ) (p : ℝ × ℝ) :
    branchPolar (branchPolarRoot G m p).1 (branchPolarRoot G m p).2 =
      branchPolar p.1 p.2 * exp (((m:ℂ)+1)⁻¹ * log (G p)) := by
  set L := ((m:ℂ)+1)⁻¹ * log (G p) with hL
  have expL : exp L = (Real.exp L.re : ℂ) * exp ((L.im : ℂ) * I) := by
    conv_lhs => rw [← Complex.re_add_im L]
    rw [Complex.exp_add, Complex.ofReal_exp]
  simp only [branchPolarRoot, branchPolar, ← hL, expL]
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

theorem branchPolarRoot_axis {G : ℝ × ℝ → ℂ} (m : ℕ) (one : ∀ θ, G (0, θ) = 1) (θ : ℝ) :
    branchPolarRoot G m (0, θ) = (0, θ) := by
  simp [branchPolarRoot, one]

theorem branchPolarRoot_first_eq_zero {G : ℝ × ℝ → ℂ} {m : ℕ} {q : ℝ × ℝ}
    (zero : (branchPolarRoot G m q).1 = 0) : q.1 = 0 := by
  have h := zero
  simp only [branchPolarRoot] at h
  rcases mul_eq_zero.mp h with h0 | h0
  · exact h0
  · exact absurd h0 (Real.exp_pos _).ne'

/-- The root coordinate in polar form, for both signs of `r`. -/
theorem branchRootCoordinate_polar {F : ℂ → ℂ} {z₀ : ℂ} {m : ℕ} {Ah Bh : ℂ → ℂ} {r θ : ℝ}
    (hr : r ≠ 0)
    (split : F (z₀ + branchPolar r θ) = branchPolar r θ ^ (m + 1) * Ah (z₀ + branchPolar r θ) +
        conj (branchPolar r θ ^ (m + 2) * Bh (z₀ + branchPolar r θ))) :
    branchRootCoordinate F z₀ m (z₀ + branchPolar r θ) =
      branchPolar r θ * exp (((m:ℂ)+1)⁻¹ * log (branchPolarRatio Ah Bh z₀ m (r, θ))) := by
  have ne : branchPolar r θ ≠ 0 := by
    intro h0
    have := branchPolar_norm_abs r θ
    rw [h0, norm_zero] at this
    exact hr (abs_eq_zero.mp this.symm)
  have pne : branchPolar r θ ^ (m + 1) ≠ 0 := pow_ne_zero _ ne
  have value : F (z₀ + branchPolar r θ) =
      branchPolar r θ ^ (m + 1) * branchPolarRatio Ah Bh z₀ m (r, θ) := by
    rw [split, branchPolarRatio_eq]
  have inner : 1 + (branchPolar r θ ^ (m + 1) * branchPolarRatio Ah Bh z₀ m (r, θ) -
      branchPolar r θ ^ (m + 1)) * (branchPolar r θ ^ (m + 1))⁻¹ =
        branchPolarRatio Ah Bh z₀ m (r, θ) := by
    field_simp
    ring
  unfold branchRootCoordinate branchRootError
  rw [add_sub_cancel_left, value, inner]

/-- **The root coordinate is analytic away from the branch point.** -/
theorem branchRootCoordinate_analyticAt {F : ℂ → ℂ} {z₀ z : ℂ} {m : ℕ} (hz : z ≠ z₀)
    (analytic : AnalyticAt ℝ F z) (slit : 1 + branchRootError F z₀ m z ∈ slitPlane) :
    AnalyticAt ℝ (branchRootCoordinate F z₀ m) z := by
  have hp : AnalyticAt ℝ (fun w : ℂ => (w - z₀) ^ (m + 1)) z :=
    (analyticAt_id.sub analyticAt_const).pow (m + 1)
  have hne : (z - z₀) ^ (m + 1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
  have herr : AnalyticAt ℝ (branchRootError F z₀ m) z :=
    (analytic.sub hp).mul (hp.inv hne)
  have hlog : AnalyticAt ℝ (fun w => log (1 + branchRootError F z₀ m w)) z :=
    ((analyticAt_clog slit).restrictScalars (𝕜 := ℝ)).comp_of_eq
      (f := fun w => 1 + branchRootError F z₀ m w) (analyticAt_const.add herr) rfl
  exact (analyticAt_id.sub analyticAt_const).mul
    ((analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp (analyticAt_const.mul hlog))

theorem branchPolarRoot_analyticAt {G : ℝ × ℝ → ℂ} {q : ℝ × ℝ} (m : ℕ) (anG : AnalyticAt ℝ G q)
    (slit : G q ∈ slitPlane) : AnalyticAt ℝ (branchPolarRoot G m) q := by
  have hL : AnalyticAt ℝ (fun p => ((m:ℂ)+1)⁻¹ * log (G p)) q :=
    analyticAt_const.mul (((analyticAt_clog slit).restrictScalars (𝕜 := ℝ)).comp anG)
  have hre : AnalyticAt ℝ (fun p => (((m:ℂ)+1)⁻¹ * log (G p)).re) q :=
    (reCLM.analyticAt _).comp hL
  have him : AnalyticAt ℝ (fun p => (((m:ℂ)+1)⁻¹ * log (G p)).im) q :=
    (imCLM.analyticAt _).comp hL
  have first : AnalyticAt ℝ (fun p : ℝ × ℝ => p.1 * Real.exp ((((m:ℂ)+1)⁻¹ * log (G p)).re)) q :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt q).mul (analyticAt_rexp.comp hre)
  have second : AnalyticAt ℝ (fun p : ℝ × ℝ => p.2 + (((m:ℂ)+1)⁻¹ * log (G p)).im) q :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt q).add him
  exact first.prod second

/-- **The polar root map has invertible derivative on the axis.** -/
theorem branchPolarRoot_fderiv_injective {G : ℝ × ℝ → ℂ} {θ₀ : ℝ} (m : ℕ)
    (anG : AnalyticAt ℝ G (0, θ₀)) (one : ∀ θ, G (0, θ) = 1) :
    Function.Injective (fderiv ℝ (branchPolarRoot G m) (0, θ₀)) := by
  have slit : G (0, θ₀) ∈ slitPlane := by
    rw [one]
    exact one_mem_slitPlane
  have anP := branchPolarRoot_analyticAt m anG slit
  have hP : HasFDerivAt (branchPolarRoot G m) (fderiv ℝ (branchPolarRoot G m) (0, θ₀)) (0, θ₀) :=
    anP.differentiableAt.hasFDerivAt
  set D := fderiv ℝ (branchPolarRoot G m) (0, θ₀) with hD
  -- the angular direction
  have angular : D (0, 1) = (0, 1) := by
    have line : HasDerivAt (fun θ : ℝ => ((0 : ℝ), θ)) ((0 : ℝ), (1 : ℝ)) θ₀ :=
      (hasDerivAt_const θ₀ (0 : ℝ)).prodMk (hasDerivAt_id θ₀)
    have viaP : HasDerivAt (fun θ : ℝ => branchPolarRoot G m (0, θ)) (D (0, 1)) θ₀ :=
      hP.comp_hasDerivAt θ₀ line
    have direct : HasDerivAt (fun θ : ℝ => branchPolarRoot G m (0, θ)) ((0 : ℝ), (1 : ℝ)) θ₀ := by
      have e : (fun θ : ℝ => branchPolarRoot G m (0, θ)) = fun θ => ((0 : ℝ), θ) :=
        funext (branchPolarRoot_axis m one)
      rw [e]
      exact line
    exact viaP.unique direct
  -- the radial direction
  have radial : (D (1, 0)).1 = 1 := by
    have line : HasDerivAt (fun r : ℝ => (r, θ₀)) ((1 : ℝ), (0 : ℝ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) θ₀)
    have viaP : HasDerivAt (fun r : ℝ => branchPolarRoot G m (r, θ₀)) (D (1, 0)) 0 :=
      hP.comp_hasDerivAt_of_eq (0 : ℝ) line rfl
    have viaFst : HasDerivAt (fun r : ℝ => (branchPolarRoot G m (r, θ₀)).1) (D (1, 0)).1 0 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) viaP
    have hL : AnalyticAt ℝ (fun p => ((m:ℂ)+1)⁻¹ * log (G p)) (0, θ₀) :=
      analyticAt_const.mul (((analyticAt_clog slit).restrictScalars (𝕜 := ℝ)).comp anG)
    have hexp : AnalyticAt ℝ (fun p : ℝ × ℝ => Real.exp ((((m:ℂ)+1)⁻¹ * log (G p)).re)) (0, θ₀) :=
      analyticAt_rexp.comp ((reCLM.analyticAt _).comp hL)
    have lineAn : AnalyticAt ℝ (fun r : ℝ => (r, θ₀)) 0 :=
      analyticAt_id.prod analyticAt_const
    have expPart : DifferentiableAt ℝ
        (fun r : ℝ => Real.exp ((((m:ℂ)+1)⁻¹ * log (G (r, θ₀))).re)) 0 :=
      (hexp.comp_of_eq lineAn rfl).differentiableAt
    have direct : HasDerivAt (fun r : ℝ => (branchPolarRoot G m (r, θ₀)).1) 1 0 := by
      have prod := (hasDerivAt_id (0:ℝ)).fun_mul expPart.hasDerivAt
      refine prod.congr_deriv ?_
      simp [one]
    exact viaFst.unique direct
  -- injectivity
  rw [injective_iff_map_eq_zero]
  intro v hv
  have decomp : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hDv : D v = v.1 • D (1, 0) + v.2 • D (0, 1) := by
    conv_lhs => rw [decomp]
    rw [map_add, map_smul, map_smul]
  rw [hDv, angular] at hv
  have h1 := congrArg Prod.fst hv
  have h2 := congrArg Prod.snd hv
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul, radial,
    Prod.fst_zero, Prod.snd_zero, mul_one, mul_zero, add_zero] at h1 h2
  rw [h1, zero_mul, zero_add] at h2
  exact Prod.ext h1 h2

/-- **Lemma D_ω (polar analyticity of the sheet height).** At any branch point, with the
inverse root coordinate `ψ`, the height `H̄(R, Θ) = h(ψ(R e^{iΘ}))` is real-analytic on the strip
`|R| < r`, including across `R = 0`. -/
theorem branch_polar_height_analytic {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ}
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
      (∀ l ∈ closedBall (0:ℂ) r, ∀ j, HarmonicAt (fun w => X w j) (ψ l)) ∧
      (∀ l ∈ ball (0:ℂ) r, l ≠ 0 → AnalyticAt ℝ ψ l) ∧
      AnalyticOnNhd ℝ (fun p : ℝ × ℝ =>
        branchHeight X z₀ (nullFrameNormal (Ψ z₀)) (ψ (branchPolar p.1 p.2)))
        {p : ℝ × ℝ | |p.1| < r} := by
  obtain ⟨r₀, ψ, Lψ, r₀pos, ψ0, ψcont, ψinj, ψnear, ψderiv, ψsmooth, Xsmooth, projection, ζψ,
    ρ, ρpos, injζ, ψball⟩ := branch_root_inverse_data harmonic anΨ Ψ0 nullΨ fac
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
  refine ⟨r, ψ, Lψ, rpos, ψ0, ψcont.mono closedSub, ψinj.mono closedSub,
    fun l hl => ψnear l (closedSub hl), fun l hl hl0 => ψderiv l (openSub hl) hl0,
    fun l hl hl0 => ψsmooth l (openSub hl) hl0, fun l hl => Xsmooth l (closedSub hl),
    fun l hl => projection l (closedSub hl), fun l hl => (hρ₁ (near l hl)).2.1, ψanalytic, ?_⟩
  intro p hp
  by_cases hp0 : p.1 = 0
  · have e : p = (0, p.2) := Prod.ext hp0 rfl
    rw [e]
    exact onAxis p.2
  · exact offAxis p hp hp0

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.branchPolarRoot_fderiv_injective
#print axioms TwoAxisHelicoid.branchRootCoordinate_analyticAt
#print axioms TwoAxisHelicoid.branch_polar_height_analytic
