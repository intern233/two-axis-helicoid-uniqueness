import TwoAxisHelicoid.HarmonicStrictDiskHull
import TwoAxisHelicoid.SimplyConnectedScalarSeparation
import TwoAxisHelicoid.SpacerWindingEta
import TwoAxisHelicoid.RegularCutHalfPlaneCharts

/-!
# Harmonic Nodal-Level Disjoint Branches on a Planar Topological Disk

Given a harmonic function `f : ℂ → ℝ` on `ball (0 : ℂ) 1`, a compact topological disk
`D ⊂ ball (0 : ℂ) 1` (`H : closedBall 0 1 ≃ₜ D` with `z.1 ∈ ball 0 1 ↔ (H z).1 ∈ interior D`
and `IsPreconnected Dᶜ`), and two distinct regular zero points `y_t, y_b ∈ interior D`
(`f y_t = 0 = f y_b`, `fderiv ℝ f y_t ≠ 0`, `fderiv ℝ f y_b ≠ 0`), constructs two **disjoint
compact connected** nodal branches `σ_t, σ_b ⊆ {z ∈ D | f z = 0}` from `y_t, y_b` to `frontier D`
satisfying CM I Consequence (C) (`cfix` §2.1):

* `cm1_slit_halfplane_loop_degree_neg_one` / `_pos_one`: circle degree `±1` for any `1`-periodic
  loop in `ℂ \ {0}` staying in `{Re ≤ 0}` on `[t₀, t₁]` and in `Complex.slitPlane` on `[t₁, t₀ + 1]`.
* `cm1_harmonic_lt_of_frontier_le` / `cm1_harmonic_gt_of_frontier_ge`: strong harmonic max/min
  principle on any precompact open subset `W` with `closure W ⊆ ball 0 1`.
* `cm1_harmonic_branches_disjoint`: no nodal cycle — removing a conformal regular chart box `B_x`
  around `x ∈ interior D`, `Disjoint C_x⁺ C_x⁻` (proved via the Möbius quotient
  `(L_C - q_ε⁺) / (L_C - q_ε⁻)` of degree `+1` vs `0 - 0 = 0`).
* `cm1_harmonic_branch_hits_frontier`: no dead-end nodal branch — both endpoint components `C_x±`
  meet `frontier D` (proved via `G(z) = f_ext(z) + i (infDist z Wᶜ - infDist z W)`).
* `cm1_harmonic_disjoint_nodal_branches`: builds disjoint compact connected `σ_t, σ_b ⊆ Z` from
  `y_t, y_b` to `frontier D`, automatically avoiding opposite initial half-arcs and each other's
  connected nodal arcs through `y_t, y_b`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-! ## 1. Slit-halfplane circle degree and quotient degree helpers -/

/-- For nonzero `a, b : ℂ`, `planeOrientationDirection (a / b)` equals the difference of their
directions on `OrientationCircle`. -/
theorem cm1_direction_div {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    planeOrientationDirection (a / b) =
      planeOrientationDirection a - planeOrientationDirection b := by
  have hab : a / b ≠ 0 := div_ne_zero ha hb
  apply orientationCircleHomeomorph.injective
  apply Subtype.ext
  change orientationRay (planeOrientationDirection (a / b)) =
    orientationRay (planeOrientationDirection a - planeOrientationDirection b)
  rw [sub_eq_add_neg, orientationRay_add, orientationRay_neg, orientationRay_direction hab,
    orientationRay_direction ha, orientationRay_direction hb]
  have hnb : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hsq : b * (starRingEnd ℂ) b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hconj_b : (starRingEnd ℂ) (‖b‖⁻¹ • b) = (‖b‖ : ℂ) * b⁻¹ := by
    rw [Complex.real_smul, map_mul, Complex.conj_ofReal]
    have h1 : (starRingEnd ℂ) b = ((‖b‖ ^ 2 : ℝ) : ℂ) * b⁻¹ := by
      rw [← hsq, mul_assoc, mul_comm ((starRingEnd ℂ) b), ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
    rw [h1]; push_cast; field_simp [hnb]
  rw [norm_div, Complex.real_smul, Complex.real_smul, hconj_b]
  have hreal : (((‖a‖ / ‖b‖)⁻¹ : ℝ) : ℂ) = ((‖a‖⁻¹ : ℝ) : ℂ) * (‖b‖ : ℂ) := by
    push_cast [inv_div]; field_simp [hna, hnb]
  rw [hreal, div_eq_mul_inv]
  ring

/-- `planeOrientationDirection (star z) = - planeOrientationDirection z` for `z ≠ 0`. -/
theorem cm1_direction_conj {z : ℂ} (hz : z ≠ 0) :
    planeOrientationDirection ((starRingEnd ℂ) z) = -planeOrientationDirection z := by
  have hzc : (starRingEnd ℂ) z ≠ 0 := (map_ne_zero _).mpr hz
  apply orientationCircleHomeomorph.injective
  apply Subtype.ext
  change orientationRay (planeOrientationDirection ((starRingEnd ℂ) z)) =
    orientationRay (-planeOrientationDirection z)
  rw [orientationRay_neg, orientationRay_direction hzc, orientationRay_direction hz,
    Complex.norm_conj, Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]

/-- **Quotient degree rule**: `deg (dir ∘ (f / g)) = deg (dir ∘ f) - deg (dir ∘ g)`. -/
theorem cm1_direction_div_degree {f g : OrientationCircle → ℂ} {n m : ℤ}
    (hf0 : ∀ a, f a ≠ 0) (hg0 : ∀ a, g a ≠ 0)
    (hf : HasOrientationCircleDegree (fun a => planeOrientationDirection (f a)) n)
    (hg : HasOrientationCircleDegree (fun a => planeOrientationDirection (g a)) m) :
    HasOrientationCircleDegree (fun a => planeOrientationDirection (f a / g a)) (n - m) := by
  have hsub := hf.sub hg
  refine Eq.mp (congrArg (fun φ => HasOrientationCircleDegree φ (n - m)) ?_) hsub
  funext a
  exact (cm1_direction_div (hf0 a) (hg0 a)).symm

/-- A loop staying strictly in the open lower half-plane `{Im < 0}` has degree `0`. -/
theorem cm1_degree_zero_of_im_neg {γ : OrientationCircle → ℂ} (hcont : Continuous γ)
    (him : ∀ a, (γ a).im < 0) :
    HasOrientationCircleDegree (fun a => planeOrientationDirection (γ a)) 0 := by
  let K : ℝ × OrientationCircle → ℂ := fun p =>
    (1 - orientationBlend p.1) • γ p.2 + orientationBlend p.1 • (-I)
  have hKcont : Continuous K :=
    ((continuous_const.sub (orientationBlend_continuous.comp continuous_fst)).smul
      (hcont.comp continuous_snd)).add
      ((orientationBlend_continuous.comp continuous_fst).smul continuous_const)
  have hKne : ∀ p : ℝ × OrientationCircle, K p ≠ 0 := fun p h0 => by
    have h1 := congrArg Complex.im h0
    simp only [K, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.neg_im, Complex.I_im, zero_mul, add_zero, Complex.zero_im] at h1
    have h01 := orientationBlend_mem p.1
    have hγ := him p.2
    rcases eq_or_lt_of_le h01.1 with hb0 | hbpos
    · rw [← hb0] at h1; linarith
    · have hle : (1 - orientationBlend p.1) * (γ p.2).im ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith [h01.2]) hγ.le
      linarith
  have hKdir : Continuous (fun p => planeOrientationDirection (K p)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (planeOrientationDirection_continuousAt (hKne p)).comp hKcont.continuousAt
  have hdeg1 : HasOrientationCircleDegree (fun a => planeOrientationDirection (K (1, a))) 0 := by
    have hEq : (fun a => planeOrientationDirection (K (1, a))) =
        fun _ => planeOrientationDirection (-I) := by
      funext a; simp [K, orientationBlend_one]
    rw [hEq]
    exact orientationCircle_degree_const _
  have hdeg0 := hdeg1.family (t := 0) hKdir
  have hEq0 : (fun a => planeOrientationDirection (K (0, a))) =
      fun a => planeOrientationDirection (γ a) := by
    funext a; simp [K, orientationBlend_zero]
  rwa [hEq0] at hdeg0

/-- A loop staying strictly in `{Re < 0}` has degree `0`. -/
theorem cm1_degree_zero_of_re_neg {γ : OrientationCircle → ℂ} (hcont : Continuous γ)
    (hre : ∀ a, (γ a).re < 0) :
    HasOrientationCircleDegree (fun a => planeOrientationDirection (γ a)) 0 := by
  have him : ∀ a, (I * γ a).im < 0 := fun a => by simpa [Complex.mul_im] using hre a
  have hdegI := cm1_degree_zero_of_im_neg (continuous_const.mul hcont) him
  have hdegC : HasOrientationCircleDegree (fun _ : OrientationCircle => planeOrientationDirection I) 0 :=
    orientationCircle_degree_const _
  have hdiv := cm1_direction_div_degree (fun a => mul_ne_zero I_ne_zero fun h0 => by
      have := hre a; rw [h0] at this; simp at this)
    (fun _ => I_ne_zero) hdegI hdegC
  simpa only [mul_div_cancel_left₀ _ I_ne_zero, sub_self] using hdiv

/-- **Loop-level slit-halfplane degree `-1` theorem.** -/
theorem cm1_slit_halfplane_loop_degree_neg_one {γ : ℝ → ℂ} (hcont : Continuous γ)
    (hper : ∀ t : ℝ, γ (t + 1) = γ t) {t₀ t₁ : ℝ} (h01 : t₀ < t₁) (h10 : t₁ < t₀ + 1)
    (hleft : ∀ t ∈ Icc t₀ t₁, (γ t).re ≤ 0 ∧ γ t ≠ 0)
    (hslit : ∀ t ∈ Icc t₁ (t₀ + 1), γ t ∈ Complex.slitPlane)
    (hup : 0 < (γ t₁).im) (hdown : (γ t₀).im < 0) :
    ∀ g : OrientationCircle → ℂ, (∀ t : ℝ, g (t : OrientationCircle) = γ t) →
      HasOrientationCircleDegree (fun a => planeOrientationDirection (g a)) (-1) := by
  intro g hg
  have hMne : ∀ t ∈ Icc t₁ (t₀ + 1), γ t ≠ 0 := fun t ht =>
    Complex.slitPlane_ne_zero (hslit t ht)
  let f : ℝ → ℝ := fun t =>
    if t ≤ t₁ then (Complex.arg (-(γ t)) + Real.pi) / (2 * Real.pi)
    else Complex.arg (γ t) / (2 * Real.pi)
  have hfL : ∀ t ∈ Icc t₀ t₁, f t = (Complex.arg (-(γ t)) + Real.pi) / (2 * Real.pi) :=
    fun t ht => by simp [f, ht.2]
  have hfR : ∀ t ∈ Icc t₁ (t₀ + 1), f t = Complex.arg (γ t) / (2 * Real.pi) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | hlt
    · simp only [f, le_refl, ↓reduceIte]
      rw [spacer_arg_neg_add_pi_of_im_pos hup]
    · simp only [f, not_le.mpr hlt, ↓reduceIte]
  have hfContL : ContinuousOn f (Icc t₀ t₁) := by
    refine ContinuousOn.congr (f := fun t => (Complex.arg (-(γ t)) + Real.pi) / (2 * Real.pi)) ?_ hfL
    have harg : ContinuousOn (fun t => Complex.arg (-(γ t))) (Icc t₀ t₁) := fun t ht =>
      (Complex.continuousAt_arg (spacer_neg_mem_slitPlane_of_re_nonpos (hleft t ht).1
        (hleft t ht).2)).comp_continuousWithinAt (f := fun s => -(γ s)) hcont.neg.continuousWithinAt
    exact (harg.add continuousOn_const).div_const (2 * Real.pi)
  have hfContR : ContinuousOn f (Icc t₁ (t₀ + 1)) := by
    refine ContinuousOn.congr (f := fun t => Complex.arg (γ t) / (2 * Real.pi)) ?_ hfR
    have harg : ContinuousOn (fun t => Complex.arg (γ t)) (Icc t₁ (t₀ + 1)) := fun t ht =>
      (Complex.continuousAt_arg (hslit t ht)).comp_continuousWithinAt hcont.continuousWithinAt
    exact harg.div_const (2 * Real.pi)
  have hfCont : ContinuousOn f (Icc t₀ (t₀ + 1)) := by
    have hunion : Icc t₀ (t₀ + 1) = Icc t₀ t₁ ∪ Icc t₁ (t₀ + 1) :=
      (Icc_union_Icc_eq_Icc h01.le h10.le).symm
    rw [hunion]
    exact hfContL.union_of_isClosed hfContR isClosed_Icc isClosed_Icc
  have hfJump : f (t₀ + 1) = f t₀ - 1 := by
    rw [hfR (t₀ + 1) ⟨h10.le, le_rfl⟩, hfL t₀ ⟨le_rfl, h01.le⟩, hper t₀,
      spacer_arg_neg_add_pi_of_im_neg hdown]
    field_simp [Real.pi_ne_zero]; ring
  let g0 : ℝ → ℝ := fun t => f t + (t - t₀)
  have hg0Cont : ContinuousOn g0 (Icc t₀ (t₀ + 1)) :=
    hfCont.add (continuous_id.sub continuous_const).continuousOn
  have hg0End : g0 t₀ = g0 (t₀ + 1) := by dsimp only [g0]; linarith [hfJump]
  obtain ⟨hgPerCont, hgPerPeriod, hgPerOn⟩ :=
    spacer_periodic_extension_continuous hg0Cont hg0End
  let gPer : ℝ → ℝ := fun t => g0 (t - (⌊t - t₀⌋ : ℤ))
  let F : ℝ → ℝ := fun t => gPer t - (t - t₀)
  refine ⟨F, hgPerCont.sub (continuous_id.sub continuous_const), ?_, ?_⟩
  · intro t
    let k : ℤ := ⌊t - t₀⌋
    let s : ℝ := t - (k : ℝ)
    have hsMem : s ∈ Icc t₀ (t₀ + 1) := by
      have h1 := Int.floor_le (t - t₀)
      have h2 := Int.lt_floor_add_one (t - t₀)
      exact ⟨by dsimp [s, k]; linarith, by dsimp [s, k]; linarith⟩
    have hFval : F t = f s - (k : ℝ) := by
      have h1 : gPer t = g0 s := by dsimp [gPer, s, k]
      dsimp only [F, g0] at h1 ⊢
      rw [h1]; dsimp only [s]; ring
    have hγs : γ s = γ t := by
      have hp : Function.Periodic γ 1 := hper
      have h1 := hp.int_mul k s
      simpa only [s, mul_one, sub_add_cancel] using h1.symm
    have hfdir : ((f s : ℝ) : OrientationCircle) = planeOrientationDirection (γ s) := by
      by_cases hs1 : s ≤ t₁
      · rw [hfL s ⟨hsMem.1, hs1⟩]
        exact spacer_coe_arg_neg_add_pi_eq_direction (hleft s ⟨hsMem.1, hs1⟩).2
      · push Not at hs1
        rw [hfR s ⟨hs1.le, hsMem.2⟩]
        exact spacer_coe_arg_div_two_pi_eq_direction (hMne s ⟨hs1.le, hsMem.2⟩)
    rw [hFval, AddCircle.coe_sub, orientationCircle_int_zero, sub_zero, hfdir, hγs]
    simp only [hg t]
  · intro t
    have hper_t : gPer (t + 1) = gPer t := hgPerPeriod t
    change gPer (t + 1) - (t + 1 - t₀) = gPer t - (t - t₀) + ((-1 : ℤ) : ℝ)
    rw [hper_t]
    push_cast
    ring

/-- **Loop-level slit-halfplane degree `+1` theorem** (with `Im(γ t₀) > 0 > Im(γ t₁)`). -/
theorem cm1_slit_halfplane_loop_degree_pos_one {γ : ℝ → ℂ} (hcont : Continuous γ)
    (hper : ∀ t : ℝ, γ (t + 1) = γ t) {t₀ t₁ : ℝ} (h01 : t₀ < t₁) (h10 : t₁ < t₀ + 1)
    (hleft : ∀ t ∈ Icc t₀ t₁, (γ t).re ≤ 0 ∧ γ t ≠ 0)
    (hslit : ∀ t ∈ Icc t₁ (t₀ + 1), γ t ∈ Complex.slitPlane)
    (hup : 0 < (γ t₀).im) (hdown : (γ t₁).im < 0) :
    ∀ g : OrientationCircle → ℂ, (∀ t : ℝ, g (t : OrientationCircle) = γ t) →
      HasOrientationCircleDegree (fun a => planeOrientationDirection (g a)) 1 := by
  intro g hg
  have hneg := cm1_slit_halfplane_loop_degree_neg_one (γ := fun t => (starRingEnd ℂ) (γ t))
    (Complex.continuous_conj.comp hcont) (fun t => by rw [hper t]) h01 h10
    (fun t ht => ⟨by simpa using (hleft t ht).1, (map_ne_zero _).mpr (hleft t ht).2⟩)
    (fun t ht => by
      have hst := Complex.mem_slitPlane_iff.mp (hslit t ht)
      rw [Complex.mem_slitPlane_iff]
      rcases hst with h | h
      · exact Or.inl (by simpa using h)
      · exact Or.inr (by simpa using h))
    (by simpa using hdown) (by simpa using hup)
    (fun a => (starRingEnd ℂ) (g a)) (fun t => by rw [hg t])
  have hne : ∀ a : OrientationCircle, g a ≠ 0 := by
    intro a
    obtain ⟨t, rfl⟩ := Quotient.mk_surjective a
    rw [hg t]
    let k : ℤ := ⌊t - t₀⌋
    let s : ℝ := t - (k : ℝ)
    have hγs : γ s = γ t := by
      have hp : Function.Periodic γ 1 := hper
      simpa only [s, mul_one, sub_add_cancel] using (hp.int_mul k s).symm
    rw [← hγs]
    have hs1 : t₀ ≤ s := by have := Int.floor_le (t - t₀); dsimp [s, k]; linarith
    have hs2 : s ≤ t₀ + 1 := by have := Int.lt_floor_add_one (t - t₀); dsimp [s, k]; linarith
    by_cases hle : s ≤ t₁
    · exact (hleft s ⟨hs1, hle⟩).2
    · exact Complex.slitPlane_ne_zero (hslit s ⟨le_of_not_ge hle, hs2⟩)
  have hneg' := hneg.zsmul (-1)
  refine Eq.mp (congrArg (fun φ => HasOrientationCircleDegree φ 1) ?_) hneg'
  funext a
  rw [cm1_direction_conj (hne a)]
  simp

/-! ## 2. Strong harmonic maximum/minimum principle on precompact open sets -/

/-- Strong harmonic maximum principle on any precompact open subset `W` with `closure W ⊆ ball 0 1`. -/
theorem cm1_harmonic_lt_of_frontier_le {f : ℂ → ℝ} (hf : HarmonicOnNhd f (ball (0 : ℂ) 1))
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hnc : fderiv ℝ f z₀ ≠ 0)
    {W : Set ℂ} (hWopen : IsOpen W) (hWcomp : IsCompact (closure W))
    (hWsub : closure W ⊆ ball (0 : ℂ) 1) {M : ℝ} (hbd : ∀ z ∈ frontier W, f z ≤ M) :
    ∀ z ∈ W, f z < M := by
  have hcont : ContinuousOn f (closure W) := fun z hz =>
    (hf z (hWsub hz)).1.continuousAt.continuousWithinAt
  have hanal : AnalyticOnNhd ℝ f (ball (0 : ℂ) 1) := fun w hw =>
    _root_.HarmonicAt.analyticAt (hf w hw)
  have hno_loc_max : ∀ w ∈ ball (0 : ℂ) 1, ¬ IsLocalMax f w := by
    intro w hw hmax
    have hev := harmonic_eventually_constant_at_local_max (hf w hw) hmax
    have heq := hanal.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : ℂ) 1).isPreconnected hw hev
    have hev0 : f =ᶠ[𝓝 z₀] fun _ => f w :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hz₀) heq
    rw [hev0.fderiv_eq, fderiv_const_apply] at hnc
    exact hnc rfl
  intro z hz
  obtain ⟨zm, hzm_cl, hzm_max⟩ := hWcomp.exists_isMaxOn ⟨z, subset_closure hz⟩ hcont
  have hzm_notW : zm ∉ W := fun hzmW =>
    hno_loc_max zm (hWsub hzm_cl) (hzm_max.isLocalMax
      (Filter.mem_of_superset (hWopen.mem_nhds hzmW) subset_closure))
  have hzm_fr : zm ∈ frontier W := ⟨hzm_cl, by rw [hWopen.interior_eq]; exact hzm_notW⟩
  have hle : f z ≤ M := (isMaxOn_iff.mp hzm_max z (subset_closure hz)).trans (hbd zm hzm_fr)
  refine lt_of_le_of_ne hle fun heq => ?_
  have hz_max : IsMaxOn f (closure W) z := fun w hw =>
    (isMaxOn_iff.mp hzm_max w hw).trans ((hbd zm hzm_fr).trans heq.symm.le)
  exact hno_loc_max z (hWsub (subset_closure hz))
    (hz_max.isLocalMax (Filter.mem_of_superset (hWopen.mem_nhds hz) subset_closure))

/-- Strong harmonic minimum principle on any precompact open subset `W` with `closure W ⊆ ball 0 1`. -/
theorem cm1_harmonic_gt_of_frontier_ge {f : ℂ → ℝ} (hf : HarmonicOnNhd f (ball (0 : ℂ) 1))
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hnc : fderiv ℝ f z₀ ≠ 0)
    {W : Set ℂ} (hWopen : IsOpen W) (hWcomp : IsCompact (closure W))
    (hWsub : closure W ⊆ ball (0 : ℂ) 1) {m : ℝ} (hbd : ∀ z ∈ frontier W, m ≤ f z) :
    ∀ z ∈ W, m < f z := by
  have hneg_h : HarmonicOnNhd (fun w => -f w) (ball (0 : ℂ) 1) := fun w hw => (hf w hw).neg
  have hneg_nc : fderiv ℝ (fun w => -f w) z₀ ≠ 0 := by
    rw [show (fun w => -f w) = -f from rfl, fderiv_neg]; exact neg_ne_zero.mpr hnc
  intro z hz
  have hlt := cm1_harmonic_lt_of_frontier_le hneg_h hz₀ hneg_nc hWopen hWcomp hWsub
    (fun w hw => neg_le_neg (hbd w hw)) z hz
  linarith

/-! ## 3. Conformal regular level-set chart and Möbius perturbation estimate -/

/-- Conformal linear map `(u, v) ↦ (g / ‖g‖²) * (u - v * I)` used as `fderiv ℝ e.symm (e x)`. -/
def cm1ConformalInvCLM (g : ℂ) : (ℝ × ℝ) →L[ℝ] ℂ :=
  ({ toFun := fun p => (g / ((‖g‖ ^ 2 : ℝ) : ℂ)) * ((p.1 : ℂ) - (p.2 : ℂ) * I)
     map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring
     map_smul' := fun r p => by
       simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, Complex.real_smul]
       push_cast; ring } : (ℝ × ℝ) →ₗ[ℝ] ℂ).toContinuousLinearMap

lemma cm1ConformalInvCLM_apply (g : ℂ) (p : ℝ × ℝ) :
    cm1ConformalInvCLM g p = (g / ((‖g‖ ^ 2 : ℝ) : ℂ)) * ((p.1 : ℂ) - (p.2 : ℂ) * I) := rfl

lemma cm1ConformalInvCLM_norm {g : ℂ} (hg : g ≠ 0) (p : ℝ × ℝ) :
    ‖cm1ConformalInvCLM g p‖ = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) / ‖g‖ := by
  rw [cm1ConformalInvCLM_apply, norm_mul, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg ‖g‖)]
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hnorm_sub : ‖(p.1 : ℂ) - (p.2 : ℂ) * I‖ = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp [sq]
  rw [hnorm_sub]
  field_simp [hgn.ne']

/-- Explicit conformal level-set chart at a regular point `x` of `f : ℂ → ℝ`. -/
theorem cm1_conformal_level_chart {f : ℂ → ℝ} {x : ℂ} (hsm : ContDiffAt ℝ ∞ f x)
    (hnc : fderiv ℝ f x ≠ 0) :
    ∃ (e : OpenPartialHomeomorph ℂ (ℝ × ℝ)) (g : ℂ), g ≠ 0 ∧
      x ∈ e.source ∧ (∀ w, (e w).1 = f w) ∧
      ContDiffAt ℝ ∞ e x ∧ ContDiffAt ℝ ∞ e.symm (e x) ∧
      HasFDerivAt e.symm (cm1ConformalInvCLM g) (e x) := by
  let A : ℂ →L[ℝ] ℝ := fderiv ℝ f x
  let g : ℂ := (A 1 : ℂ) + (A I : ℂ) * I
  have hA_eq : ∀ w : ℂ, A w = ⟪g, w⟫_ℝ := fun w => by
    have hw : w = w.re • (1 : ℂ) + w.im • I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp [g, Complex.inner]
  have hg_ne : g ≠ 0 := by
    intro h0
    apply hnc
    ext w
    rw [show fderiv ℝ f x w = A w from rfl, hA_eq w, h0, inner_zero_left]
    rfl
  have hgnorm : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  let J : ℂ →L[ℝ] ℂ := I • (1 : ℂ →L[ℝ] ℂ)
  let B : ℂ →L[ℝ] ℝ := A.comp J
  let D : ℂ →L[ℝ] (ℝ × ℝ) := A.prod B
  let L : (ℝ × ℝ) →L[ℝ] ℂ := cm1ConformalInvCLM g
  have hDL : ∀ p : ℝ × ℝ, D (L p) = p := by
    intro p
    have hmul : (starRingEnd ℂ) g * L p = (p.1 : ℂ) - (p.2 : ℂ) * I := by
      rw [cm1ConformalInvCLM_apply]
      have hsq : (starRingEnd ℂ) g * g = ((‖g‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [← mul_assoc, mul_div_assoc', hsq, div_self (Complex.ofReal_ne_zero.mpr (by positivity)),
        one_mul]
    ext
    · change A (L p) = p.1
      rw [hA_eq, Complex.inner, mul_comm, hmul]
      simp
    · change A (I * L p) = p.2
      rw [hA_eq, Complex.inner, mul_comm, ← mul_assoc, mul_comm ((starRingEnd ℂ) g) I, mul_assoc,
        hmul]
      simp
  have hLD : ∀ w : ℂ, L (D w) = w := by
    intro w
    have hre : A w = ((starRingEnd ℂ) g * w).re := by rw [hA_eq, Complex.inner, mul_comm]
    have him : B w = -((starRingEnd ℂ) g * w).im := by
      change A (I * w) = _
      rw [hA_eq, Complex.inner, mul_comm, ← mul_assoc, mul_comm ((starRingEnd ℂ) g) I, mul_assoc]
      simp
    change cm1ConformalInvCLM g (A w, B w) = w
    rw [cm1ConformalInvCLM_apply, hre, him]
    have hcomb : (((starRingEnd ℂ) g * w).re : ℂ) -
        (((-((starRingEnd ℂ) g * w).im : ℝ) : ℂ) * I) = (starRingEnd ℂ) g * w := by
      simpa only [Complex.ofReal_neg, neg_mul, sub_neg_eq_add] using
        Complex.re_add_im ((starRingEnd ℂ) g * w)
    rw [hcomb]
    have hsq : g * (starRingEnd ℂ) g = ((‖g‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← mul_assoc, div_mul_eq_mul_div, hsq, div_self (Complex.ofReal_ne_zero.mpr (by positivity)),
      one_mul]
  let E : ℂ ≃L[ℝ] (ℝ × ℝ) :=
    { toLinearEquiv :=
        { toLinearMap := D.toLinearMap
          invFun := L
          left_inv := hLD
          right_inv := hDL }
      continuous_toFun := D.continuous
      continuous_invFun := L.continuous }
  let φ : ℂ → ℝ × ℝ := fun w => (f w, B w)
  have hφd : HasFDerivAt φ (E : ℂ →L[ℝ] ℝ × ℝ) x :=
    (hsm.differentiableAt (by simp)).hasFDerivAt.prodMk B.hasFDerivAt
  have hφsm : ContDiffAt ℝ ∞ φ x := hsm.prodMk B.contDiff.contDiffAt
  have hnz : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hφsm.toOpenPartialHomeomorph φ hφd hnz
  have hxe : x ∈ e.source := hφsm.mem_toOpenPartialHomeomorph_source hφd hnz
  have heinv : HasFDerivAt e.symm L (e x) := by
    have hcont_symm : ContinuousAt e.symm (e x) := e.symm.continuousAt (e.map_source hxe)
    have hright : ∀ᶠ y in 𝓝 (e x), φ (e.symm y) = y := by
      filter_upwards [e.open_target.mem_nhds (e.map_source hxe)] with y hy
      exact e.right_inv hy
    have hφd' : HasFDerivAt φ (E : ℂ →L[ℝ] ℝ × ℝ) (e.symm (e x)) := by
      rwa [e.left_inv hxe]
    exact HasFDerivAt.of_local_left_inverse hcont_symm hφd' hright
  exact ⟨e, g, hg_ne, hxe, fun _ => rfl, hφsm, hφsm.to_localInverse hφd hnz, heinv⟩

/-- Perturbation bound for a complex quotient `a / b` near `a₀ / b₀` when `‖a₀‖ = ‖b₀‖ > 0`. -/
lemma cm1_quotient_perturbation {a b a₀ b₀ : ℂ} (hb₀ : 0 < ‖b₀‖) (heq : ‖a₀‖ = ‖b₀‖)
    (ha : ‖a - a₀‖ ≤ (1 / 50 : ℝ) * ‖a₀‖) (hb : ‖b - b₀‖ ≤ (1 / 50 : ℝ) * ‖b₀‖) :
    ‖a / b - a₀ / b₀‖ < 1 / 10 := by
  have hb_ge : (49 / 50 : ℝ) * ‖b₀‖ ≤ ‖b‖ := by
    have htri := norm_sub_norm_le b₀ b
    rw [norm_sub_rev] at htri
    linarith
  have hb_pos : 0 < ‖b‖ := by linarith
  have hb_ne : b ≠ 0 := norm_pos_iff.mp hb_pos
  have hb₀_ne : b₀ ≠ 0 := norm_pos_iff.mp hb₀
  have hdiff : a / b - a₀ / b₀ = ((a - a₀) * b₀ - a₀ * (b - b₀)) / (b * b₀) := by
    field_simp [hb_ne, hb₀_ne]; ring
  rw [hdiff, norm_div, norm_mul]
  have hnum : ‖(a - a₀) * b₀ - a₀ * (b - b₀)‖ ≤ (2 / 50 : ℝ) * (‖b₀‖ * ‖b₀‖) := by
    calc ‖(a - a₀) * b₀ - a₀ * (b - b₀)‖
        ≤ ‖(a - a₀) * b₀‖ + ‖a₀ * (b - b₀)‖ := norm_sub_le _ _
      _ = ‖a - a₀‖ * ‖b₀‖ + ‖a₀‖ * ‖b - b₀‖ := by rw [norm_mul, norm_mul]
      _ ≤ ((1 / 50 : ℝ) * ‖b₀‖) * ‖b₀‖ + ‖b₀‖ * ((1 / 50 : ℝ) * ‖b₀‖) := by
          rw [heq] at ha ⊢
          exact add_le_add (mul_le_mul_of_nonneg_right ha hb₀.le)
            (mul_le_mul_of_nonneg_left hb hb₀.le)
      _ = (2 / 50 : ℝ) * (‖b₀‖ * ‖b₀‖) := by ring
  have hden : (49 / 50 : ℝ) * (‖b₀‖ * ‖b₀‖) ≤ ‖b‖ * ‖b₀‖ := by
    have := mul_le_mul_of_nonneg_right hb_ge hb₀.le
    linarith
  rw [div_lt_iff₀ (mul_pos hb_pos hb₀)]
  have hsq : 0 < ‖b₀‖ * ‖b₀‖ := mul_pos hb₀ hb₀
  nlinarith

/-- Ideal Möbius ratio `M(s, ε) = (-ε - s * I) / (ε - s * I)` values on the 3 intervals. -/
lemma cm1_mobius_ideal_props {s ε : ℝ} (hε : 0 < ε) :
    let M : ℂ := (-(ε : ℂ) - (s : ℂ) * I) / ((ε : ℂ) - (s : ℂ) * I)
    M.re = (s ^ 2 - ε ^ 2) / (s ^ 2 + ε ^ 2) ∧
    M.im = -(2 * ε * s) / (s ^ 2 + ε ^ 2) := by
  intro M
  have hden_pos : 0 < s ^ 2 + ε ^ 2 := by positivity
  have hden_ne : (ε : ℂ) - (s : ℂ) * I ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hmul : M = ((((s ^ 2 - ε ^ 2 : ℝ) : ℂ) + ((-(2 * ε * s) : ℝ) : ℂ) * I)) /
      ((s ^ 2 + ε ^ 2 : ℝ) : ℂ) := by
    dsimp only [M]
    rw [div_eq_div_iff hden_ne (Complex.ofReal_ne_zero.mpr hden_pos.ne')]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hmul, div_ofReal_re, div_ofReal_im]
  constructor <;>
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, add_zero, zero_add]

/-! ## 4. Helper: connected components of `{f > 0} ∩ D` and `{f < 0} ∩ D` reach `2 : ℂ` off `Z` -/

/-- Given a closed topological disk `D ⊂ ball 0 1` (`H : closedBall 0 1 ≃ₜ D` with
`z.1 ∈ ball 0 1 ↔ (H z).1 ∈ interior D`, `IsPreconnected Dᶜ`), any point `q ∈ interior D` with
`f q > 0` (resp. `f q < 0`) is joined to `2 : ℂ` by a continuous path in `ℂ \ Z`. -/
theorem cm1_harmonic_sign_path_to_ext
    {f : ℂ → ℝ} (hf : HarmonicOnNhd f (ball (0 : ℂ) 1))
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hnc : fderiv ℝ f z₀ ≠ 0)
    {D : Set ℂ} (hDcomp : IsCompact D) (hDsub : D ⊆ ball (0 : ℂ) 1) (hDc : IsPreconnected Dᶜ)
    (H : closedBall (0 : ℂ) 1 ≃ₜ D)
    (_hH : ∀ z : closedBall (0 : ℂ) 1, z.1 ∈ ball (0 : ℂ) 1 ↔ (H z).1 ∈ interior D)
    {q : ℂ} (hq : q ∈ interior D) (hq_ne : f q ≠ 0) :
    let Z : Set ℂ := {z ∈ D | f z = 0}
    JoinedIn Zᶜ q (2 : ℂ) := by
  intro Z
  have hcontD : Continuous (fun w : D => f w.1) :=
    continuousOn_iff_continuous_domRestrict.mp fun w hw => (hf w (hDsub hw)).1.continuousAt.continuousWithinAt
  have hZ_closed : IsClosed Z := by
    have hZ_sub_closed : IsClosed {w : D | f w.1 = 0} :=
      isClosed_eq hcontD continuous_const
    have hEq : Z = Subtype.val '' {w : D | f w.1 = 0} := by
      ext w; constructor
      · intro hw; exact ⟨⟨w, hw.1⟩, hw.2, rfl⟩
      · rintro ⟨⟨w, hwD⟩, hfw, rfl⟩; exact ⟨hwD, hfw⟩
    rw [hEq]
    have : CompactSpace D := isCompact_iff_compactSpace.mp hDcomp
    exact (hZ_sub_closed.isCompact.image continuous_subtype_val).isClosed
  -- Local connectedness of `D` transferred from `closedBall 0 1` via `H`.
  have hopen_cc : ∀ {U : Set D}, IsOpen U → ∀ x : D, IsOpen (connectedComponentIn U x) := by
    intro U hU x
    refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
    have hyU : y ∈ U := connectedComponentIn_subset U x hy
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (H.symm.isOpenMap U hU) (H.symm y) ⟨y, hyU, rfl⟩
    have hB_open : IsOpen (H '' ball (H.symm y) r) := H.isOpenMap _ isOpen_ball
    have hB_conn : IsPreconnected (H '' ball (H.symm y) r) := by
      have hconv : Convex ℝ (closedBall (0 : ℂ) 1 ∩ ball (H.symm y).1 r) :=
        (convex_closedBall (0 : ℂ) 1).inter (convex_ball (H.symm y).1 r)
      have hpre : IsPreconnected (ball (H.symm y) r) := by
        intro A B hA hB hAB ⟨a, haB, haA⟩ ⟨b, hbB, hbA⟩
        obtain ⟨O₁, hO₁, rfl⟩ := isOpen_induced_iff.mp hA
        obtain ⟨O₂, hO₂, rfl⟩ := isOpen_induced_iff.mp hB
        have hsub' : closedBall (0 : ℂ) 1 ∩ ball (H.symm y).1 r ⊆ O₁ ∪ O₂ := fun z hz =>
          hAB (show (⟨z, hz.1⟩ : closedBall (0 : ℂ) 1) ∈ ball (H.symm y) r from hz.2)
        obtain ⟨z, hz, hz1, hz2⟩ := hconv.isPreconnected O₁ O₂ hO₁ hO₂ hsub'
          ⟨a.1, ⟨a.2, haB⟩, haA⟩ ⟨b.1, ⟨b.2, hbB⟩, hbA⟩
        exact ⟨⟨z, hz.1⟩, hz.2, hz1, hz2⟩
      exact hpre.image H H.continuous.continuousOn
    have hB_sub_U : H '' ball (H.symm y) r ⊆ U := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨w, hwU, hwz⟩ := hsub hz
      rwa [← hwz, H.apply_symm_apply]
    have hy_in_B : y ∈ H '' ball (H.symm y) r := ⟨H.symm y, mem_ball_self hr, H.apply_symm_apply y⟩
    have hB_sub_cc : H '' ball (H.symm y) r ⊆ connectedComponentIn U x := by
      rw [connectedComponentIn_eq hy]
      exact hB_conn.subset_connectedComponentIn hy_in_B hB_sub_U
    exact Filter.mem_of_superset (hB_open.mem_nhds hy_in_B) hB_sub_cc
  -- Helper for positive sign; apply to `f` or `-f`.
  have hpos_case : ∀ (g : ℂ → ℝ), HarmonicOnNhd g (ball (0 : ℂ) 1) → fderiv ℝ g z₀ ≠ 0 →
      (∀ w ∈ D, g w = 0 ↔ f w = 0) → 0 < g q → JoinedIn Zᶜ q (2 : ℂ) := by
    intro g hg hgnc hzero hgq
    have hgcontD : Continuous (fun w : D => g w.1) :=
      continuousOn_iff_continuous_domRestrict.mp fun w hw => (hg w (hDsub hw)).1.continuousAt.continuousWithinAt
    let U_D : Set D := {w : D | 0 < g w.1}
    have hUD_open : IsOpen U_D := isOpen_lt continuous_const hgcontD
    let qD : D := ⟨q, interior_subset hq⟩
    have hqD_U : qD ∈ U_D := hgq
    let V_D : Set D := connectedComponentIn U_D qD
    have hVD_open : IsOpen V_D := hopen_cc hUD_open qD
    have hVD_conn : IsConnected V_D := isConnected_connectedComponentIn_iff.mpr hqD_U
    have hVD_path : IsPathConnected V_D := by
      let U : Set (closedBall (0 : ℂ) 1) := H.symm '' V_D
      have hU_open : IsOpen U := H.symm.isOpenMap V_D hVD_open
      have hU_conn : IsConnected U := hVD_conn.image H.symm H.symm.continuous.continuousOn
      have hloc_join : ∀ y ∈ U, ∃ r > 0, ∀ z : closedBall (0 : ℂ) 1,
          dist z y < r → z ∈ U ∧ JoinedIn U y z := by
        intro y hy
        obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU_open y hy
        refine ⟨r, hr, fun z hz => ⟨hsub hz, ?_⟩⟩
        have hseg : ∀ t ∈ unitInterval, ((1 - (t : ℝ)) • y.1 + (t : ℝ) • z.1) ∈ closedBall (0 : ℂ) 1 :=
          fun t ht => (convex_closedBall (0 : ℂ) 1) y.2 z.2 (sub_nonneg.mpr ht.2) ht.1 (by ring)
        refine ⟨⟨⟨fun t => ⟨(1 - (t : ℝ)) • y.1 + (t : ℝ) • z.1, hseg t t.2⟩,
          (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
            (continuous_subtype_val.smul continuous_const)).subtype_mk _⟩,
          by ext; simp, by ext; simp⟩, fun t => ?_⟩
        refine hsub ?_
        have hlt : dist ((1 - (t : ℝ)) • y.1 + (t : ℝ) • z.1) y.1 < r := by
          have h1 : (1 - (t : ℝ)) • y.1 + (t : ℝ) • z.1 - y.1 = (t : ℝ) • (z.1 - y.1) := by
            rw [sub_smul, one_smul, smul_sub]; abel
          rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg t.2.1]
          calc (t : ℝ) * ‖z.1 - y.1‖ ≤ 1 * ‖z.1 - y.1‖ :=
                mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg _)
            _ = dist z y := by rw [one_mul, ← dist_eq_norm]; rfl
            _ < r := hz
        exact hlt
      obtain ⟨x₀, hx₀⟩ := hU_conn.nonempty
      let P : Set (closedBall (0 : ℂ) 1) := {y ∈ U | JoinedIn U x₀ y}
      have hP_open : IsOpen P := Metric.isOpen_iff.mpr fun y hy => by
        obtain ⟨r, hr, hloc⟩ := hloc_join y hy.1
        exact ⟨r, hr, fun z hz => ⟨(hloc z hz).1, hy.2.trans (hloc z hz).2⟩⟩
      have hQ_open : IsOpen (U \ P) := Metric.isOpen_iff.mpr fun y hy => by
        obtain ⟨r, hr, hloc⟩ := hloc_join y hy.1
        exact ⟨r, hr, fun z hz => ⟨(hloc z hz).1, fun hP => hy.2 ⟨hy.1, hP.2.trans (hloc z hz).2.symm⟩⟩⟩
      have hU_sub_P : U ⊆ P :=
        hU_conn.isPreconnected.subset_left_of_subset_union hP_open hQ_open
          (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1)
          (fun y hy => by by_cases h : y ∈ P; exact Or.inl h; exact Or.inr ⟨hy, h⟩)
          ⟨x₀, hx₀, ⟨hx₀, JoinedIn.refl hx₀⟩⟩
      have hpre_path : IsPathConnected U := ⟨x₀, hx₀, fun y hy => (hU_sub_P hy).2⟩
      have hEq : H '' U = V_D := by
        ext w; constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [H.apply_symm_apply]
        · intro hw; exact ⟨H.symm w, ⟨w, hw, rfl⟩, H.apply_symm_apply w⟩
      rw [← hEq]
      exact hpre_path.image H.continuous
    -- `V_D` must meet `frontier D` (otherwise `Subtype.val '' V_D` is open in `ℂ`, `⊆ interior D`,
    -- with `g = 0` on its frontier, contradicting `cm1_harmonic_lt_of_frontier_le`).
    have hVD_hits_fr : ∃ a : D, a ∈ V_D ∧ a.1 ∈ frontier D := by
      by_contra hno
      push Not at hno
      let W : Set ℂ := Subtype.val '' V_D
      have hW_sub_int : W ⊆ interior D := by
        rintro _ ⟨a, haV, rfl⟩
        have ha_notfr : a.1 ∉ frontier D := hno a haV
        by_contra hnotint
        exact ha_notfr ⟨subset_closure a.2, hnotint⟩
      have hW_open : IsOpen W := by
        obtain ⟨O, hO_open, hO_eq⟩ := isOpen_induced_iff.mp hVD_open
        have hEq : W = O ∩ interior D := by
          ext w; constructor
          · rintro ⟨a, haV, rfl⟩
            have haO : a ∈ (Subtype.val : D → ℂ) ⁻¹' O := hO_eq ▸ haV
            exact ⟨haO, hW_sub_int ⟨a, haV, rfl⟩⟩
          · rintro ⟨hwO, hwInt⟩
            have hwV : (⟨w, interior_subset hwInt⟩ : D) ∈ V_D := by rw [← hO_eq]; exact hwO
            exact ⟨⟨w, interior_subset hwInt⟩, hwV, rfl⟩
        rw [hEq]
        exact hO_open.inter isOpen_interior
      have hclW_sub_D : closure W ⊆ D := closure_minimal (hW_sub_int.trans interior_subset) hDcomp.isClosed
      have hW_comp : IsCompact (closure W) :=
        hDcomp.of_isClosed_subset isClosed_closure hclW_sub_D
      have hfrW_le : ∀ w ∈ frontier W, g w ≤ 0 := by
        intro w hwfr
        have hwD : w ∈ D := hclW_sub_D hwfr.1
        by_contra hgt
        push Not at hgt
        let wD : D := ⟨w, hwD⟩
        have hwD_U : wD ∈ U_D := hgt
        have hwD_clV : wD ∈ closure V_D := by
          rw [_root_.mem_closure_iff]
          intro S hS_open hwS
          obtain ⟨O, hO_open, rfl⟩ := isOpen_induced_iff.mp hS_open
          obtain ⟨y, hyO, hyW⟩ := _root_.mem_closure_iff.mp hwfr.1 O hO_open hwS
          obtain ⟨a, haV, rfl⟩ := hyW
          exact ⟨a, hyO, haV⟩
        let N_w : Set D := connectedComponentIn U_D wD
        obtain ⟨a, haN, haV⟩ := _root_.mem_closure_iff.mp hwD_clV N_w (hopen_cc hUD_open wD)
          (mem_connectedComponentIn hwD_U)
        have hEqComp : V_D = N_w := (connectedComponentIn_eq haV).trans (connectedComponentIn_eq haN).symm
        have hwD_V : wD ∈ V_D := hEqComp ▸ mem_connectedComponentIn hwD_U
        have hwW : w ∈ W := ⟨wD, hwD_V, rfl⟩
        exact hwfr.2 (hW_open.interior_eq.symm ▸ hwW)
      have hlt := cm1_harmonic_lt_of_frontier_le hg hz₀ hgnc hW_open hW_comp
        (hclW_sub_D.trans hDsub) hfrW_le q ⟨qD, mem_connectedComponentIn hqD_U, rfl⟩
      linarith
    obtain ⟨a, haV, ha_fr⟩ := hVD_hits_fr
    -- Path in `V_D ⊆ D \ Z` from `q` to `a.1`.
    have hjoin1 : JoinedIn Zᶜ q a.1 := by
      obtain ⟨γ, hγ_sub⟩ := hVD_path.joinedIn qD (mem_connectedComponentIn hqD_U) a haV
      refine ⟨γ.map continuous_subtype_val, fun t => ?_⟩
      change (γ t).1 ∉ Z
      intro hmem
      have hg0 : g (γ t).1 = 0 := (hzero (γ t).1 (γ t).2).mpr hmem.2
      have hgt : 0 < g (γ t).1 := connectedComponentIn_subset U_D qD (hγ_sub t)
      linarith
    -- Since `a.1 ∉ Z` and `Z` is closed, step from `a.1 ∈ frontier D` into `Dᶜ` via a small ball,
    -- then join inside the open connected set `Dᶜ ⊆ Zᶜ` to `2 : ℂ`.
    have ha_notZ : a.1 ∉ Z := fun hmem => by
      have hg0 : g a.1 = 0 := (hzero a.1 a.2).mpr hmem.2
      have hgt : 0 < g a.1 := connectedComponentIn_subset U_D qD haV
      linarith
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hZ_closed.isOpen_compl a.1 ha_notZ
    obtain ⟨b, hb_ball, hb_Dc⟩ : (ball a.1 ρ ∩ Dᶜ).Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have hsub : ball a.1 ρ ⊆ D := fun w hw => by
        by_contra hnot
        have : w ∈ ball a.1 ρ ∩ Dᶜ := ⟨hw, hnot⟩
        rw [hne] at this
        exact this
      exact ha_fr.2 (mem_interior.mpr ⟨ball a.1 ρ, hsub, isOpen_ball, mem_ball_self hρ_pos⟩)
    have hjoin2 : JoinedIn Zᶜ a.1 b :=
      ((convex_ball a.1 ρ).isPathConnected ⟨a.1, mem_ball_self hρ_pos⟩).joinedIn a.1
        (mem_ball_self hρ_pos) b hb_ball |>.mono hρ_sub
    have h2_Dc : (2 : ℂ) ∈ Dᶜ := fun h2D => by
      have hlt : ‖(2 : ℂ)‖ < 1 := by simpa [mem_ball, dist_zero_right] using hDsub h2D
      norm_num at hlt
    have hDc_path : IsPathConnected Dᶜ :=
      (hDcomp.isClosed.isOpen_compl.isConnected_iff_isPathConnected).mp ⟨⟨2, h2_Dc⟩, hDc⟩
    have hDc_sub : Dᶜ ⊆ Zᶜ := fun w hw hZ => hw hZ.1
    have hjoin3 : JoinedIn Zᶜ b (2 : ℂ) :=
      (hDc_path.joinedIn b hb_Dc 2 h2_Dc).mono hDc_sub
    exact (hjoin1.trans hjoin2).trans hjoin3
  rcases lt_or_gt_of_ne hq_ne with hneg | hpos
  · exact hpos_case (fun w => -f w) (fun w hw => (hf w hw).neg)
      (by rw [show (fun w => -f w) = -f from rfl, fderiv_neg]; exact neg_ne_zero.mpr hnc)
      (fun w _ => by simp) (by linarith)
  · exact hpos_case f hf hnc (fun _ _ => Iff.rfl) hpos


end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_direction_div_degree
#print axioms TwoAxisHelicoid.cm1_degree_zero_of_im_neg
#print axioms TwoAxisHelicoid.cm1_degree_zero_of_re_neg
#print axioms TwoAxisHelicoid.cm1_slit_halfplane_loop_degree_neg_one
#print axioms TwoAxisHelicoid.cm1_slit_halfplane_loop_degree_pos_one
#print axioms TwoAxisHelicoid.cm1_harmonic_lt_of_frontier_le
#print axioms TwoAxisHelicoid.cm1_harmonic_gt_of_frontier_ge
#print axioms TwoAxisHelicoid.cm1_conformal_level_chart
#print axioms TwoAxisHelicoid.cm1_mobius_ideal_props
#print axioms TwoAxisHelicoid.cm1_harmonic_sign_path_to_ext
