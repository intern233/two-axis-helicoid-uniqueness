import TwoAxisHelicoid.TubeOssermanVSlitLipschitz
import TwoAxisHelicoid.TubeBranchArcTame

/-!
# V-slit exchange competitor on a general tame double-point arc

This module connects the planar curved-arc V-slit competitor `vslitRotComp`
(`TwoAxisHelicoid/TubeOssermanVSlitLipschitz.lean`) to a general tame double-point arc
(`OssermanArcDatum` + `tube_arc_tame_datum` from `TwoAxisHelicoid/TubeBranchArcTame.lean`).

Main theorem: `tube_vslit_exchange_competitor`.
Given a globally metric-Lipschitz map `u : ℂ → M` (in both `gL` and `gA`), an interior point
`z₀ ∈ ball 0 1`, an `OssermanArcDatum` with its root-coordinate data `tube_arc_tame_datum`, and
the double-point identity `u (γ s) = u (γ' s)` on `[0, t₁]`, it constructs:
* a surgery radius `r_surg > 0` with `‖z₀‖ + r_surg < 1`,
* a competitor `v : ℂ → M` that is metric-Lipschitz on `closedBall z₀ r_surg` (in `gL`),
  agrees with `u` on `sphere z₀ r_surg`, maps `closedBall z₀ r_surg` into `u '' closedBall z₀ r_surg`,
  and has the exact same `gA`-area as `u` on `closedBall z₀ r_surg`,
* a fold point `p ∈ ball z₀ r_surg`, a crease parameter `s₀ ∈ Ioo 0 t₁` with
  `γ s₀, γ' s₀ ∈ ball 0 1`, a radius `ρ₀ > 0` with `closedBall p ρ₀ ⊆ ball z₀ r_surg`, and a
  global bi-Lipschitz chart `(ψf, φf)` of constant `Kψ > 0` satisfying all 5 conjuncts of
  `fold_rounding_competitor` and the exact fold factorization
  `v z = if 0 ≤ (ψf z).im then u (τ₁ (s₀ + ψf z)) else u (τ₂ (s₀ + ψf z))` on `closedBall p ρ₀`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Manifold MeasureTheory Topology Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold NNReal ENNReal ComplexConjugate

/-! ### Radial retraction onto `closedBall 0 R` -/

section Retraction

/-- `1`-Lipschitz radial retraction of `ℂ` onto `closedBall 0 R`. -/
def vslitExchRetract (R : ℝ) (z : ℂ) : ℂ :=
  (R : ℂ) * (diskRetraction (((R⁻¹ : ℝ) : ℂ) * z) : ℂ)

theorem vslit_exch_retract_mem {R : ℝ} (hR : 0 < R) (z : ℂ) :
    vslitExchRetract R z ∈ closedBall (0 : ℂ) R := by
  rw [mem_closedBall_zero_iff, vslitExchRetract, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hR.le]
  have h1 : ‖(diskRetraction (((R⁻¹ : ℝ) : ℂ) * z) : ℂ)‖ ≤ 1 :=
    mem_closedBall_zero_iff.mp (diskRetraction _).2
  nlinarith

theorem vslit_exch_retract_of_mem {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    vslitExchRetract R z = z := by
  have hz' : ((R⁻¹ : ℝ) : ℂ) * z ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    have hn : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
    calc R⁻¹ * ‖z‖ ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hR.le)
      _ = 1 := inv_mul_cancel₀ hR.ne'
  have hret := diskRetraction_coe (⟨((R⁻¹ : ℝ) : ℂ) * z, hz'⟩ : closedDisk)
  have hval : (diskRetraction (((R⁻¹ : ℝ) : ℂ) * z) : ℂ) = ((R⁻¹ : ℝ) : ℂ) * z :=
    congrArg Subtype.val hret
  rw [vslitExchRetract, hval, ← mul_assoc]
  have hRR : (R : ℂ) * ((R⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hR.ne', Complex.ofReal_one]
  rw [hRR, one_mul]

theorem vslit_exch_retract_lipschitz {R : ℝ} (hR : 0 < R) :
    LipschitzWith 1 (vslitExchRetract R) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, vslitExchRetract, vslitExchRetract,
    ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have h1 := diskRetraction_lipschitz.dist_le_mul (((R⁻¹ : ℝ) : ℂ) * a) (((R⁻¹ : ℝ) : ℂ) * b)
  rw [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm, dist_eq_norm] at h1
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)] at h1
  calc R * ‖(diskRetraction (((R⁻¹ : ℝ) : ℂ) * a) : ℂ) -
        (diskRetraction (((R⁻¹ : ℝ) : ℂ) * b) : ℂ)‖
      ≤ R * (R⁻¹ * ‖a - b‖) := mul_le_mul_of_nonneg_left h1 hR.le
    _ = (R * R⁻¹) * ‖a - b‖ := by ring
    _ = ‖a - b‖ := by rw [mul_inv_cancel₀ hR.ne', one_mul]

end Retraction

/-! ### Local Lipschitz and inverse function helpers -/

section LocalDiff

/-- A `C¹` map between normed spaces is Lipschitz on a small closed ball around `a`. -/
theorem vslit_exch_lipschitzOn_of_contDiffAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {a : E}
    (hf : ContDiffAt ℝ 1 f a) :
    ∃ r > 0, ∃ K : ℝ≥0, LipschitzOnWith K f (closedBall a r) := by
  have hderivCont : ContinuousAt (fderiv ℝ f) a :=
    (hf.fderiv_right (m := 0) le_rfl).continuousAt
  have hdiffEv : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x := by
    obtain ⟨U, hU, hCU⟩ := hf.contDiffOn le_rfl (by simp)
    obtain ⟨V, hVU, hVopen, haV⟩ := _root_.mem_nhds_iff.mp hU
    filter_upwards [hVopen.mem_nhds haV] with x hx
    exact (hCU.contDiffAt (Filter.mem_of_superset (hVopen.mem_nhds hx) hVU)).differentiableAt (by simp)
  have hnormEv : ∀ᶠ x in 𝓝 a, ‖fderiv ℝ f x‖ ≤ ‖fderiv ℝ f a‖ + 1 := by
    have h1 : ∀ᶠ x in 𝓝 a, dist (fderiv ℝ f x) (fderiv ℝ f a) < 1 :=
      Metric.tendsto_nhds.mp hderivCont.tendsto 1 one_pos
    filter_upwards [h1] with x hx
    rw [dist_eq_norm] at hx
    have := norm_sub_norm_le (fderiv ℝ f x) (fderiv ℝ f a)
    linarith
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hdiffEv.and hnormEv)
  refine ⟨r / 2, half_pos hr, Real.toNNReal (‖fderiv ℝ f a‖ + 1), ?_⟩
  have hsub : closedBall a (r / 2) ⊆ ball a r := closedBall_subset_ball (half_lt_self hr)
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  exact (convex_closedBall a (r / 2)).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (hball (hsub hw)).1)
    (fun w hw => (hball (hsub hw)).2) hy hx

/-- Local bi-Lipschitz inverse of a `C^∞` map `ℂ → ℂ` with injective derivative at `a`. -/
theorem vslit_exch_local_bilipschitz_of_contDiffAt {f : ℂ → ℂ} {a : ℂ}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f a) (hinj : Function.Injective (fderiv ℝ f a)) :
    ∃ (g : ℂ → ℂ) (δ₁ δ₂ : ℝ) (K : ℝ≥0),
      0 < δ₁ ∧ 0 < δ₂ ∧ g (f a) = a ∧
      LipschitzOnWith K f (closedBall a δ₁) ∧
      LipschitzOnWith K g (closedBall (f a) δ₂) ∧
      (∀ x ∈ closedBall a δ₁, g (f x) = x) ∧
      (∀ y ∈ closedBall (f a) δ₂, g y ∈ closedBall a δ₁ ∧ f (g y) = y) := by
  have hf1 : ContDiffAt ℝ 1 f a := hf.of_le (by simp)
  have hbij : Function.Bijective (fderiv ℝ f a).toLinearMap :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
      (f := (fderiv ℝ f a).toLinearMap)).mp hinj⟩
  let A : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (fderiv ℝ f a).toLinearMap hbij).toContinuousLinearEquiv
  have df : HasFDerivAt f A.toContinuousLinearMap a :=
    (hf1.differentiableAt (by simp)).hasFDerivAt
  have nz : (1 : WithTop ℕ∞) ≠ 0 := by simp
  let e := hf1.toOpenPartialHomeomorph f df nz
  have ha : a ∈ e.source := hf1.mem_toOpenPartialHomeomorph_source df nz
  have hfa : f a ∈ e.target := e.map_source ha
  have hg1 : ContDiffAt ℝ 1 e.symm (f a) := hf1.to_localInverse df nz
  obtain ⟨r₁, hr₁, K₁, hK₁⟩ := vslit_exch_lipschitzOn_of_contDiffAt hf1
  obtain ⟨r₂, hr₂, K₂, hK₂⟩ := vslit_exch_lipschitzOn_of_contDiffAt hg1
  obtain ⟨s₁, hs₁, hsub₁⟩ := Metric.isOpen_iff.mp e.open_source a ha
  obtain ⟨s₂, hs₂, hsub₂⟩ := Metric.isOpen_iff.mp e.open_target (f a) hfa
  set δ₁ : ℝ := min r₁ (s₁ / 2)
  have hδ₁pos : 0 < δ₁ := lt_min hr₁ (half_pos hs₁)
  have hδ₁src : closedBall a δ₁ ⊆ e.source :=
    (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hs₁))).trans hsub₁
  set δ₂ : ℝ := min r₂ (min (s₂ / 2) (δ₁ / ((K₂ : ℝ) + 1)))
  have hδ₂pos : 0 < δ₂ := lt_min hr₂ (lt_min (half_pos hs₂) (div_pos hδ₁pos (by positivity)))
  have hδ₂tgt : closedBall (f a) δ₂ ⊆ e.target :=
    (closedBall_subset_ball (((min_le_right _ _).trans (min_le_left _ _)).trans_lt
      (half_lt_self hs₂))).trans hsub₂
  have hback : e.symm (f a) = a := e.left_inv ha
  refine ⟨e.symm, δ₁, δ₂, max K₁ K₂, hδ₁pos, hδ₂pos, hback,
    (hK₁.mono (closedBall_subset_closedBall (min_le_left _ _))).weaken (le_max_left _ _),
    (hK₂.mono (closedBall_subset_closedBall (min_le_left _ _))).weaken (le_max_right _ _),
    fun x hx => e.left_inv (hδ₁src hx), fun y hy => ⟨?_, e.right_inv (hδ₂tgt hy)⟩⟩
  rw [mem_closedBall, ← hback]
  have hd := hK₂.dist_le_mul y (closedBall_subset_closedBall (min_le_left _ _) hy)
    (f a) (mem_closedBall_self hr₂.le)
  have hyδ : dist y (f a) ≤ δ₂ := mem_closedBall.mp hy
  have hδ₂le : δ₂ ≤ δ₁ / ((K₂ : ℝ) + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hprod : (K₂ : ℝ) * δ₂ ≤ δ₁ := by
    have h1 : δ₂ * ((K₂ : ℝ) + 1) ≤ δ₁ := (le_div_iff₀ (by positivity)).mp hδ₂le
    nlinarith [hδ₂pos]
  exact hd.trans ((mul_le_mul_of_nonneg_left hyδ K₂.coe_nonneg).trans hprod)

/-- Equal complex exponentials with real angles differing by less than `2π` have equal angles. -/
theorem vslit_exch_exp_eq_of_abs_sub_lt {a b : ℝ}
    (hexp : exp ((a : ℂ) * I) = exp ((b : ℂ) * I)) (hlt : |a - b| < 2 * Real.pi) : a = b := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hn' : ((a : ℝ) : ℂ) * I = ((b + 2 * Real.pi * n : ℝ) : ℂ) * I := by
    rw [hn]; push_cast; ring
  have hreal : a = b + 2 * Real.pi * n := by
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hn'
  have hb := abs_lt.mp hlt
  have hlt1 : (n : ℝ) < 1 := by
    by_contra hge
    have hge' : (1 : ℝ) ≤ n := not_lt.mp hge
    have : 2 * Real.pi * 1 ≤ 2 * Real.pi * n := mul_le_mul_of_nonneg_left hge' (by positivity)
    linarith
  have hgt1 : (-1 : ℝ) < n := by
    by_contra hle
    have hle' : (n : ℝ) ≤ -1 := not_lt.mp hle
    have : 2 * Real.pi * n ≤ 2 * Real.pi * (-1) := mul_le_mul_of_nonneg_left hle' (by positivity)
    linarith
  have hn0 : n = 0 := by
    have ha : n < 1 := by exact_mod_cast hlt1
    have hb' : -1 < n := by exact_mod_cast hgt1
    omega
  rw [hn0, Int.cast_zero, mul_zero, add_zero] at hreal
  exact hreal

/-- The curved arc `{s e^{i θt(s)} : s ∈ (0, t₂)}` has zero 2D Lebesgue measure. -/
theorem vslit_exch_null_arc {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ} {t₁ t₂ : ℝ} {γ γ' : ℝ → ℂ}
    {τ₁ τ₂ ζ ψ : ℂ → ℂ} {θ : ℝ → ℝ} {wrot : ℂ} {ρ R : ℝ}
    (datum : OssermanArcDatum X z₀ t₁ γ γ' τ₁ τ₂)
    (tame : tube_arc_tame_datum z₀ t₁ γ γ' τ₁ τ₂ ζ ψ θ wrot ρ R)
    (_ht₂ : 0 < t₂) (ht₂le : t₂ ≤ t₁) :
    volume ((fun s : ℝ => (s : ℂ) * exp (((vslitRotTheta θ t₂ s : ℝ) : ℂ) * I)) '' Ioo 0 t₂) = 0 := by
  set rot : ℂ := exp (-((θ t₂ : ℝ) : ℂ) * I) with hrot
  have hrotn : ‖rot‖ = 1 := by
    rw [hrot, show -((θ t₂ : ℝ) : ℂ) * I = ((-θ t₂ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  let S : Set ℂ := {z : ℂ | z.re ∈ Ioo 0 t₂ ∧ z.im = 0}
  let f : ℂ → ℂ := fun z => rot * ζ (γ z.re)
  have hSnull : volume S = 0 := measure_mono_null (fun z hz => hz.2) tube_vslit_null_im
  have himg : (fun s : ℝ => (s : ℂ) * exp (((vslitRotTheta θ t₂ s : ℝ) : ℂ) * I)) '' Ioo 0 t₂ =
      f '' S := by
    ext w
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨(s : ℂ), ⟨by simpa using hs, Complex.ofReal_im s⟩, ?_⟩
      dsimp only [f]
      rw [Complex.ofReal_re, (tame.root_arc s ⟨hs.1.le, hs.2.le.trans ht₂le⟩).1,
        vslit_rot_theta_of_le θ hs.2.le, hrot]
      have hexp : exp (-((θ t₂ : ℝ) : ℂ) * I) * exp ((θ s : ℂ) * I) =
          exp (((θ s - θ t₂ : ℝ) : ℂ) * I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc exp (-((θ t₂ : ℝ) : ℂ) * I) * ((s : ℂ) * exp ((θ s : ℂ) * I))
          = (s : ℂ) * (exp (-((θ t₂ : ℝ) : ℂ) * I) * exp ((θ s : ℂ) * I)) := by ring
        _ = (s : ℂ) * exp (((θ s - θ t₂ : ℝ) : ℂ) * I) := by rw [hexp]
    · rintro ⟨z, ⟨hzre, _⟩, rfl⟩
      refine ⟨z.re, hzre, ?_⟩
      dsimp only [f]
      rw [(tame.root_arc z.re ⟨hzre.1.le, hzre.2.le.trans ht₂le⟩).1,
        vslit_rot_theta_of_le θ hzre.2.le, hrot]
      have hexp : exp (-((θ t₂ : ℝ) : ℂ) * I) * exp ((θ z.re : ℂ) * I) =
          exp (((θ z.re - θ t₂ : ℝ) : ℂ) * I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc (z.re : ℂ) * exp (((θ z.re - θ t₂ : ℝ) : ℂ) * I)
          = (z.re : ℂ) * (exp (-((θ t₂ : ℝ) : ℂ) * I) * exp ((θ z.re : ℂ) * I)) := by rw [hexp]
        _ = exp (-((θ t₂ : ℝ) : ℂ) * I) * ((z.re : ℂ) * exp ((θ z.re : ℂ) * I)) := by ring
  rw [himg]
  have hloc : LocallyLipschitzOn S f := by
    intro z hz
    have hs : z.re ∈ Ioo 0 t₁ := ⟨hz.1.1, hz.1.2.trans_le ht₂le⟩
    have hγ1 : ContDiffAt ℝ 1 (fun w : ℂ => γ w.re) z :=
      ((datum.smooth z.re hs).1.of_le (by simp)).comp z (contDiff_complex_re.contDiffAt.of_le (by simp))
    obtain ⟨r₁, hr₁, K₁, hK₁⟩ := vslit_exch_lipschitzOn_of_contDiffAt hγ1
    have hγmem : γ z.re ∈ ball z₀ ρ := by
      rw [tame.arc z.re]
      exact tame.inverseMaps _ (tame.polar_mem ⟨hs.1.le, hs.2.le⟩).1
    have hcont : ContinuousAt (fun w : ℂ => γ w.re) z := hγ1.continuousAt
    obtain ⟨r₂, hr₂, hball⟩ := Metric.isOpen_iff.mp isOpen_ball (γ z.re) hγmem
    obtain ⟨r₃, hr₃, hr₃mem⟩ := Metric.continuousAt_iff.mp hcont r₂ hr₂
    set r : ℝ := min r₁ (r₃ / 2)
    have hr : 0 < r := lt_min hr₁ (half_pos hr₃)
    refine ⟨(3 / 2 : ℝ≥0) * K₁, ball z r, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hr)), ?_⟩
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    have ha' : a ∈ closedBall z r₁ :=
      (ball_subset_closedBall (ball_subset_ball (min_le_left _ _) ha))
    have hb' : b ∈ closedBall z r₁ :=
      (ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hb))
    have haρ : γ a.re ∈ ball z₀ ρ := hball (hr₃mem (lt_of_lt_of_le (mem_ball.mp ha)
      ((min_le_right _ _).trans (half_lt_self hr₃).le)))
    have hbρ : γ b.re ∈ ball z₀ ρ := hball (hr₃mem (lt_of_lt_of_le (mem_ball.mp hb)
      ((min_le_right _ _).trans (half_lt_self hr₃).le)))
    rw [dist_eq_norm, dist_eq_norm]
    dsimp only [f]
    rw [← mul_sub, norm_mul, hrotn, one_mul]
    have hζ := (tame.root_dist haρ hbρ).1
    have hγd := hK₁.dist_le_mul a ha' b hb'
    rw [dist_eq_norm, dist_eq_norm] at hγd
    have h32 : ((3 / 2 : ℝ≥0) : ℝ) = 3 / 2 := by norm_num
    rw [NNReal.coe_mul, h32, mul_assoc]
    exact hζ.trans (mul_le_mul_of_nonneg_left hγd (by positivity))
  exact hloc.addHaar_image_eq_zero rfl hSnull

/-- `tubeVSlitQuarter` has a `4`-Lipschitz two-sided inverse on the open first quadrant. -/
theorem vslit_exch_quarter_inv :
    ∃ qInv : ℂ → ℂ,
      (∀ w : ℂ, 0 < w.re → 0 < w.im →
        0 < (qInv w).re ∧ 0 < (qInv w).im ∧ tubeVSlitQuarter (qInv w) = w) ∧
      (∀ s : ℂ, 0 < s.re → 0 < s.im → qInv (tubeVSlitQuarter s) = s) ∧
      LipschitzOnWith 4 qInv {w : ℂ | 0 < w.re ∧ 0 < w.im} := by
  classical
  let qInv : ℂ → ℂ := fun w =>
    if h : 0 < w.re ∧ 0 < w.im then Classical.choose (tube_vslit_quarter_surj h.1 h.2) else 0
  have hspec : ∀ w : ℂ, 0 < w.re → 0 < w.im →
      0 < (qInv w).re ∧ 0 < (qInv w).im ∧ tubeVSlitQuarter (qInv w) = w := by
    intro w hr hi
    have h : 0 < w.re ∧ 0 < w.im := ⟨hr, hi⟩
    simp only [qInv, dite_eq_left h]
    exact Classical.choose_spec (tube_vslit_quarter_surj hr hi)
  have hleft : ∀ s : ℂ, 0 < s.re → 0 < s.im → qInv (tubeVSlitQuarter s) = s := by
    intro s hr hi
    have hpos := tube_vslit_quarter_pos hr hi
    obtain ⟨hr', hi', heq⟩ := hspec (tubeVSlitQuarter s) hpos.1 hpos.2
    have hrev := tube_vslit_quarter_reverse (s := qInv (tubeVSlitQuarter s)) (s' := s)
      ⟨hr'.le, hi'.le⟩ ⟨hr.le, hi.le⟩
    rw [heq, sub_self, norm_zero, mul_zero] at hrev
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hrev)
  have hlip : LipschitzOnWith 4 qInv {w : ℂ | 0 < w.re ∧ 0 < w.im} := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    obtain ⟨har, hai, hae⟩ := hspec a ha.1 ha.2
    obtain ⟨hbr, hbi, hbe⟩ := hspec b hb.1 hb.2
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
    have hrev := tube_vslit_quarter_reverse (s := qInv a) (s' := qInv b)
      ⟨har.le, hai.le⟩ ⟨hbr.le, hbi.le⟩
    rwa [hae, hbe] at hrev
  exact ⟨qInv, hspec, hleft, hlip⟩

end LocalDiff

/-! ### Fold factorization in the three cases -/

section FoldCases

/-- Rotation factor `e^{-i θ(t₂)}`. -/
def vslitExchRot (θ : ℝ → ℝ) (t₂ : ℝ) : ℂ := exp (-((θ t₂ : ℝ) : ℂ) * I)

/-- Inverse rotation factor `e^{i θ(t₂)}`. -/
def vslitExchRotInv (θ : ℝ → ℝ) (t₂ : ℝ) : ℂ := exp (((θ t₂ : ℝ) : ℂ) * I)

/-- Retracted and rotated map `U₀` in the `λ`-plane. -/
def vslitExchU0 {M : Type*} (u : ℂ → M) (ψ : ℂ → ℂ) (θ : ℝ → ℝ) (t₂ R : ℝ) (lam : ℂ) : M :=
  u (ψ (vslitExchRotInv θ t₂ * vslitExchRetract R lam))

/-- Straightening map `F z = vslitRotScaleInv α t₂ (e^{-i θ(t₂)} * ζ z)`. -/
def vslitExchF (ζ : ℂ → ℂ) (θ : ℝ → ℝ) (α t₂ : ℝ) (z : ℂ) : ℂ :=
  vslitRotScaleInv α t₂ (vslitExchRot θ t₂ * ζ z)

/-- The V-slit exchange competitor `v z = vslitRotComp U₀ wrot α θt t₂ (F z)`. -/
def vslitExchV {M : Type*} (u : ℂ → M) (ζ ψ : ℂ → ℂ) (θ : ℝ → ℝ) (wrot : ℂ)
    (α t₂ R : ℝ) (z : ℂ) : M :=
  vslitRotComp (vslitExchU0 u ψ θ t₂ R) wrot α (vslitRotTheta θ t₂) t₂ (vslitExchF ζ θ α t₂ z)

/-- **Case 1a (`θt s₀ > 0`):** fold chart in open Quadrant 1 around `τ₁ s₀`. -/
theorem vslit_exch_fold_nonconst_pos {M : Type*} {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ}
    {t₁ t₂ r_surg : ℝ} {γ γ' : ℝ → ℂ} {τ₁ τ₂ ζ ψ : ℂ → ℂ} {θ : ℝ → ℝ} {wrot : ℂ} {ρ R α : ℝ}
    {u : ℂ → M}
    (datum : OssermanArcDatum X z₀ t₁ γ γ' τ₁ τ₂)
    (tame : tube_arc_tame_datum z₀ t₁ γ γ' τ₁ τ₂ ζ ψ θ wrot ρ R)
    (hα0 : 0 < α) (hα2 : α < 2 * Real.pi) (hwexp : exp ((α : ℂ) * I) = wrot)
    (ht₂ : 0 < t₂) (ht₂le : t₂ ≤ t₁) (_hr_surg : 0 < r_surg)
    (hr_ρ : r_surg < ρ) (hr_R : 3 * t₂ < R) (hr_ball : 6 * t₂ < r_surg)
    (hζ_R : ∀ z ∈ closedBall z₀ r_surg, ζ z ∈ closedBall (0 : ℂ) R)
    (hsmall : ∀ s : ℝ, 0 ≤ s → |vslitRotTheta θ t₂ s| < min (α / 4) ((2 * Real.pi - α) / 4))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo 0 t₂) (hθpos : 0 < vslitRotTheta θ t₂ s₀) :
    ∃ (p : ℂ) (ρ₀ : ℝ) (ψf φf : ℂ → ℂ) (Kψ : ℝ≥0),
      0 < ρ₀ ∧ 0 < Kψ ∧
      closedBall p ρ₀ ⊆ ball z₀ r_surg ∧
      (LipschitzWith Kψ ψf ∧ LipschitzWith Kψ φf ∧ ψf p = 0 ∧
        (∀ z ∈ closedBall p ρ₀, φf (ψf z) = z) ∧
        ball (0 : ℂ) (ρ₀ / Kψ) ⊆ ψf '' ball p ρ₀) ∧
      ∀ z ∈ closedBall p ρ₀,
        vslitExchV u ζ ψ θ wrot α t₂ R z =
          if 0 ≤ (ψf z).im then u (τ₁ (s₀ + ψf z)) else u (τ₂ (s₀ + ψf z)) := by
  obtain ⟨rot, hrot_def⟩ : ∃ c : ℂ, c = vslitExchRot θ t₂ := ⟨_, rfl⟩
  obtain ⟨rotInv, hrotInv_def⟩ : ∃ c : ℂ, c = vslitExchRotInv θ t₂ := ⟨_, rfl⟩
  obtain ⟨θt, hθt_def⟩ : ∃ f : ℝ → ℝ, f = vslitRotTheta θ t₂ := ⟨_, rfl⟩
  obtain ⟨U₀, hU₀_def⟩ : ∃ f : ℂ → M, f = vslitExchU0 u ψ θ t₂ R := ⟨_, rfl⟩
  obtain ⟨F, hF_def⟩ : ∃ f : ℂ → ℂ, f = vslitExchF ζ θ α t₂ := ⟨_, rfl⟩
  have hrot_mul : rot * rotInv = 1 := by
    rw [hrot_def, hrotInv_def, vslitExchRot, vslitExchRotInv, ← Complex.exp_add]; simp
  have hrotInv_mul : rotInv * rot = 1 := by rw [mul_comm, hrot_mul]
  have hrotn : ‖rot‖ = 1 := by
    rw [hrot_def, vslitExchRot, show -((θ t₂ : ℝ) : ℂ) * I = ((-θ t₂ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hrotInvn : ‖rotInv‖ = 1 := by
    rw [hrotInv_def, vslitExchRotInv]; exact Complex.norm_exp_ofReal_mul_I (θ t₂)
  obtain ⟨Ks, hKs⟩ := vslit_rot_scale_lipschitz hα0 hα2 ht₂
  obtain ⟨Ki, hKi⟩ := vslit_rot_scaleInv_lipschitz hα0 hα2 ht₂
  obtain ⟨qInv, hqInv_spec, hqInv_left, hqInv_lip⟩ := vslit_exch_quarter_inv
  -- Target point `w₀` in open Quadrant 1 ∩ `ball 0 1`
  obtain ⟨lam₀, hlam₀⟩ : ∃ c : ℂ, c = (s₀ : ℂ) * exp (((θt s₀ : ℝ) : ℂ) * I) := ⟨_, rfl⟩
  have hθpos' : 0 < θt s₀ := by rw [hθt_def]; exact hθpos
  have hθ₀_lt : θt s₀ < α / 4 := by
    have h1 := (hsmall s₀ hs₀.1.le).trans_le (min_le_left _ _)
    rw [← hθt_def] at h1
    rwa [abs_of_pos hθpos'] at h1
  obtain ⟨β₀, hβ₀⟩ : ∃ x : ℝ, x = Real.pi / α * θt s₀ := ⟨_, rfl⟩
  have hβ₀_pos : 0 < β₀ := by rw [hβ₀]; exact mul_pos (div_pos Real.pi_pos hα0) hθpos'
  have hβ₀_lt : β₀ < Real.pi / 4 := by
    rw [hβ₀]
    have h1 := mul_lt_mul_of_pos_left hθ₀_lt (div_pos Real.pi_pos hα0)
    rwa [vslit_rot_div_mul_div_four hα0.ne'] at h1
  obtain ⟨w₀, hw₀⟩ : ∃ c : ℂ, c = ((s₀ / t₂ : ℝ) : ℂ) * exp ((β₀ : ℂ) * I) := ⟨_, rfl⟩
  have hw₀_re : 0 < w₀.re := by
    rw [hw₀, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    exact mul_pos (div_pos hs₀.1 ht₂)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  have hw₀_im : 0 < w₀.im := by
    rw [hw₀, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    exact mul_pos (div_pos hs₀.1 ht₂)
      (Real.sin_pos_of_pos_of_lt_pi hβ₀_pos (by linarith [Real.pi_pos]))
  have hw₀_norm : ‖w₀‖ = s₀ / t₂ := by
    rw [hw₀, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hs₀.1.le ht₂.le)]
  have hw₀_lt1 : ‖w₀‖ < 1 := by rw [hw₀_norm, div_lt_one ht₂]; exact hs₀.2
  have hw₀_scale : vslitRotScale α t₂ w₀ = lam₀ := by
    have harg : Complex.arg w₀ = β₀ := by
      rw [hw₀]
      exact vslit_chart_arg_of_polar (div_pos hs₀.1 ht₂) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])
    rw [vslitRotScale, vslit_chart_sector_upper α hw₀_im.le, hw₀_norm, harg, hβ₀,
      vslit_rot_div_mul_inv_div hα0.ne' Real.pi_ne_zero, hlam₀]
    have htC : (t₂ : ℂ) ≠ 0 := by exact_mod_cast ht₂.ne'
    push_cast; field_simp [htC]
  -- Preimage `sstar` of `w₀` under `tubeVSlitQuarter`
  obtain ⟨sstar, hsstar⟩ : ∃ c : ℂ, c = qInv w₀ := ⟨_, rfl⟩
  obtain ⟨hsstar_re, hsstar_im, hsstar_eq⟩ := hqInv_spec w₀ hw₀_re hw₀_im
  rw [← hsstar] at hsstar_re hsstar_im hsstar_eq
  have hsstar_lt3 : ‖sstar‖ < 3 := by
    by_contra hge
    have hfix := tube_vslit_quarter_of_three_le ⟨hsstar_re.le, hsstar_im.le⟩ (not_lt.mp hge)
    rw [hsstar_eq] at hfix
    linarith [show ‖w₀‖ < 1 from hw₀_lt1, show 3 ≤ ‖sstar‖ from not_lt.mp hge,
      congrArg norm hfix]
  -- Base point `p` in `ball z₀ r_surg`
  obtain ⟨p, hp⟩ : ∃ c : ℂ, c = ψ (rotInv * vslitRotScale α t₂ sstar) := ⟨_, rfl⟩
  have hp_lam_norm : ‖rotInv * vslitRotScale α t₂ sstar‖ < 3 * t₂ := by
    rw [norm_mul, hrotInvn, one_mul, vslit_rot_scale_norm α ht₂.le]
    nlinarith only [ht₂, hsstar_lt3]
  have hp_lam_R : rotInv * vslitRotScale α t₂ sstar ∈ closedBall (0 : ℂ) R :=
    mem_closedBall_zero_iff.mpr (hp_lam_norm.le.trans hr_R.le)
  have hp_ball : p ∈ ball z₀ r_surg := by
    rw [mem_ball, dist_eq_norm, hp]
    exact (tame.inverseNear _ hp_lam_R).trans_lt (by linarith only [hp_lam_norm, hr_ball])
  have hF_apply : ∀ z, F z = vslitRotScaleInv α t₂ (rot * ζ z) := fun z => by
    rw [hF_def, vslitExchF, ← hrot_def]
  have hFp : F p = sstar := by
    rw [hF_apply, hp, tame.inverseRight _ hp_lam_R, ← mul_assoc, hrot_mul, one_mul,
      vslit_rot_scale_left_inv hα0 hα2 ht₂]
  -- Local inverse of `τ₁` at `s₀`
  have hs₀_real : ((s₀ : ℂ)).re = s₀ := Complex.ofReal_re s₀
  have hτ₁_sm := datum.chart_smooth (s₀ : ℂ) (by rw [hs₀_real]; exact hs₀.1)
    (by rw [hs₀_real]; exact hs₀.2.trans_le ht₂le)
  obtain ⟨τ₁Inv, δ₁, δ₂, Kτ, hδ₁, hδ₂, hτInv_at, hτ₁_lip, hτInv_lip, hτInv_left, hτInv_right⟩ :=
    vslit_exch_local_bilipschitz_of_contDiffAt hτ₁_sm.1 hτ₁_sm.2.2.1
  have hτ₁_s₀ : τ₁ (s₀ : ℂ) = ψ (rotInv * lam₀) := by
    rw [(datum.chart_real s₀).1, tame.arc s₀, branchPolar, hlam₀]
    congr 1
    rw [hθt_def, vslit_rot_theta_of_le θ hs₀.2.le]
    have hexp : rotInv * exp (((θ s₀ - θ t₂ : ℝ) : ℂ) * I) = exp ((θ s₀ : ℂ) * I) := by
      rw [hrotInv_def, vslitExchRotInv, ← Complex.exp_add]; congr 1; push_cast; ring
    calc (s₀ : ℂ) * exp ((θ s₀ : ℂ) * I)
        = (s₀ : ℂ) * (rotInv * exp (((θ s₀ - θ t₂ : ℝ) : ℂ) * I)) := by rw [hexp]
      _ = rotInv * ((s₀ : ℂ) * exp (((θ s₀ - θ t₂ : ℝ) : ℂ) * I)) := by ring
  -- Define local chart `ψ₀` and inverse `φ₀`
  obtain ⟨Qmap, hQmap_def⟩ : ∃ f : ℂ → ℂ,
      f = fun z => ψ (rotInv * vslitRotScale α t₂ (tubeVSlitQuarter (F z))) := ⟨_, rfl⟩
  obtain ⟨ψ₀, hψ₀_def⟩ : ∃ f : ℂ → ℂ, f = fun z => τ₁Inv (Qmap z) - (s₀ : ℂ) := ⟨_, rfl⟩
  obtain ⟨φ₀, hφ₀_def⟩ : ∃ f : ℂ → ℂ, f = fun y =>
      ψ (rotInv * vslitRotScale α t₂ (qInv (F (τ₁ ((s₀ : ℂ) + y))))) := ⟨_, rfl⟩
  have hQp : Qmap p = τ₁ (s₀ : ℂ) := by
    rw [hQmap_def]; dsimp only; rw [hFp, hsstar_eq, hw₀_scale, hτ₁_s₀]
  have hψ₀p : ψ₀ p = 0 := by rw [hψ₀_def]; dsimp only; rw [hQp, hτInv_at, sub_self]
  have hφ₀0 : φ₀ 0 = p := by
    rw [hφ₀_def]; dsimp only
    rw [add_zero, hF_apply, hτ₁_s₀]
    have hlamR : rotInv * lam₀ ∈ closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, norm_mul, hrotInvn, one_mul, hlam₀, norm_mul,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hs₀.1.le]
      linarith [hs₀.2]
    rw [tame.inverseRight _ hlamR, ← mul_assoc, hrot_mul, one_mul, ← hw₀_scale,
      vslit_rot_scale_left_inv hα0 hα2 ht₂, ← hsstar, ← hp]
  -- Choose a small radius `ρ₁` around `p` keeping `F z ∈ O₁ ∩ ball 0 3`, `W z ∈ O₁ ∩ ball 0 1`, `Qmap z ∈ closedBall (τ₁ s₀) δ₂`
  have hdist_p : 0 < r_surg - dist p z₀ := sub_pos.mpr (mem_ball.mp hp_ball)
  obtain ⟨η_s, hη_s_def⟩ : ∃ x : ℝ, x = min sstar.re (min sstar.im (3 - ‖sstar‖)) / 2 := ⟨_, rfl⟩
  have hη_s : 0 < η_s := by
    rw [hη_s_def]; exact half_pos (lt_min hsstar_re (lt_min hsstar_im (sub_pos.mpr hsstar_lt3)))
  have hη_re : η_s < sstar.re := by
    have : η_s ≤ sstar.re / 2 := by rw [hη_s_def]; exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith
  have hη_im : η_s < sstar.im := by
    have : η_s ≤ sstar.im / 2 := by
      rw [hη_s_def]; exact div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
    linarith
  have hη_3 : η_s < 3 - ‖sstar‖ := by
    have : η_s ≤ (3 - ‖sstar‖) / 2 := by
      rw [hη_s_def]; exact div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
    linarith
  obtain ⟨η_w, hη_w_def⟩ : ∃ x : ℝ, x = min w₀.re (min w₀.im (1 - ‖w₀‖)) / 2 := ⟨_, rfl⟩
  have hη_w : 0 < η_w := by
    rw [hη_w_def]; exact half_pos (lt_min hw₀_re (lt_min hw₀_im (sub_pos.mpr hw₀_lt1)))
  have hηw_re : η_w < w₀.re := by
    have : η_w ≤ w₀.re / 2 := by rw [hη_w_def]; exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith
  have hηw_im : η_w < w₀.im := by
    have : η_w ≤ w₀.im / 2 := by
      rw [hη_w_def]; exact div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
    linarith
  have hηw_1 : η_w < 1 - ‖w₀‖ := by
    have : η_w ≤ (1 - ‖w₀‖) / 2 := by
      rw [hη_w_def]; exact div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
    linarith
  obtain ⟨KF, hKF_def⟩ : ∃ K : ℝ≥0, K = Ki * (3 / 2 : ℝ≥0) := ⟨_, rfl⟩
  have hF_lip : LipschitzOnWith KF F (closedBall z₀ r_surg) := by
    rw [hKF_def]
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    have haρ : a ∈ ball z₀ ρ := (closedBall_subset_ball hr_ρ) ha
    have hbρ : b ∈ ball z₀ ρ := (closedBall_subset_ball hr_ρ) hb
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mul, hF_apply, hF_apply]
    have h1 := hKi.dist_le_mul (rot * ζ a) (rot * ζ b)
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hrotn, one_mul] at h1
    have h2 := (tame.root_dist haρ hbρ).1
    have h32 : ((3 / 2 : ℝ≥0) : ℝ) = 3 / 2 := by norm_num
    rw [h32, mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 Ki.coe_nonneg)
  obtain ⟨ρ₁, hρ₁_def⟩ : ∃ r : ℝ, r = min ((r_surg - dist p z₀) / 2)
    (min (η_s / ((KF : ℝ) + 1))
      (min (η_w / (3 * ((KF : ℝ) + 1)))
        (min (δ₂ / (6 * (Ks : ℝ) * ((KF : ℝ) + 1) + 1))
          (min (s₀ / 2) (min ((t₂ - s₀) / 2) (min (θt s₀ / 2) (α / 8))) /
            ((Kτ : ℝ) * (6 * (Ks : ℝ) * ((KF : ℝ) + 1)) + 1))))) := ⟨_, rfl⟩
  have hρ₁ : 0 < ρ₁ := by
    rw [hρ₁_def]
    have h1 : 0 < (r_surg - dist p z₀) / 2 := half_pos hdist_p
    have h2 : 0 < η_s / ((KF : ℝ) + 1) := div_pos hη_s (by positivity)
    have h3 : 0 < η_w / (3 * ((KF : ℝ) + 1)) := div_pos hη_w (by positivity)
    have h4 : 0 < δ₂ / (6 * (Ks : ℝ) * ((KF : ℝ) + 1) + 1) := div_pos hδ₂ (by positivity)
    have h5 : 0 < min (s₀ / 2) (min ((t₂ - s₀) / 2) (min (θt s₀ / 2) (α / 8))) /
        ((Kτ : ℝ) * (6 * (Ks : ℝ) * ((KF : ℝ) + 1)) + 1) :=
      div_pos (lt_min (half_pos hs₀.1) (lt_min (half_pos (sub_pos.mpr hs₀.2))
        (lt_min (half_pos hθpos') (by positivity)))) (by positivity)
    exact lt_min h1 (lt_min h2 (lt_min h3 (lt_min h4 h5)))
  have hρ₁_1 : ρ₁ ≤ (r_surg - dist p z₀) / 2 := by rw [hρ₁_def]; exact min_le_left _ _
  have hρ₁_2 : ρ₁ ≤ η_s / ((KF : ℝ) + 1) := by
    rw [hρ₁_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hρ₁_3 : ρ₁ ≤ η_w / (3 * ((KF : ℝ) + 1)) := by
    rw [hρ₁_def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ₁_4 : ρ₁ ≤ δ₂ / (6 * (Ks : ℝ) * ((KF : ℝ) + 1) + 1) := by
    rw [hρ₁_def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ₁_5 : ρ₁ ≤ min (s₀ / 2) (min ((t₂ - s₀) / 2) (min (θt s₀ / 2) (α / 8))) /
      ((Kτ : ℝ) * (6 * (Ks : ℝ) * ((KF : ℝ) + 1)) + 1) := by
    rw [hρ₁_def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsub_surg : closedBall p ρ₁ ⊆ ball z₀ r_surg := by
    intro z hz
    rw [mem_ball]
    have h1 : dist z p ≤ (r_surg - dist p z₀) / 2 := (mem_closedBall.mp hz).trans hρ₁_1
    linarith [dist_triangle z p z₀]
  -- Properties on `closedBall p ρ₁`
  have hF_near : ∀ z ∈ closedBall p ρ₁,
      ‖F z - sstar‖ ≤ η_s ∧ 0 < (F z).re ∧ 0 < (F z).im ∧ ‖F z‖ < 3 := by
    intro z hz
    have hd := hF_lip.dist_le_mul z (ball_subset_closedBall (hsub_surg hz))
      p (ball_subset_closedBall hp_ball)
    rw [hFp, dist_eq_norm, dist_eq_norm] at hd
    have hzρ : ‖z - p‖ ≤ η_s / ((KF : ℝ) + 1) := (mem_closedBall_iff_norm.mp hz).trans hρ₁_2
    have hle : ‖F z - sstar‖ ≤ η_s := by
      have h1 : (KF : ℝ) * (η_s / ((KF : ℝ) + 1)) ≤ η_s := by
        calc (KF : ℝ) * (η_s / ((KF : ℝ) + 1))
            ≤ ((KF : ℝ) + 1) * (η_s / ((KF : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = η_s := mul_div_cancel₀ _ (by positivity)
      exact hd.trans ((mul_le_mul_of_nonneg_left hzρ KF.coe_nonneg).trans h1)
    have hre_d := Complex.abs_re_le_norm (F z - sstar)
    rw [Complex.sub_re] at hre_d
    have him_d := Complex.abs_im_le_norm (F z - sstar)
    rw [Complex.sub_im] at him_d
    have hn_d := norm_sub_norm_le (F z) sstar
    refine ⟨hle, by linarith [(abs_le.mp (hre_d.trans hle)).1],
      by linarith [(abs_le.mp (him_d.trans hle)).1], by linarith⟩
  have hW_near : ∀ z ∈ closedBall p ρ₁,
      ‖tubeVSlitQuarter (F z) - w₀‖ ≤ η_w ∧
      0 < (tubeVSlitQuarter (F z)).re ∧ 0 < (tubeVSlitQuarter (F z)).im ∧
      ‖tubeVSlitQuarter (F z)‖ < 1 := by
    intro z hz
    obtain ⟨_, hre, him, _⟩ := hF_near z hz
    have hq := tube_vslit_quarter_lipschitz ⟨hre.le, him.le⟩ ⟨hsstar_re.le, hsstar_im.le⟩
    rw [hsstar_eq] at hq
    have hd := hF_lip.dist_le_mul z (ball_subset_closedBall (hsub_surg hz))
      p (ball_subset_closedBall hp_ball)
    rw [hFp, dist_eq_norm, dist_eq_norm] at hd
    have hzρ : ‖z - p‖ ≤ η_w / (3 * ((KF : ℝ) + 1)) := (mem_closedBall_iff_norm.mp hz).trans hρ₁_3
    have hle : ‖tubeVSlitQuarter (F z) - w₀‖ ≤ η_w := by
      have h1 : 3 * (KF : ℝ) * (η_w / (3 * ((KF : ℝ) + 1))) ≤ η_w := by
        calc 3 * (KF : ℝ) * (η_w / (3 * ((KF : ℝ) + 1)))
            ≤ 3 * ((KF : ℝ) + 1) * (η_w / (3 * ((KF : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = η_w := mul_div_cancel₀ _ (by positivity)
      calc ‖tubeVSlitQuarter (F z) - w₀‖ ≤ 3 * ‖F z - sstar‖ := hq
        _ ≤ 3 * ((KF : ℝ) * ‖z - p‖) := mul_le_mul_of_nonneg_left hd (by norm_num)
        _ = 3 * (KF : ℝ) * ‖z - p‖ := by ring
        _ ≤ 3 * (KF : ℝ) * (η_w / (3 * ((KF : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hzρ (by positivity)
        _ ≤ η_w := h1
    have hre_d := Complex.abs_re_le_norm (tubeVSlitQuarter (F z) - w₀)
    rw [Complex.sub_re] at hre_d
    have him_d := Complex.abs_im_le_norm (tubeVSlitQuarter (F z) - w₀)
    rw [Complex.sub_im] at him_d
    have hn_d := norm_sub_norm_le (tubeVSlitQuarter (F z)) w₀
    refine ⟨hle, by linarith [(abs_le.mp (hre_d.trans hle)).1],
      by linarith [(abs_le.mp (him_d.trans hle)).1], by linarith⟩
  have hQ_lip : LipschitzOnWith (2 * Ks * (3 * KF)) Qmap (closedBall p ρ₁) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    obtain ⟨_, har, hai, _⟩ := hF_near a ha
    obtain ⟨_, hbr, hbi, _⟩ := hF_near b hb
    obtain ⟨_, _, _, haw⟩ := hW_near a ha
    obtain ⟨_, _, _, hbw⟩ := hW_near b hb
    have haR : rotInv * vslitRotScale α t₂ (tubeVSlitQuarter (F a)) ∈ closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, norm_mul, hrotInvn, one_mul, vslit_rot_scale_norm α ht₂.le]
      nlinarith only [ht₂, hr_R, haw]
    have hbR : rotInv * vslitRotScale α t₂ (tubeVSlitQuarter (F b)) ∈ closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, norm_mul, hrotInvn, one_mul, vslit_rot_scale_norm α ht₂.le]
      nlinarith only [ht₂, hr_R, hbw]
    rw [dist_eq_norm, dist_eq_norm, hQmap_def]
    dsimp only
    have h1 := tame.inverse_dist haR hbR
    rw [← mul_sub, norm_mul, hrotInvn, one_mul] at h1
    have h2 := hKs.dist_le_mul (tubeVSlitQuarter (F a)) (tubeVSlitQuarter (F b))
    rw [dist_eq_norm, dist_eq_norm] at h2
    have h3 := tube_vslit_quarter_lipschitz ⟨har.le, hai.le⟩ ⟨hbr.le, hbi.le⟩
    have h4 := hF_lip.dist_le_mul a (ball_subset_closedBall (hsub_surg ha))
      b (ball_subset_closedBall (hsub_surg hb))
    rw [dist_eq_norm, dist_eq_norm] at h4
    push_cast
    calc ‖ψ (rotInv * vslitRotScale α t₂ (tubeVSlitQuarter (F a))) -
          ψ (rotInv * vslitRotScale α t₂ (tubeVSlitQuarter (F b)))‖
        ≤ 2 * ‖vslitRotScale α t₂ (tubeVSlitQuarter (F a)) -
            vslitRotScale α t₂ (tubeVSlitQuarter (F b))‖ := h1
      _ ≤ 2 * ((Ks : ℝ) * ‖tubeVSlitQuarter (F a) - tubeVSlitQuarter (F b)‖) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ ≤ 2 * ((Ks : ℝ) * (3 * ‖F a - F b‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 Ks.coe_nonneg) (by norm_num)
      _ ≤ 2 * ((Ks : ℝ) * (3 * ((KF : ℝ) * ‖a - b‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h4 (by norm_num)) Ks.coe_nonneg) (by norm_num)
      _ = 2 * (Ks : ℝ) * (3 * (KF : ℝ)) * ‖a - b‖ := by ring
  have hQ_mem : ∀ z ∈ closedBall p ρ₁, Qmap z ∈ closedBall (τ₁ (s₀ : ℂ)) δ₂ := by
    intro z hz
    rw [mem_closedBall, ← hQp]
    have hd := hQ_lip.dist_le_mul z hz p (mem_closedBall_self hρ₁.le)
    have hzρ : dist z p ≤ δ₂ / (6 * (Ks : ℝ) * ((KF : ℝ) + 1) + 1) :=
      (mem_closedBall.mp hz).trans hρ₁_4
    have hcoeff : ((2 * Ks * (3 * KF) : ℝ≥0) : ℝ) ≤ 6 * (Ks : ℝ) * ((KF : ℝ) + 1) + 1 := by
      simp only [NNReal.coe_mul, NNReal.coe_ofNat]; nlinarith only [Ks.coe_nonneg, KF.coe_nonneg]
    calc dist (Qmap z) (Qmap p)
        ≤ ((2 * Ks * (3 * KF) : ℝ≥0) : ℝ) * dist z p := hd
      _ ≤ (6 * (Ks : ℝ) * ((KF : ℝ) + 1) + 1) * (δ₂ / (6 * (Ks : ℝ) * ((KF : ℝ) + 1) + 1)) :=
          mul_le_mul hcoeff hzρ dist_nonneg (by positivity)
      _ = δ₂ := mul_div_cancel₀ _ (by positivity)
  have hψ₀_lip : LipschitzOnWith (Kτ * (2 * Ks * (3 * KF))) ψ₀ (closedBall p ρ₁) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    rw [dist_eq_norm, dist_eq_norm, hψ₀_def]
    dsimp only
    rw [sub_sub_sub_cancel_right]
    have h1 := hτInv_lip.dist_le_mul (Qmap a) (hQ_mem a ha) (Qmap b) (hQ_mem b hb)
    have h2 := hQ_lip.dist_le_mul a ha b hb
    rw [dist_eq_norm, dist_eq_norm] at h1 h2
    rw [NNReal.coe_mul, mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 Kτ.coe_nonneg)
  -- Choose `δ_y > 0` for `φ₀` on `closedBall 0 δ_y`
  have hτ₁_at_mem : ∀ y : ℂ, ‖y‖ ≤ min δ₁ (min (s₀ / 2) ((t₂ - s₀) / 2)) →
      τ₁ ((s₀ : ℂ) + y) ∈ ball z₀ r_surg := by
    intro y hy
    have hre : 0 < ((s₀ : ℂ) + y).re ∧ ((s₀ : ℂ) + y).re < t₂ := by
      have hre_d := Complex.abs_re_le_norm y
      have hy_s0 : ‖y‖ ≤ s₀ / 2 := hy.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hy_t2 : ‖y‖ ≤ (t₂ - s₀) / 2 := hy.trans ((min_le_right _ _).trans (min_le_right _ _))
      simp only [Complex.add_re, Complex.ofReal_re]
      exact ⟨by linarith only [(abs_le.mp (hre_d.trans hy_s0)).1, hs₀.1],
        by linarith only [(abs_le.mp (hre_d.trans hy_t2)).2, hs₀.2]⟩
    have hnear := (datum.chart_near ((s₀ : ℂ) + y) hre.1 (hre.2.trans_le ht₂le)).1
    rw [mem_ball]
    linarith only [hnear, hre.2, hr_ball, ht₂]
  obtain ⟨δ_y, hδ_y_def⟩ : ∃ x : ℝ, x = min δ₁ (min (s₀ / 2) (min ((t₂ - s₀) / 2)
    (min (η_w / ((KF : ℝ) * (Kτ : ℝ) + 1)) (ρ₁ / (2 * (Ks : ℝ) * 4 * (KF : ℝ) * (Kτ : ℝ) + 1))))) := ⟨_, rfl⟩
  have hδ_y : 0 < δ_y := by
    rw [hδ_y_def]
    exact lt_min hδ₁ (lt_min (half_pos hs₀.1) (lt_min (half_pos (sub_pos.mpr hs₀.2))
      (lt_min (div_pos hη_w (by positivity)) (div_pos hρ₁ (by positivity)))))
  have hδ_y_1 : δ_y ≤ δ₁ := by rw [hδ_y_def]; exact min_le_left _ _
  have hδ_y_sub : δ_y ≤ min δ₁ (min (s₀ / 2) ((t₂ - s₀) / 2)) := by
    rw [hδ_y_def]; exact min_le_min le_rfl (min_le_min le_rfl (min_le_left _ _))
  have hδ_y_η : δ_y ≤ η_w / ((KF : ℝ) * (Kτ : ℝ) + 1) := by
    rw [hδ_y_def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_y_ρ : δ_y ≤ ρ₁ / (2 * (Ks : ℝ) * 4 * (KF : ℝ) * (Kτ : ℝ) + 1) := by
    rw [hδ_y_def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hFτ_near : ∀ y ∈ closedBall (0 : ℂ) δ_y,
      ‖F (τ₁ ((s₀ : ℂ) + y)) - w₀‖ ≤ η_w ∧
      0 < (F (τ₁ ((s₀ : ℂ) + y))).re ∧
      0 < (F (τ₁ ((s₀ : ℂ) + y))).im := by
    intro y hy
    have hyn : ‖y‖ ≤ δ_y := mem_closedBall_zero_iff.mp hy
    have hyτ : (s₀ : ℂ) + y ∈ closedBall (s₀ : ℂ) δ₁ := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact hyn.trans hδ_y_1
    have hmem : τ₁ ((s₀ : ℂ) + y) ∈ ball z₀ r_surg := hτ₁_at_mem y (hyn.trans hδ_y_sub)
    have hmem0 : τ₁ (s₀ : ℂ) ∈ ball z₀ r_surg := by
      have h0 := hτ₁_at_mem 0 (by
        rw [norm_zero]
        exact le_min hδ₁.le (le_min (half_pos hs₀.1).le (half_pos (sub_pos.mpr hs₀.2)).le))
      simpa using h0
    have hF0 : F (τ₁ (s₀ : ℂ)) = w₀ := by
      rw [hF_apply, hτ₁_s₀]
      have hlamR : rotInv * lam₀ ∈ closedBall (0 : ℂ) R := by
        rw [mem_closedBall_zero_iff, norm_mul, hrotInvn, one_mul, hlam₀, norm_mul,
          Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hs₀.1.le]
        linarith [hs₀.2]
      rw [tame.inverseRight _ hlamR, ← mul_assoc, hrot_mul, one_mul, ← hw₀_scale,
        vslit_rot_scale_left_inv hα0 hα2 ht₂]
    have h1 := hF_lip.dist_le_mul (τ₁ ((s₀ : ℂ) + y)) (ball_subset_closedBall hmem)
      (τ₁ (s₀ : ℂ)) (ball_subset_closedBall hmem0)
    have h2 := hτ₁_lip.dist_le_mul ((s₀ : ℂ) + y) hyτ (s₀ : ℂ) (mem_closedBall_self hδ₁.le)
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at h2
    rw [hF0, dist_eq_norm, dist_eq_norm] at h1
    have hy_η : ‖y‖ ≤ η_w / ((KF : ℝ) * (Kτ : ℝ) + 1) := hyn.trans hδ_y_η
    have hle : ‖F (τ₁ ((s₀ : ℂ) + y)) - w₀‖ ≤ η_w := by
      calc ‖F (τ₁ ((s₀ : ℂ) + y)) - w₀‖ ≤ (KF : ℝ) * ‖τ₁ ((s₀ : ℂ) + y) - τ₁ (s₀ : ℂ)‖ := h1
        _ ≤ (KF : ℝ) * ((Kτ : ℝ) * ‖y‖) := mul_le_mul_of_nonneg_left h2 KF.coe_nonneg
        _ = (KF : ℝ) * (Kτ : ℝ) * ‖y‖ := by ring
        _ ≤ ((KF : ℝ) * (Kτ : ℝ) + 1) * (η_w / ((KF : ℝ) * (Kτ : ℝ) + 1)) :=
            mul_le_mul (by linarith) hy_η (norm_nonneg _) (by positivity)
        _ = η_w := mul_div_cancel₀ _ (by positivity)
    have hre_d := Complex.abs_re_le_norm (F (τ₁ ((s₀ : ℂ) + y)) - w₀)
    rw [Complex.sub_re] at hre_d
    have him_d := Complex.abs_im_le_norm (F (τ₁ ((s₀ : ℂ) + y)) - w₀)
    rw [Complex.sub_im] at him_d
    exact ⟨hle, by linarith [(abs_le.mp (hre_d.trans hle)).1],
      by linarith [(abs_le.mp (him_d.trans hle)).1]⟩
  have hφ₀_lip : LipschitzOnWith (2 * Ks * 4 * KF * Kτ) φ₀ (closedBall 0 δ_y) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    obtain ⟨hanw, har, hai⟩ := hFτ_near a ha
    obtain ⟨hbnw, hbr, hbi⟩ := hFτ_near b hb
    have ha1 : ‖F (τ₁ ((s₀ : ℂ) + a))‖ < 1 := by
      linarith only [norm_sub_norm_le (F (τ₁ ((s₀ : ℂ) + a))) w₀, hanw, hηw_1]
    have hb1 : ‖F (τ₁ ((s₀ : ℂ) + b))‖ < 1 := by
      linarith only [norm_sub_norm_le (F (τ₁ ((s₀ : ℂ) + b))) w₀, hbnw, hηw_1]
    have haq : ‖qInv (F (τ₁ ((s₀ : ℂ) + a)))‖ < 3 := by
      obtain ⟨hr', hi', heq⟩ := hqInv_spec _ har hai
      by_contra hge
      have hfix := tube_vslit_quarter_of_three_le ⟨hr'.le, hi'.le⟩ (not_lt.mp hge)
      rw [heq] at hfix
      linarith only [congrArg norm hfix, not_lt.mp hge, ha1]
    have hbq : ‖qInv (F (τ₁ ((s₀ : ℂ) + b)))‖ < 3 := by
      obtain ⟨hr', hi', heq⟩ := hqInv_spec _ hbr hbi
      by_contra hge
      have hfix := tube_vslit_quarter_of_three_le ⟨hr'.le, hi'.le⟩ (not_lt.mp hge)
      rw [heq] at hfix
      linarith only [congrArg norm hfix, not_lt.mp hge, hb1]
    have haR : rotInv * vslitRotScale α t₂ (qInv (F (τ₁ ((s₀ : ℂ) + a)))) ∈
        closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, norm_mul, hrotInvn, one_mul, vslit_rot_scale_norm α ht₂.le]
      nlinarith only [ht₂, hr_R, haq]
    have hbR : rotInv * vslitRotScale α t₂ (qInv (F (τ₁ ((s₀ : ℂ) + b)))) ∈
        closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, norm_mul, hrotInvn, one_mul, vslit_rot_scale_norm α ht₂.le]
      nlinarith only [ht₂, hr_R, hbq]
    rw [dist_eq_norm, dist_eq_norm, hφ₀_def]
    dsimp only
    have h1 := tame.inverse_dist haR hbR
    rw [← mul_sub, norm_mul, hrotInvn, one_mul] at h1
    have h2 := hKs.dist_le_mul (qInv (F (τ₁ ((s₀ : ℂ) + a)))) (qInv (F (τ₁ ((s₀ : ℂ) + b))))
    rw [dist_eq_norm, dist_eq_norm] at h2
    have h3 := hqInv_lip.dist_le_mul _ ⟨har, hai⟩ _ ⟨hbr, hbi⟩
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat] at h3
    have ha_surg := hτ₁_at_mem a ((mem_closedBall_zero_iff.mp ha).trans hδ_y_sub)
    have hb_surg := hτ₁_at_mem b ((mem_closedBall_zero_iff.mp hb).trans hδ_y_sub)
    have h4 := hF_lip.dist_le_mul _ (ball_subset_closedBall ha_surg) _ (ball_subset_closedBall hb_surg)
    rw [dist_eq_norm, dist_eq_norm] at h4
    have h5 := hτ₁_lip.dist_le_mul ((s₀ : ℂ) + a)
      (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact (mem_closedBall_zero_iff.mp ha).trans hδ_y_1)
      ((s₀ : ℂ) + b)
      (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact (mem_closedBall_zero_iff.mp hb).trans hδ_y_1)
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub] at h5
    simp only [NNReal.coe_mul, NNReal.coe_ofNat]
    calc ‖ψ (rotInv * vslitRotScale α t₂ (qInv (F (τ₁ ((s₀ : ℂ) + a))))) -
          ψ (rotInv * vslitRotScale α t₂ (qInv (F (τ₁ ((s₀ : ℂ) + b)))))‖
        ≤ 2 * ‖vslitRotScale α t₂ (qInv (F (τ₁ ((s₀ : ℂ) + a)))) -
            vslitRotScale α t₂ (qInv (F (τ₁ ((s₀ : ℂ) + b))))‖ := h1
      _ ≤ 2 * ((Ks : ℝ) * ‖qInv (F (τ₁ ((s₀ : ℂ) + a))) - qInv (F (τ₁ ((s₀ : ℂ) + b)))‖) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ ≤ 2 * ((Ks : ℝ) * (4 * ‖F (τ₁ ((s₀ : ℂ) + a)) - F (τ₁ ((s₀ : ℂ) + b))‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 Ks.coe_nonneg) (by norm_num)
      _ ≤ 2 * ((Ks : ℝ) * (4 * ((KF : ℝ) * ‖τ₁ ((s₀ : ℂ) + a) - τ₁ ((s₀ : ℂ) + b)‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h4 (by norm_num)) Ks.coe_nonneg) (by norm_num)
      _ ≤ 2 * ((Ks : ℝ) * (4 * ((KF : ℝ) * ((Kτ : ℝ) * ‖a - b‖)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 KF.coe_nonneg)
              (by norm_num)) Ks.coe_nonneg) (by norm_num)
      _ = 2 * (Ks : ℝ) * 4 * (KF : ℝ) * (Kτ : ℝ) * ‖a - b‖ := by ring
  -- Left and right inverse identities
  have hleft : ∀ z ∈ closedBall p ρ₁, φ₀ (ψ₀ z) = z := by
    intro z hz
    obtain ⟨_, hFre, hFim, _⟩ := hF_near z hz
    obtain ⟨_, _, _, hWn⟩ := hW_near z hz
    have hQm := hQ_mem z hz
    have hτright := (hτInv_right (Qmap z) hQm).2
    rw [hφ₀_def, hψ₀_def]; dsimp only
    rw [add_sub_cancel, hτright]
    have hRmem : rotInv * vslitRotScale α t₂ (tubeVSlitQuarter (F z)) ∈ closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, norm_mul, hrotInvn, one_mul, vslit_rot_scale_norm α ht₂.le]
      nlinarith only [ht₂, hr_R, hWn]
    rw [hF_apply, hQmap_def]; dsimp only
    rw [tame.inverseRight _ hRmem, ← mul_assoc, hrot_mul, one_mul,
      vslit_rot_scale_left_inv hα0 hα2 ht₂, hqInv_left _ hFre hFim,
      hF_apply, vslit_rot_scale_right_inv hα0 hα2 ht₂, ← mul_assoc, hrotInv_mul, one_mul]
    exact tame.inverse_left ((closedBall_subset_ball hr_ρ) (ball_subset_closedBall (hsub_surg hz)))
      (hζ_R z (ball_subset_closedBall (hsub_surg hz)))
  have hright : ∀ y ∈ closedBall (0 : ℂ) δ_y, φ₀ y ∈ closedBall p ρ₁ ∧ ψ₀ (φ₀ y) = y := by
    intro y hy
    have hmem_p : φ₀ y ∈ closedBall p ρ₁ := by
      rw [mem_closedBall, ← hφ₀0]
      have hd := hφ₀_lip.dist_le_mul y hy 0 (mem_closedBall_self hδ_y.le)
      rw [dist_zero_right] at hd
      have hyρ : ‖y‖ ≤ ρ₁ / (2 * (Ks : ℝ) * 4 * (KF : ℝ) * (Kτ : ℝ) + 1) :=
        (mem_closedBall_zero_iff.mp hy).trans hδ_y_ρ
      have hcoeff : ((2 * Ks * 4 * KF * Kτ : ℝ≥0) : ℝ) ≤
          2 * (Ks : ℝ) * 4 * (KF : ℝ) * (Kτ : ℝ) + 1 := by
        simp only [NNReal.coe_mul, NNReal.coe_ofNat]; linarith only
      calc dist (φ₀ y) (φ₀ 0) ≤ ((2 * Ks * 4 * KF * Kτ : ℝ≥0) : ℝ) * ‖y‖ := hd
        _ ≤ (2 * (Ks : ℝ) * 4 * (KF : ℝ) * (Kτ : ℝ) + 1) *
            (ρ₁ / (2 * (Ks : ℝ) * 4 * (KF : ℝ) * (Kτ : ℝ) + 1)) :=
            mul_le_mul hcoeff hyρ (norm_nonneg _) (by positivity)
        _ = ρ₁ := mul_div_cancel₀ _ (by positivity)
    refine ⟨hmem_p, ?_⟩
    obtain ⟨hnw, hre, him⟩ := hFτ_near y hy
    have hq_lt3 : ‖qInv (F (τ₁ ((s₀ : ℂ) + y)))‖ < 3 := by
      obtain ⟨hr', hi', heq⟩ := hqInv_spec _ hre him
      have h1 : ‖F (τ₁ ((s₀ : ℂ) + y))‖ < 1 := by
        linarith only [norm_sub_norm_le (F (τ₁ ((s₀ : ℂ) + y))) w₀, hnw, hηw_1]
      by_contra hge
      have hfix := tube_vslit_quarter_of_three_le ⟨hr'.le, hi'.le⟩ (not_lt.mp hge)
      rw [heq] at hfix
      linarith only [congrArg norm hfix, not_lt.mp hge, h1]
    have hR1 : rotInv * vslitRotScale α t₂ (qInv (F (τ₁ ((s₀ : ℂ) + y)))) ∈
        closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, norm_mul, hrotInvn, one_mul, vslit_rot_scale_norm α ht₂.le]
      nlinarith only [ht₂, hr_R, hq_lt3]
    have hFφ : F (φ₀ y) = qInv (F (τ₁ ((s₀ : ℂ) + y))) := by
      rw [hF_apply, hφ₀_def]; dsimp only
      rw [tame.inverseRight _ hR1, ← mul_assoc, hrot_mul, one_mul,
        vslit_rot_scale_left_inv hα0 hα2 ht₂]
    have hQφ : Qmap (φ₀ y) = τ₁ ((s₀ : ℂ) + y) := by
      rw [hQmap_def]; dsimp only
      rw [hFφ, (hqInv_spec _ hre him).2.2, hF_apply, vslit_rot_scale_right_inv hα0 hα2 ht₂,
        ← mul_assoc, hrotInv_mul, one_mul]
      have hmem := hτ₁_at_mem y ((mem_closedBall_zero_iff.mp hy).trans hδ_y_sub)
      exact tame.inverse_left ((closedBall_subset_ball hr_ρ) (ball_subset_closedBall hmem))
        (hζ_R _ (ball_subset_closedBall hmem))
    rw [hψ₀_def]; dsimp only
    rw [hQφ, hτInv_left ((s₀ : ℂ) + y) (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact (mem_closedBall_zero_iff.mp hy).trans hδ_y_1), add_sub_cancel_left]
  -- Extend `(ψ₀, φ₀)` to global bi-Lipschitz `(ψf, φf)`
  obtain ⟨ρ₀, ψf, φf, Kψ, hρ₀pos, hρ₀le, hψfeq, hψfLip, hφfLip, hψfp, hleft', hsurj'⟩ :=
    vslit_chart_local_bilipschitz hρ₁ hδ_y hψ₀p hφ₀0 hψ₀_lip hφ₀_lip hleft hright
  have hKψ_pos : 0 < Kψ := by
    by_contra h0
    have hK0 : Kψ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have hz : p + (ρ₀ : ℂ) ∈ closedBall p ρ₀ := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg hρ₀pos.le]
    have h1 := hψfLip.dist_le_mul (p + (ρ₀ : ℂ)) p
    rw [hK0, NNReal.coe_zero, zero_mul] at h1
    have h2 : ψf (p + (ρ₀ : ℂ)) = ψf p := dist_le_zero.mp h1
    have h3 := congrArg φf h2
    rw [hleft' _ hz, hleft' p (mem_closedBall_self hρ₀pos.le)] at h3
    have h4 : (ρ₀ : ℂ) = 0 := add_left_cancel (h3.trans (add_zero p).symm)
    exact hρ₀pos.ne' (Complex.ofReal_eq_zero.mp h4)
  refine ⟨p, ρ₀, ψf, φf, Kψ, hρ₀pos, hKψ_pos,
    (closedBall_subset_closedBall hρ₀le).trans hsub_surg,
    ⟨hψfLip, hφfLip, hψfp, hleft', hsurj'⟩, fun z hz => ?_⟩
  have hz1 : z ∈ closedBall p ρ₁ := closedBall_subset_closedBall hρ₀le hz
  have hψeq : ψf z = ψ₀ z := hψfeq z hz
  obtain ⟨_, hFre, hFim, _⟩ := hF_near z hz1
  obtain ⟨_, hWre, hWim, hWn⟩ := hW_near z hz1
  -- Set `y := ψ₀ z` and compare `vslitRotScale α t₂ (tubeVSlitQuarter (F z))` with `rot * polarChart θ (s₀ + y)`
  obtain ⟨w, hw⟩ : ∃ c : ℂ, c = tubeVSlitQuarter (F z) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ c : ℂ, c = ψ₀ z := ⟨_, rfl⟩
  rw [← hw] at hWre hWim hWn
  have hyn : ‖y‖ ≤ min (s₀ / 2) (min ((t₂ - s₀) / 2) (min (θt s₀ / 2) (α / 8))) := by
    rw [hy]
    have hd := hψ₀_lip.dist_le_mul z hz1 p (mem_closedBall_self hρ₁.le)
    rw [dist_eq_norm, dist_eq_norm, hψ₀p, sub_zero] at hd
    have hzρ : ‖z - p‖ ≤ min (s₀ / 2) (min ((t₂ - s₀) / 2) (min (θt s₀ / 2) (α / 8))) /
        ((Kτ : ℝ) * (6 * (Ks : ℝ) * ((KF : ℝ) + 1)) + 1) :=
      (mem_closedBall_iff_norm.mp hz1).trans hρ₁_5
    have hcoeff : ((Kτ * (2 * Ks * (3 * KF)) : ℝ≥0) : ℝ) ≤
        (Kτ : ℝ) * (6 * (Ks : ℝ) * ((KF : ℝ) + 1)) + 1 := by
      simp only [NNReal.coe_mul, NNReal.coe_ofNat]; nlinarith only [Kτ.coe_nonneg, Ks.coe_nonneg, KF.coe_nonneg]
    calc ‖ψ₀ z‖ ≤ ((Kτ * (2 * Ks * (3 * KF)) : ℝ≥0) : ℝ) * ‖z - p‖ := hd
      _ ≤ ((Kτ : ℝ) * (6 * (Ks : ℝ) * ((KF : ℝ) + 1)) + 1) *
          (min (s₀ / 2) (min ((t₂ - s₀) / 2) (min (θt s₀ / 2) (α / 8))) /
            ((Kτ : ℝ) * (6 * (Ks : ℝ) * ((KF : ℝ) + 1)) + 1)) :=
          mul_le_mul hcoeff hzρ (norm_nonneg _) (by positivity)
      _ = min (s₀ / 2) (min ((t₂ - s₀) / 2) (min (θt s₀ / 2) (α / 8))) :=
          mul_div_cancel₀ _ (by positivity)
  have hsy_re_pos : 0 < ((s₀ : ℂ) + y).re := by
    have h1 := (abs_le.mp ((Complex.abs_re_le_norm y).trans (hyn.trans (min_le_left _ _)))).1
    rw [Complex.add_re, Complex.ofReal_re]; linarith only [h1, hs₀.1]
  have hsy_re_lt : ((s₀ : ℂ) + y).re < t₂ := by
    have h1 := (abs_le.mp ((Complex.abs_re_le_norm y).trans
      (hyn.trans ((min_le_right _ _).trans (min_le_left _ _))))).2
    rw [Complex.add_re, Complex.ofReal_re]; linarith only [h1, hs₀.2]
  have hy_im_small : |y.im| ≤ α / 8 :=
    (Complex.abs_im_le_norm y).trans
      (hyn.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hQ_eq_τ : Qmap z = τ₁ ((s₀ : ℂ) + y) := by
    rw [hy, hψ₀_def]; dsimp only; rw [add_sub_cancel]
    exact (hτInv_right (Qmap z) (hQ_mem z hz1)).2.symm
  have hlam1_R : rotInv * vslitRotScale α t₂ w ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff, norm_mul, hrotInvn, one_mul, vslit_rot_scale_norm α ht₂.le]
    nlinarith only [ht₂, hr_R, hWn]
  have hpol_R : polarChart θ ((s₀ : ℂ) + y) ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff, polarChart_norm θ hsy_re_pos.le]; linarith only [hsy_re_lt, ht₂, hr_R]
  have hsc_eq : vslitRotScale α t₂ w = rot * polarChart θ ((s₀ : ℂ) + y) := by
    have h1 : ψ (rotInv * vslitRotScale α t₂ w) = ψ (polarChart θ ((s₀ : ℂ) + y)) := by
      rw [← tame.chart, ← hQ_eq_τ, hQmap_def, hw]
    have h2 := congrArg ζ h1
    rw [tame.inverseRight _ hlam1_R, tame.inverseRight _ hpol_R] at h2
    have h3 := congrArg (rot * ·) h2
    rwa [← mul_assoc, hrot_mul, one_mul] at h3
  have hrad_eq : t₂ * ‖w‖ = ((s₀ : ℂ) + y).re := by
    have h1 := congrArg norm hsc_eq
    rwa [vslit_rot_scale_norm α ht₂.le, norm_mul, hrotn, one_mul,
      polarChart_norm θ hsy_re_pos.le] at h1
  have hsc_polar_R : vslitRotScale α t₂ w ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff, vslit_rot_scale_norm α ht₂.le]; nlinarith only [ht₂, hr_R, hWn]
  have hsc_wrot_R : wrot * vslitRotScale α t₂ w ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff, norm_mul, ← hwexp, Complex.norm_exp_ofReal_mul_I, one_mul,
      vslit_rot_scale_norm α ht₂.le]; nlinarith only [ht₂, hr_R, hWn]
  -- Compare angles via `vslit_exch_exp_eq_of_abs_sub_lt`
  have hrot_pol : rot * polarChart θ ((s₀ : ℂ) + y) =
      (((s₀ : ℂ) + y).re : ℂ) * exp (((θt ((s₀ : ℂ) + y).re + y.im : ℝ) : ℂ) * I) := by
    rw [polarChart, branchPolar, hθt_def, vslit_rot_theta_of_le θ hsy_re_lt.le]
    have him_eq : ((s₀ : ℂ) + y).im = y.im := by simp
    rw [him_eq, hrot_def, vslitExchRot]
    have hexp : exp (-((θ t₂ : ℝ) : ℂ) * I) * exp (((θ ((s₀ : ℂ) + y).re + y.im : ℝ) : ℂ) * I) =
        exp (((θ ((s₀ : ℂ) + y).re - θ t₂ + y.im : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc exp (-((θ t₂ : ℝ) : ℂ) * I) *
          ((((s₀ : ℂ) + y).re : ℂ) * exp (((θ ((s₀ : ℂ) + y).re + y.im : ℝ) : ℂ) * I))
        = (((s₀ : ℂ) + y).re : ℂ) *
          (exp (-((θ t₂ : ℝ) : ℂ) * I) * exp (((θ ((s₀ : ℂ) + y).re + y.im : ℝ) : ℂ) * I)) := by ring
      _ = (((s₀ : ℂ) + y).re : ℂ) * exp (((θ ((s₀ : ℂ) + y).re - θ t₂ + y.im : ℝ) : ℂ) * I) := by rw [hexp]
  have harg_eq : α / Real.pi * Complex.arg w = θt (t₂ * ‖w‖) + y.im := by
    have h1 := hsc_eq.trans hrot_pol
    rw [vslitRotScale, vslit_chart_sector_upper α hWim.le] at h1
    have hradC : (((s₀ : ℂ) + y).re : ℂ) ≠ 0 := by exact_mod_cast hsy_re_pos.ne'
    have h1' : (((s₀ : ℂ) + y).re : ℂ) * exp (((α / Real.pi * Complex.arg w : ℝ) : ℂ) * I) =
        (((s₀ : ℂ) + y).re : ℂ) * exp (((θt ((s₀ : ℂ) + y).re + y.im : ℝ) : ℂ) * I) := by
      rw [← hrad_eq] at *
      simpa [mul_assoc, Complex.ofReal_mul] using h1
    have hexp := mul_left_cancel₀ hradC h1'
    have harg_lo : 0 < Complex.arg w := by
      refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hWim.le) (Ne.symm fun h => ?_)
      have h0 := (Complex.arg_eq_zero_iff.mp h).2; linarith only [h0, hWim]
    have harg_hi : Complex.arg w < Real.pi / 2 :=
      (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hWre))).2
    have hφ1_lo : 0 < α / Real.pi * Complex.arg w := mul_pos (div_pos hα0 Real.pi_pos) harg_lo
    have hφ1_hi : α / Real.pi * Complex.arg w < α / 2 := by
      have h := mul_lt_mul_of_pos_left harg_hi (div_pos hα0 Real.pi_pos)
      rwa [div_mul_div_cancel₀ Real.pi_ne_zero] at h
    have hθb := (hsmall _ hsy_re_pos.le).trans_le (min_le_left _ _)
    rw [← hθt_def] at hθb
    have hdiff : |α / Real.pi * Complex.arg w - (θt ((s₀ : ℂ) + y).re + y.im)| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith only [hφ1_lo, hφ1_hi, (abs_lt.mp hθb).1, (abs_lt.mp hθb).2,
        (abs_le.mp hy_im_small).1, (abs_le.mp hy_im_small).2, hα0, hα2]
    rw [hrad_eq]
    exact vslit_exch_exp_eq_of_abs_sub_lt hexp hdiff
  have hgUp_val : vslitRotGUp α θt t₂ w = ‖w‖ * Real.sin (Real.pi / α * y.im) := by
    rw [vslit_rot_gUp_polar]
    congr 2
    have hmul := congrArg (Real.pi / α * ·) harg_eq
    rw [vslit_rot_div_mul_inv_div Real.pi_ne_zero hα0.ne', mul_add] at hmul
    linarith only [hmul]
  have hnw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (by intro h; rw [h, Complex.zero_im] at hWim; linarith only [hWim])
  have hangle_b : |Real.pi / α * y.im| ≤ Real.pi / 8 := by
    rw [abs_mul, abs_of_pos (div_pos Real.pi_pos hα0)]
    have h := mul_le_mul_of_nonneg_left hy_im_small (div_pos Real.pi_pos hα0).le
    rwa [div_mul_div_cancel₀ hα0.ne'] at h
  -- Evaluate `v z`
  have hv_eq : vslitExchV u ζ ψ θ wrot α t₂ R z = vslitRotWUp U₀ wrot α θt t₂ w := by
    rw [vslitExchV, ← hU₀_def, ← hθt_def, ← hF_def, vslitRotComp, vslitChartHalfGlue]
    rw [ite_eq_left hFim.le, tube_vslit_model_one hFre.le hFim.le, tubeVSlitBranch, id, id, ← hw]
  rw [hv_eq, hψeq, ← hy]
  have hU₀_id : U₀ (vslitRotScale α t₂ w) = u (τ₁ ((s₀ : ℂ) + y)) := by
    rw [hU₀_def, vslitExchU0, ← hrotInv_def]
    rw [vslit_exch_retract_of_mem tame.positiveR hsc_polar_R, hsc_eq, ← mul_assoc, hrotInv_mul,
      one_mul, ← tame.chart]
  have hU₀_rot : U₀ (wrot * vslitRotScale α t₂ w) = u (τ₂ ((s₀ : ℂ) + y)) := by
    rw [hU₀_def, vslitExchU0, ← hrotInv_def]
    rw [vslit_exch_retract_of_mem tame.positiveR hsc_wrot_R, hsc_eq]
    have hrew : rotInv * (wrot * (rot * polarChart θ ((s₀ : ℂ) + y))) =
        wrot * polarChart θ ((s₀ : ℂ) + y) := by
      calc rotInv * (wrot * (rot * polarChart θ ((s₀ : ℂ) + y)))
          = wrot * ((rotInv * rot) * polarChart θ ((s₀ : ℂ) + y)) := by ring
        _ = wrot * polarChart θ ((s₀ : ℂ) + y) := by rw [hrotInv_mul, one_mul]
    rw [hrew, ← tame.chart']
  by_cases hyim : 0 ≤ y.im
  · have hgnn : ¬ vslitRotGUp α θt t₂ w < 0 := by
      rw [hgUp_val, not_lt]
      refine mul_nonneg hnw_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg (div_pos Real.pi_pos hα0).le hyim)
        (by linarith only [(abs_le.mp hangle_b).2, Real.pi_pos]))
    rw [ite_eq_left hyim, vslitRotWUp, ite_eq_right (fun h => hgnn h.2), hU₀_id]
  · have hyneg : y.im < 0 := not_le.mp hyim
    have hgneg : vslitRotGUp α θt t₂ w < 0 := by
      rw [hgUp_val]
      have hsin : Real.sin (Real.pi / α * y.im) < 0 := by
        have h1 := Real.sin_pos_of_pos_of_lt_pi
          (show 0 < -(Real.pi / α * y.im) by
            have hneg := mul_neg_of_pos_of_neg (div_pos Real.pi_pos hα0) hyneg; linarith only [hneg])
          (by linarith only [(abs_le.mp hangle_b).1, Real.pi_pos])
        rw [Real.sin_neg] at h1; linarith only [h1]
      exact mul_neg_of_pos_of_neg hnw_pos hsin
    rw [ite_eq_right hyim, vslitRotWUp, ite_eq_left ⟨hWn.le, hgneg⟩, ite_eq_left hWre.le, hU₀_rot]

end FoldCases

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.vslit_exch_retract_lipschitz
#print axioms TwoAxisHelicoid.vslit_exch_local_bilipschitz_of_contDiffAt
#print axioms TwoAxisHelicoid.vslit_exch_null_arc
#print axioms TwoAxisHelicoid.vslit_exch_quarter_inv
#print axioms TwoAxisHelicoid.vslit_exch_fold_nonconst_pos
