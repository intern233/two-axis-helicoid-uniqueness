import TwoAxisHelicoid.CM1PropIII11Step

/-!
# CM I Proposition III.1.1 — Stage 5A: Non-Closing Radó Obstruction & Chirality Dichotomy (`CM1PropIII11Close`)
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric InnerProductSpace Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Non-closing Radó obstruction, chirality dichotomy & `InjOn` -/

theorem cm1_propIII11_no_closing_and_inj
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {R_loc : ℝ} (hR_loc : 0 < R_loc)
    {U_loc : Set M} {pstar : M} (hUloc_open : IsOpen U_loc) (hps_mem : pstar ∈ U_loc)
    (hYps : Y pstar = 0)
    (D_loc : closedBall (0 : ℂ) 1 ≃ₜ closure U_loc)
    (hDloc : ∀ z : closedBall (0 : ℂ) 1, z.1 ∈ ball (0 : ℂ) 1 ↔ (D_loc z).1 ∈ U_loc)
    (hUloc_fr : ∀ q ∈ frontier U_loc, coordinateToEuclidean (Y q) ∈ sphere (0 : 𝔼) R_loc)
    (hclU_comp : IsCompact (closure U_loc))
    (hps_vert : ¬ Injective
      (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ pstar).symm) ((chartAt ℂ pstar) pstar)))
    {N : ℕ} (hN : 1 ≤ N) {r_K r_in r_out r_hi h_slab θ₀ : ℝ}
    (hrK_pos : 0 < r_K) (hr_in_eq : r_in = 2 * r_K) (hr_in_lt : r_in < r_out)
    (h5rK_lt : 5 * r_K < r_hi) (hr_out_lt : r_out < r_hi) (hr_hi_le : r_hi ≤ 0.17 * R_loc)
    (hh_le : h_slab ≤ 0.01 * R_loc) (hUloc_slab : ∀ q ∈ closure U_loc, |Y q 2| ≤ h_slab)
    (hθ₀_lo : -Real.pi < θ₀) (hθ₀_hi : θ₀ ≤ Real.pi)
    {Ψ_raw : ℂ → M} {u_raw : ℂ → ℝ}
    (hΨ_c : ContinuousOn Ψ_raw
      {w : ℂ | Real.log r_K < w.re ∧ w.re < Real.log r_hi ∧
        θ₀ - Real.pi / 5 < w.im ∧ w.im < θ₀ + ((16 * (N + 3) : ℕ) : ℝ) * (Real.pi / 8) + Real.pi / 5})
    (hΨ_p : ∀ w ∈ {w : ℂ | Real.log r_K < w.re ∧ w.re < Real.log r_hi ∧
        θ₀ - Real.pi / 5 < w.im ∧ w.im < θ₀ + ((16 * (N + 3) : ℕ) : ℝ) * (Real.pi / 8) + Real.pi / 5},
      Ψ_raw w ∈ U_loc ∧ Y (Ψ_raw w) = logarithmicGraph u_raw w ∧ ContDiffAt ℝ ∞ u_raw w ∧ |u_raw w| ≤ h_slab ∧
      Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ (Ψ_raw w)).symm) ((chartAt ℂ (Ψ_raw w)) (Ψ_raw w))))
    (hjoin_conn : JoinedIn (U_loc ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (4 * r_K))
      pstar (Ψ_raw ((Real.log (1.5 * r_K) : ℂ) + ((θ₀ + ((16 * (N + 3) : ℕ) : ℝ) * (Real.pi / 8) : ℝ) : ℂ) * I))) :
    let Ψ_g : ℂ → M := fun w => Ψ_raw (w + logarithmicGraphStep)
    let u_g : ℂ → ℝ := fun w => u_raw (w + logarithmicGraphStep)
    let S_out : Set ℂ := almostFlatLogRegion r_in r_out (-Real.pi) N
    InjOn Ψ_g S_out ∧
    ((∀ w ∈ S_out, w + logarithmicGraphStep ∈ S_out → u_g (w + logarithmicGraphStep) < u_g w) ∨
     (∀ w ∈ S_out, w + logarithmicGraphStep ∈ S_out → u_g w < u_g (w + logarithmicGraphStep))) := by
  intro Ψ_g u_g S_out
  let θ_K : ℝ := θ₀ + ((16 * (N + 3) : ℕ) : ℝ) * (Real.pi / 8)
  have hθK_eq : θ_K = θ₀ + 2 * Real.pi * ((N : ℝ) + 3) := by
    dsimp only [θ_K]; push_cast; ring
  let S_K : Set ℂ := {w : ℂ | Real.log r_K < w.re ∧ w.re < Real.log r_hi ∧ θ₀ - Real.pi / 5 < w.im ∧ w.im < θ_K + Real.pi / 5}
  let S_per : Set ℂ := {w : ℂ | Real.log r_K < w.re ∧ w.re < Real.log r_hi ∧ θ₀ - Real.pi / 5 < w.im ∧ w.im < θ_K - 2 * Real.pi + Real.pi / 5}
  have hpi : 0 < Real.pi := Real.pi_pos
  have hr_in_pos : 0 < r_in := by linarith only [hrK_pos, hr_in_eq]
  have hshift_in : ∀ w ∈ S_out, w + logarithmicGraphStep ∈ S_K := fun w hw => by
    have hre : (w + logarithmicGraphStep).re = w.re := by simp [logarithmicGraphStep]
    have him : (w + logarithmicGraphStep).im = w.im + 2 * Real.pi := by simp [logarithmicGraphStep]
    refine ⟨by rw [hre]; exact (Real.log_lt_log hrK_pos (by linarith only [hrK_pos, hr_in_eq])).trans hw.1,
      by rw [hre]; exact hw.2.1.trans (Real.log_lt_log (hr_in_pos.trans hr_in_lt) hr_out_lt),
      by rw [him]; linarith only [hw.2.2.1, hθ₀_hi, hpi],
      by rw [him, hθK_eq]; nlinarith only [hw.2.2.2, hθ₀_lo, hpi]⟩
  -- Step 1: Non-closing! `u_g (w + 2πi) ≠ u_g w` for every `w, w + 2πi ∈ S_out`.
  have hne_step : ∀ w ∈ S_out, w + logarithmicGraphStep ∈ S_out → u_g (w + logarithmicGraphStep) ≠ u_g w := by
    intro w₁ hw₁ hw₁' hu_eq
    let w₁' : ℂ := w₁ + logarithmicGraphStep
    have hw₁'_per : w₁' ∈ S_per := by
      have h1 := hshift_in w₁ hw₁
      have him : w₁'.im = w₁.im + 2 * Real.pi := by simp [w₁', logarithmicGraphStep]
      exact ⟨h1.1, h1.2.1, h1.2.2.1, by rw [him, hθK_eq]; nlinarith only [hw₁.2.2.2, hθ₀_lo, hpi]⟩
    have hSper_sub : S_per ⊆ S_K := fun w hw => ⟨hw.1, hw.2.1, hw.2.2.1, by linarith only [hw.2.2.2, hpi]⟩
    have hSper_shift : ∀ w ∈ S_per, w + logarithmicGraphStep ∈ S_K := fun w hw => by
      have hre : (w + logarithmicGraphStep).re = w.re := by simp [logarithmicGraphStep]
      have him : (w + logarithmicGraphStep).im = w.im + 2 * Real.pi := by simp [logarithmicGraphStep]
      exact ⟨by rw [hre]; exact hw.1, by rw [hre]; exact hw.2.1,
        by rw [him]; linarith only [hw.2.2.1, hpi], by rw [him]; linarith only [hw.2.2.2]⟩
    have hexp_sh : ∀ z : ℂ, Complex.exp (z + logarithmicGraphStep) = Complex.exp z := fun z => by
      rw [Complex.exp_add, show Complex.exp logarithmicGraphStep = 1 by simp [logarithmicGraphStep], mul_one]
    have hΨ_w1_eq : Ψ_raw (w₁' + logarithmicGraphStep) = Ψ_raw w₁' := by
      apply embedded.injective
      rw [(hΨ_p _ (hSper_shift w₁' hw₁'_per)).2.1, (hΨ_p _ (hSper_sub hw₁'_per)).2.1]
      ext j; fin_cases j
      · simp [logarithmicGraph, hexp_sh w₁']
      · simp [logarithmicGraph, hexp_sh w₁']
      · exact hu_eq
    have hSper_conv : Convex ℝ S_per := by
      intro x hx y hy a b ha hb hab
      have hre : (a • x + b • y).re = a * x.re + b * y.re := by
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have him : (a • x + b • y).im = a * x.im + b * y.im := by
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hre]; rcases eq_or_lt_of_le ha with rfl | ha'
        · simp at hab; subst hab; simpa using hy.1
        · have h1 := mul_lt_mul_of_pos_left hx.1 ha'; have h2 := mul_le_mul_of_nonneg_left hy.1.le hb
          have h3 : a * Real.log r_K + b * Real.log r_K = Real.log r_K := by rw [← add_mul, hab, one_mul]
          linarith only [h1, h2, h3]
      · rw [hre]; rcases eq_or_lt_of_le ha with rfl | ha'
        · simp at hab; subst hab; simpa using hy.2.1
        · have h1 := mul_lt_mul_of_pos_left hx.2.1 ha'; have h2 := mul_le_mul_of_nonneg_left hy.2.1.le hb
          have h3 : a * Real.log r_hi + b * Real.log r_hi = Real.log r_hi := by rw [← add_mul, hab, one_mul]
          linarith only [h1, h2, h3]
      · rw [him]; rcases eq_or_lt_of_le ha with rfl | ha'
        · simp at hab; subst hab; simpa using hy.2.2.1
        · have h1 := mul_lt_mul_of_pos_left hx.2.2.1 ha'; have h2 := mul_le_mul_of_nonneg_left hy.2.2.1.le hb
          have h3 : a * (θ₀ - Real.pi / 5) + b * (θ₀ - Real.pi / 5) = θ₀ - Real.pi / 5 := by rw [← add_mul, hab, one_mul]
          linarith only [h1, h2, h3]
      · rw [him]; rcases eq_or_lt_of_le ha with rfl | ha'
        · simp at hab; subst hab; simpa using hy.2.2.2
        · have h1 := mul_lt_mul_of_pos_left hx.2.2.2 ha'; have h2 := mul_le_mul_of_nonneg_left hy.2.2.2.le hb
          have h3 : a * (θ_K - 2 * Real.pi + Real.pi / 5) + b * (θ_K - 2 * Real.pi + Real.pi / 5) = θ_K - 2 * Real.pi + Real.pi / 5 := by
            rw [← add_mul, hab, one_mul]
          linarith only [h1, h2, h3]
    have hper_all : EqOn (fun w => Ψ_raw (w + logarithmicGraphStep)) Ψ_raw S_per :=
      cm1_propIII11_sector_lifts_agree (u₁ := fun w => u_raw (w + logarithmicGraphStep)) regular hSper_conv.isPreconnected
        (hΨ_c.comp (continuous_id.add continuous_const).continuousOn hSper_shift)
        (hΨ_c.mono hSper_sub)
        (fun w hw => ⟨by
          rw [(hΨ_p _ (hSper_shift w hw)).2.1]
          ext j; fin_cases j <;> simp [logarithmicGraph, hexp_sh w],
          (hΨ_p _ (hSper_shift w hw)).2.2.2.2⟩)
        (fun w hw => (hΨ_p w (hSper_sub hw)).2.1) hw₁'_per hΨ_w1_eq
    -- Build closed graphical circle `γ : sphere 0 1 → U_loc` over `ρ = 5 * r_K` meeting `closure W₀`!
    let ρ : ℝ := 5 * r_K
    have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
    let θ_mid : ℝ := θ_K - 2 * Real.pi
    have hlogρ_in : ∀ φ : ℝ, θ₀ - Real.pi / 5 < φ → φ < θ_K + Real.pi / 5 →
        ((Real.log ρ : ℂ) + (φ : ℂ) * I) ∈ S_K := fun φ hlo hhi =>
      ⟨by simp; exact Real.log_lt_log hrK_pos (by dsimp only [ρ]; linarith only [hrK_pos]),
       by simp; exact Real.log_lt_log hρ_pos h5rK_lt, by simp; exact hlo, by simp; exact hhi⟩
    let γ : sphere (0 : ℂ) 1 → M := fun u =>
      Ψ_raw ((Real.log ρ : ℂ) + ((θ_mid + Complex.arg (u.1 * Complex.exp (-((θ_mid : ℂ) * I))) : ℝ) : ℂ) * I)
    have hγ_arg_in : ∀ u : sphere (0 : ℂ) 1,
        ((Real.log ρ : ℂ) + ((θ_mid + Complex.arg (u.1 * Complex.exp (-((θ_mid : ℂ) * I))) : ℝ) : ℂ) * I) ∈ S_K := fun u => by
      have hlo := Complex.neg_pi_lt_arg (u.1 * Complex.exp (-((θ_mid : ℂ) * I)))
      have hhi := Complex.arg_le_pi (u.1 * Complex.exp (-((θ_mid : ℂ) * I)))
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hθm_ge : θ₀ + 2 * Real.pi * ((N : ℝ) + 2) = θ_mid := by dsimp only [θ_mid]; rw [hθK_eq]; ring
      exact hlogρ_in _ (by nlinarith only [hθm_ge, hlo, hN1, hpi])
        (by dsimp only [θ_mid]; linarith only [hhi, hpi])
    have hγ_spec : ∀ u : sphere (0 : ℂ) 1,
        γ u ∈ U_loc ∧ spatialGraphProjection 0 1 (Y (γ u)) = (ρ : ℂ) * u.1 ∧
        Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ (γ u)).symm) ((chartAt ℂ (γ u)) (γ u))) := fun u => by
      have hp := hΨ_p _ (hγ_arg_in u)
      refine ⟨hp.1, ?_, hp.2.2.2.2⟩
      dsimp only [γ]; rw [hp.2.1]
      set z := u.1 * Complex.exp (-((θ_mid : ℂ) * I))
      have hz_norm : ‖z‖ = 1 := by
        dsimp only [z]; rw [norm_mul, mem_sphere_zero_iff_norm.mp u.2, one_mul,
          show -((θ_mid : ℂ) * I) = ((-θ_mid : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      have hexp_z : Complex.exp ((Complex.arg z : ℂ) * I) = z := by
        have h := Complex.norm_mul_exp_arg_mul_I z; rwa [hz_norm, Complex.ofReal_one, one_mul] at h
      have hexp_tot : Complex.exp ((Real.log ρ : ℂ) + ((θ_mid + Complex.arg z : ℝ) : ℂ) * I) = (ρ : ℂ) * u.1 := by
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ_pos,
          show ((θ_mid + Complex.arg z : ℝ) : ℂ) * I = (θ_mid : ℂ) * I + (Complex.arg z : ℂ) * I by push_cast; ring,
          Complex.exp_add, hexp_z]
        dsimp only [z]; rw [mul_comm u.1, ← mul_assoc (Complex.exp _), ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
      apply Complex.ext
      · have := congrArg Complex.re hexp_tot
        simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph] using this
      · have := congrArg Complex.im hexp_tot
        simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph] using this
    have hγ_cont : Continuous γ := by
      rw [continuous_iff_continuousAt]; intro u
      let z_f : sphere (0 : ℂ) 1 → ℂ := fun v => v.1 * Complex.exp (-((θ_mid : ℂ) * I))
      have hzf_c : Continuous z_f := continuous_subtype_val.mul continuous_const
      by_cases hslit : z_f u ∈ Complex.slitPlane
      · have harg_c : ContinuousAt (fun v : sphere (0 : ℂ) 1 =>
            (Real.log ρ : ℂ) + ((θ_mid + Complex.arg (z_f v) : ℝ) : ℂ) * I) u :=
          continuousAt_const.add ((Complex.continuous_ofReal.continuousAt.comp
            (continuousAt_const.add ((Complex.continuousAt_arg hslit).comp hzf_c.continuousAt))).mul continuousAt_const)
        have hSK_open : IsOpen S_K :=
          (isOpen_lt continuous_const Complex.continuous_re).inter
            ((isOpen_lt Complex.continuous_re continuous_const).inter
              ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)))
        exact (hΨ_c.continuousAt (hSK_open.mem_nhds (hγ_arg_in u))).comp
          (f := fun v : sphere (0 : ℂ) 1 => (Real.log ρ : ℂ) + ((θ_mid + Complex.arg (z_f v) : ℝ) : ℂ) * I) harg_c
      · -- Near `z_f u = -1`, re-center at `θ_mid + π` where `-z_f u = 1 ∈ slitPlane` and match by `hper_all`!
        have hzu_neg : z_f u = -1 := by
          have hnorm : ‖z_f u‖ = 1 := by
            dsimp only [z_f]; rw [norm_mul, mem_sphere_zero_iff_norm.mp u.2, one_mul,
              show -((θ_mid : ℂ) * I) = ((-θ_mid : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
          rw [Complex.mem_slitPlane_iff] at hslit; push Not at hslit
          have hre : (z_f u).re ≤ 0 := hslit.1
          have him : (z_f u).im = 0 := hslit.2
          apply Complex.ext
          · have hsq : (z_f u).re ^ 2 = 1 := by
              have := congrArg (· ^ 2) hnorm; rw [Complex.sq_norm, Complex.normSq_apply, him] at this; nlinarith only [this]
            simp only [Complex.neg_re, Complex.one_re]; nlinarith only [hsq, hre]
          · simp [him]
        let g_alt : sphere (0 : ℂ) 1 → ℂ := fun v =>
          (Real.log ρ : ℂ) + ((θ_mid + Real.pi + Complex.arg (-(z_f v)) : ℝ) : ℂ) * I
        have hneg_slit : -(z_f u) ∈ Complex.slitPlane := by rw [hzu_neg, neg_neg]; exact Complex.mem_slitPlane_iff.mpr (Or.inl zero_lt_one)
        have hgalt_c : ContinuousAt g_alt u :=
          continuousAt_const.add ((Complex.continuous_ofReal.continuousAt.comp
            (continuousAt_const.add ((Complex.continuousAt_arg hneg_slit).comp
              (f := fun v : sphere (0 : ℂ) 1 => -(z_f v)) hzf_c.neg.continuousAt))).mul continuousAt_const)
        have hSK_open : IsOpen S_K :=
          (isOpen_lt continuous_const Complex.continuous_re).inter
            ((isOpen_lt Complex.continuous_re continuous_const).inter
              ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)))
        have hgalt_u_in : g_alt u ∈ S_K := by
          have harg1 : Complex.arg (-(z_f u)) = 0 := by rw [hzu_neg, neg_neg, Complex.arg_one]
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          dsimp only [g_alt]; rw [harg1, add_zero]
          exact hlogρ_in _ (by dsimp only [θ_mid]; rw [hθK_eq]; nlinarith only [hN1, hpi]) (by dsimp only [θ_mid]; linarith only [hpi])
        have hcont_alt : ContinuousAt (Ψ_raw ∘ g_alt) u :=
          (hΨ_c.continuousAt (hSK_open.mem_nhds hgalt_u_in)).comp hgalt_c
        have hgerm : γ =ᶠ[𝓝 u] (Ψ_raw ∘ g_alt) := by
          have hnhd : {v : sphere (0 : ℂ) 1 | 0 < (-(z_f v)).re} ∈ 𝓝 u :=
            (isOpen_lt continuous_const (Complex.continuous_re.comp hzf_c.neg)).mem_nhds (by simp [hzu_neg])
          filter_upwards [hnhd] with v hv
          have harg_half : |Complex.arg (-(z_f v))| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hv)
          have harg_rel : Complex.arg (z_f v) =
              if 0 ≤ (z_f v).im then Complex.arg (-(z_f v)) + Real.pi else Complex.arg (-(z_f v)) - Real.pi := by
            have hnorm_v : ‖z_f v‖ = 1 := by
              dsimp only [z_f]; rw [norm_mul, mem_sphere_zero_iff_norm.mp v.2, one_mul,
                show -((θ_mid : ℂ) * I) = ((-θ_mid : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
            have hexp1 : Complex.exp ((Complex.arg (z_f v) : ℂ) * I) = z_f v := by
              have h := Complex.norm_mul_exp_arg_mul_I (z_f v); rwa [hnorm_v, Complex.ofReal_one, one_mul] at h
            have hexp2 : Complex.exp ((Complex.arg (-(z_f v)) : ℂ) * I) = -(z_f v) := by
              have h := Complex.norm_mul_exp_arg_mul_I (-(z_f v)); rwa [norm_neg, hnorm_v, Complex.ofReal_one, one_mul] at h
            have hexp_eq : Complex.exp ((Complex.arg (z_f v) : ℂ) * I) =
                Complex.exp (((Complex.arg (-(z_f v)) + Real.pi : ℝ) : ℂ) * I) := by
              rw [show (((Complex.arg (-(z_f v)) + Real.pi : ℝ) : ℂ) * I) =
                (Complex.arg (-(z_f v)) : ℂ) * I + (Real.pi : ℂ) * I by push_cast; ring,
                Complex.exp_add, Complex.exp_pi_mul_I, hexp1, hexp2, mul_neg_one, neg_neg]
            rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
            obtain ⟨m, hm⟩ := hexp_eq
            have him := congrArg Complex.im hm
            have himL : ((Complex.arg (z_f v) : ℂ) * I).im = Complex.arg (z_f v) := by simp
            have himR : ((((Complex.arg (-(z_f v)) + Real.pi : ℝ) : ℂ) * I) + (m : ℂ) * (2 * Real.pi * I)).im =
                Complex.arg (-(z_f v)) + Real.pi + (m : ℝ) * (2 * Real.pi) := by simp
            rw [himL, himR] at him
            have hlo := Complex.neg_pi_lt_arg (z_f v)
            have hhi := Complex.arg_le_pi (z_f v)
            split_ifs with him_nn
            · have hnn : 0 ≤ Complex.arg (z_f v) := Complex.arg_nonneg_iff.mpr him_nn
              have hm0 : m = 0 := by
                have h1 : (-1 : ℝ) < (m : ℝ) := by nlinarith only [him, hnn, (abs_lt.mp harg_half).2, hpi]
                have h2 : (m : ℝ) < (1 : ℝ) := by nlinarith only [him, hhi, (abs_lt.mp harg_half).1, hpi]
                have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
                have h2' : m < (1 : ℤ) := by exact_mod_cast h2
                omega
              subst hm0; simp at him; exact him
            · push Not at him_nn
              have hneg : Complex.arg (z_f v) < 0 := Complex.arg_neg_iff.mpr him_nn
              have hm1 : m = -1 := by
                have h1 : (-2 : ℝ) < (m : ℝ) := by nlinarith only [him, hlo, (abs_lt.mp harg_half).2, hpi]
                have h2 : (m : ℝ) < (0 : ℝ) := by nlinarith only [him, hneg, (abs_lt.mp harg_half).1, hpi]
                have h1' : (-2 : ℤ) < m := by exact_mod_cast h1
                have h2' : m < (0 : ℤ) := by exact_mod_cast h2
                omega
              subst hm1; simp at him; linarith only [him]
          dsimp only [γ, g_alt, Function.comp_apply]
          rw [harg_rel]
          split_ifs
          · congr 1; push_cast; ring
          · let w_v : ℂ := (Real.log ρ : ℂ) + ((θ_mid + (Complex.arg (-(z_f v)) - Real.pi) : ℝ) : ℂ) * I
            have hwv_per : w_v ∈ S_per := by
              have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
              exact ⟨by simp [w_v]; exact Real.log_lt_log hrK_pos (by dsimp only [ρ]; linarith only [hrK_pos]),
                by simp [w_v]; exact Real.log_lt_log hρ_pos h5rK_lt,
                by simp [w_v, θ_mid]; rw [hθK_eq]; nlinarith only [(abs_lt.mp harg_half).1, hN1, hpi],
                by simp [w_v, θ_mid]; linarith only [(abs_lt.mp harg_half).2, hpi]⟩
            have hshift_eq : w_v + logarithmicGraphStep =
                (Real.log ρ : ℂ) + ((θ_mid + Real.pi + Complex.arg (-(z_f v)) : ℝ) : ℂ) * I := by
              dsimp only [w_v, logarithmicGraphStep]; push_cast; ring
            rw [← hshift_eq]; exact (hper_all hwv_per).symm
        exact hcont_alt.congr hgerm.symm
    -- Show `γ u₀ ∈ closure W₀` at `u₀ = ⟨e^{i θ_mid}, ...⟩` and apply `cm1_propIII11_no_closed_graph_circle_around_vertical`!
    let W₀ : Set M := connectedComponentIn (U_loc ∩ {m | ‖spatialGraphProjection 0 1 (Y m)‖ < ρ}) pstar
    have hclW0_sub : closure W₀ ⊆ U_loc := by
      intro q hq
      have hqcl : q ∈ closure U_loc := closure_mono ((connectedComponentIn_subset _ _).trans inter_subset_left) hq
      have hle : ‖spatialGraphProjection 0 1 (Y q)‖ ≤ ρ :=
        closure_minimal ((connectedComponentIn_subset _ _).trans fun m hm => le_of_lt hm.2)
          (isClosed_le ((spatialGraphProjection 0 1).continuous.comp embedded.continuous).norm continuous_const) hq
      by_contra hnot
      have hfr : q ∈ frontier U_loc := ⟨hqcl, by rwa [hUloc_open.interior_eq]⟩
      have hqR : ‖coordinateToEuclidean (Y q)‖ = R_loc := by simpa [dist_zero_right] using mem_sphere.mp (hUloc_fr q hfr)
      have hsq : ‖coordinateToEuclidean (Y q)‖ ^ 2 = ‖spatialGraphProjection 0 1 (Y q)‖ ^ 2 + (Y q 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        change ‖Y q 0‖ ^ 2 + ‖Y q 1‖ ^ 2 + ‖Y q 2‖ ^ 2 = Y q 0 * Y q 0 + Y q 1 * Y q 1 + (Y q 2) ^ 2
        simp only [Real.norm_eq_abs, sq_abs]; ring
      have h1 : ‖spatialGraphProjection 0 1 (Y q)‖ ^ 2 ≤ (0.17 * R_loc) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hle.trans (h5rK_lt.le.trans hr_hi_le)) 2
      have h2 : (Y q 2) ^ 2 ≤ (0.01 * R_loc) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((hUloc_slab q hqcl).trans hh_le) 2
      rw [hqR] at hsq; nlinarith only [hsq, h1, h2, hR_loc]
    have hclW0_comp : IsCompact (closure W₀) :=
      hclU_comp.of_isClosed_subset isClosed_closure (closure_mono ((connectedComponentIn_subset _ _).trans inter_subset_left))
    let u₀ : sphere (0 : ℂ) 1 := ⟨Complex.exp ((θ_mid : ℂ) * I), mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I θ_mid)⟩
    have hγu0_eq : γ u₀ = Ψ_raw ((Real.log ρ : ℂ) + (θ_K : ℂ) * I) := by
      have hrot : u₀.1 * Complex.exp (-((θ_mid : ℂ) * I)) = 1 := by
        dsimp only [u₀]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      have hw_per : ((Real.log ρ : ℂ) + (θ_mid : ℂ) * I) ∈ S_per := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        exact ⟨by simp; exact Real.log_lt_log hrK_pos (by dsimp only [ρ]; linarith only [hrK_pos]),
          by simp; exact Real.log_lt_log hρ_pos h5rK_lt,
          by simp [θ_mid]; rw [hθK_eq]; nlinarith only [hN1, hpi], by simp [θ_mid]; linarith only [hpi]⟩
      have hshift_eq : ((Real.log ρ : ℂ) + (θ_mid : ℂ) * I) + logarithmicGraphStep = (Real.log ρ : ℂ) + (θ_K : ℂ) * I := by
        dsimp only [θ_mid, logarithmicGraphStep]; push_cast; ring
      dsimp only [γ]; rw [hrot, Complex.arg_one, add_zero, ← hshift_eq]
      exact (hper_all hw_per).symm
    have hγu0_cl : γ u₀ ∈ closure W₀ := by
      rw [hγu0_eq]
      have hstart_W0 : Ψ_raw ((Real.log (1.5 * r_K) : ℂ) + (θ_K : ℂ) * I) ∈ W₀ := by
        obtain ⟨p_j, hp_j⟩ := hjoin_conn
        have hpc : IsPreconnected (range p_j) := by rw [← image_univ]; exact isPreconnected_univ.image p_j p_j.continuous.continuousOn
        refine hpc.subset_connectedComponentIn p_j.source_mem_range ?_ p_j.target_mem_range
        rintro _ ⟨t, rfl⟩
        have ht := hp_j t
        refine ⟨ht.1, ?_⟩
        have hlt : ‖coordinateToEuclidean (Y (p_j t))‖ < 4 * r_K := by simpa [mem_ball_zero_iff] using ht.2
        have hle := cm1_propIII11_proj_dist_le (Y (p_j t)) 0
        simp only [dist_zero_right, map_zero] at hle
        show ‖spatialGraphProjection 0 1 (Y (p_j t))‖ < ρ
        dsimp only [ρ]; linarith only [hle, hlt, hrK_pos]
      -- Ray `t ↦ Ψ_raw (log t + i θ_K)` on `[1.5 * r_K, ρ)` stays inside `W₀`, approaching `Ψ_raw (log ρ + i θ_K)`!
      let ray : ℝ → M := fun t => Ψ_raw ((Real.log t : ℂ) + (θ_K : ℂ) * I)
      have hray_in_SK : ∀ t ∈ Icc (1.5 * r_K) ρ, ((Real.log t : ℂ) + (θ_K : ℂ) * I) ∈ S_K := fun t ht => by
        have ht_pos : 0 < t := by linarith only [ht.1, hrK_pos]
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        exact ⟨by simp; exact Real.log_lt_log hrK_pos (by linarith only [ht.1, hrK_pos]),
          by simp; exact Real.log_lt_log ht_pos (ht.2.trans_lt h5rK_lt),
          by simp; rw [hθK_eq]; nlinarith only [hN1, hpi], by simp; linarith only [hpi]⟩
      have hray_cont : ContinuousOn ray (Icc (1.5 * r_K) ρ) :=
        hΨ_c.comp ((Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun t (ht : t ∈ Icc (1.5 * r_K) ρ) =>
          ne_of_gt (by linarith only [ht.1, hrK_pos]))).add continuousOn_const) hray_in_SK
      have hray_W0 : ∀ t ∈ Ico (1.5 * r_K) ρ, ray t ∈ W₀ := fun t ht => by
        have hpc : IsPreconnected (ray '' Ico (1.5 * r_K) ρ) :=
          isPreconnected_Ico.image ray (hray_cont.mono Ico_subset_Icc_self)
        have hsub : ray '' Ico (1.5 * r_K) ρ ⊆ U_loc ∩ {m | ‖spatialGraphProjection 0 1 (Y m)‖ < ρ} := by
          rintro _ ⟨s, hs, rfl⟩
          have hp := hΨ_p _ (hray_in_SK s (Ico_subset_Icc_self hs))
          refine ⟨hp.1, ?_⟩
          have hs_pos : 0 < s := by linarith only [hs.1, hrK_pos]
          have hπ : spatialGraphProjection 0 1 (Y (ray s)) = Complex.exp ((Real.log s : ℂ) + (θ_K : ℂ) * I) := by
            dsimp only [ray]; rw [hp.2.1]; apply Complex.ext
            · simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph]
            · simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph]
          show ‖spatialGraphProjection 0 1 (Y (ray s))‖ < ρ
          rw [hπ, Complex.norm_exp]; simp [Real.exp_log hs_pos]; exact hs.2
        have h1 := hpc.subset_connectedComponentIn ⟨1.5 * r_K, left_mem_Ico.mpr (by dsimp only [ρ]; linarith only [hrK_pos]), rfl⟩
          hsub ⟨t, ht, rfl⟩
        change ray t ∈ connectedComponentIn (U_loc ∩ {m | ‖spatialGraphProjection 0 1 (Y m)‖ < ρ})
          (Ψ_raw ((Real.log (1.5 * r_K) : ℂ) + (θ_K : ℂ) * I)) at h1
        rwa [← connectedComponentIn_eq hstart_W0] at h1
      rw [_root_.mem_closure_iff]
      intro O hO hmemO
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp
        (hray_cont ρ (right_mem_Icc.mpr (by dsimp only [ρ]; linarith only [hrK_pos])) (hO.mem_nhds hmemO))
      let t' := max (1.5 * r_K) (ρ - δ / 2)
      have ht'_Ico : t' ∈ Ico (1.5 * r_K) ρ := ⟨le_max_left _ _, max_lt (by dsimp only [ρ]; linarith only [hrK_pos]) (by linarith only [hδ])⟩
      have ht'_ball : t' ∈ ball ρ δ := by
        rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht'_Ico.2)]
        have ht'_ge : ρ - δ / 2 ≤ t' := le_max_right _ _
        linarith only [ht'_ge, hδ]
      exact ⟨ray t', hδ_sub ⟨ht'_ball, Ico_subset_Icc_self ht'_Ico⟩, hray_W0 t' ht'_Ico⟩
    exact cm1_propIII11_no_closed_graph_circle_around_vertical embedded regular minimal hUloc_open D_loc hDloc
      hps_mem hps_vert hρ_pos (by rw [hYps, map_zero, norm_zero]; exact hρ_pos) hclW0_sub hclW0_comp
      hγ_cont hγ_spec hγu0_cl
  -- Step 2: 1D IVT on the connected domain `S_step := {w ∈ S_out | w + 2πi ∈ S_out}` gives strict chirality dichotomy!
  let S_step : Set ℂ := {w : ℂ | w ∈ S_out ∧ w + logarithmicGraphStep ∈ S_out}
  have hSstep_conv : Convex ℝ S_step := by
    have hSout_conv : Convex ℝ S_out := by
      intro x hx y hy a b ha hb hab
      have hre : (a • x + b • y).re = a * x.re + b * y.re := by
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have him : (a • x + b • y).im = a * x.im + b * y.im := by
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hre]; rcases eq_or_lt_of_le ha with rfl | ha'
        · simp at hab; subst hab; simpa using hy.1
        · have h1 := mul_lt_mul_of_pos_left hx.1 ha'; have h2 := mul_le_mul_of_nonneg_left hy.1.le hb
          have h3 : a * Real.log r_in + b * Real.log r_in = Real.log r_in := by rw [← add_mul, hab, one_mul]
          linarith only [h1, h2, h3]
      · rw [hre]; rcases eq_or_lt_of_le ha with rfl | ha'
        · simp at hab; subst hab; simpa using hy.2.1
        · have h1 := mul_lt_mul_of_pos_left hx.2.1 ha'; have h2 := mul_le_mul_of_nonneg_left hy.2.1.le hb
          have h3 : a * Real.log r_out + b * Real.log r_out = Real.log r_out := by rw [← add_mul, hab, one_mul]
          linarith only [h1, h2, h3]
      · rw [him]; rcases eq_or_lt_of_le ha with rfl | ha'
        · simp at hab; subst hab; simpa using hy.2.2.1
        · have h1 := mul_lt_mul_of_pos_left hx.2.2.1 ha'; have h2 := mul_le_mul_of_nonneg_left hy.2.2.1.le hb
          have h3 : a * (-Real.pi) + b * (-Real.pi) = -Real.pi := by rw [← add_mul, hab, one_mul]
          linarith only [h1, h2, h3]
      · rw [him]; rcases eq_or_lt_of_le ha with rfl | ha'
        · simp at hab; subst hab; simpa using hy.2.2.2
        · have h1 := mul_lt_mul_of_pos_left hx.2.2.2 ha'; have h2 := mul_le_mul_of_nonneg_left hy.2.2.2.le hb
          have h3 : a * (-Real.pi + 2 * Real.pi * (N : ℝ)) + b * (-Real.pi + 2 * Real.pi * (N : ℝ)) =
              -Real.pi + 2 * Real.pi * (N : ℝ) := by rw [← add_mul, hab, one_mul]
          linarith only [h1, h2, h3]
    intro x hx y hy a b ha hb hab
    refine ⟨hSout_conv hx.1 hy.1 ha hb hab, ?_⟩
    have heq : (a • x + b • y) + logarithmicGraphStep = a • (x + logarithmicGraphStep) + b • (y + logarithmicGraphStep) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    rw [heq]; exact hSout_conv hx.2 hy.2 ha hb hab
  have hdich : (∀ w ∈ S_out, w + logarithmicGraphStep ∈ S_out → u_g (w + logarithmicGraphStep) < u_g w) ∨
      (∀ w ∈ S_out, w + logarithmicGraphStep ∈ S_out → u_g w < u_g (w + logarithmicGraphStep)) := by
    by_cases hne : S_step.Nonempty
    · obtain ⟨w₀, hw₀⟩ := hne
      have hug_c : ContinuousOn u_g S_out := fun w hw =>
        ((hΨ_p _ (hshift_in w hw)).2.2.1.continuousAt.comp (f := fun z => z + logarithmicGraphStep)
          (continuousAt_id.add continuousAt_const)).continuousWithinAt
      have hdiff_c : ContinuousOn (fun w => u_g (w + logarithmicGraphStep) - u_g w) S_step :=
        (hug_c.comp (continuous_id.add continuous_const).continuousOn (fun _ h => h.2)).sub (hug_c.mono fun _ h => h.1)
      rcases lt_or_gt_of_ne (hne_step w₀ hw₀.1 hw₀.2) with hlt0 | hgt0
      · left; intro w hw hw'
        by_contra hge; push Not at hge
        obtain ⟨m, hm, hm0⟩ := (hSstep_conv.isPreconnected.image _ hdiff_c).Icc_subset
          (mem_image_of_mem _ hw₀) (mem_image_of_mem _ ⟨hw, hw'⟩)
          (show (0 : ℝ) ∈ Icc (u_g (w₀ + logarithmicGraphStep) - u_g w₀) (u_g (w + logarithmicGraphStep) - u_g w) from
            ⟨by linarith only [hlt0], by linarith only [hge]⟩)
        exact hne_step m hm.1 hm.2 (by linarith only [hm0])
      · right; intro w hw hw'
        by_contra hle; push Not at hle
        obtain ⟨m, hm, hm0⟩ := (hSstep_conv.isPreconnected.image _ hdiff_c).Icc_subset
          (mem_image_of_mem _ ⟨hw, hw'⟩) (mem_image_of_mem _ hw₀)
          (show (0 : ℝ) ∈ Icc (u_g (w + logarithmicGraphStep) - u_g w) (u_g (w₀ + logarithmicGraphStep) - u_g w₀) from
            ⟨by linarith only [hle], by linarith only [hgt0]⟩)
        exact hne_step m hm.1 hm.2 (by linarith only [hm0])
    · left; intro w hw hw'; exact absurd ⟨w, hw, hw'⟩ hne
  -- Step 3: Strict monotonicity gives `InjOn Ψ_g S_out`!
  have hΨ_inj : InjOn Ψ_g S_out := by
    obtain ⟨σ, hstep_mono⟩ : ∃ σ : ℝ,
        ∀ w ∈ S_out, w + logarithmicGraphStep ∈ S_out → σ * u_g (w + logarithmicGraphStep) < σ * u_g w := by
      rcases hdich with hdec | hinc
      · exact ⟨1, fun w hw hw' => by simpa using hdec w hw hw'⟩
      · exact ⟨-1, fun w hw hw' => by linarith only [hinc w hw hw']⟩
    have hiter_mono : ∀ m : ℕ, 1 ≤ m → ∀ w ∈ S_out, w + (m : ℂ) * logarithmicGraphStep ∈ S_out →
        σ * u_g (w + (m : ℂ) * logarithmicGraphStep) < σ * u_g w := by
      intro m hm; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
      clear hm
      induction j with
      | zero => intro w hw hw'; simpa using hstep_mono w hw (by simpa using hw')
      | succ j ih =>
        intro w hw hw'
        have hstep_eq : w + ((j + 1 + 1 : ℕ) : ℂ) * logarithmicGraphStep =
            (w + ((j + 1 : ℕ) : ℂ) * logarithmicGraphStep) + logarithmicGraphStep := by push_cast; ring
        have hmid_mem : w + ((j + 1 : ℕ) : ℂ) * logarithmicGraphStep ∈ S_out := by
          have hre : (w + ((j + 1 : ℕ) : ℂ) * logarithmicGraphStep).re = w.re := by simp [logarithmicGraphStep]
          have him : (w + ((j + 1 : ℕ) : ℂ) * logarithmicGraphStep).im = w.im + ((j + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
            simp [logarithmicGraphStep]
          have him' : (w + ((j + 1 + 1 : ℕ) : ℂ) * logarithmicGraphStep).im =
              (w + ((j + 1 : ℕ) : ℂ) * logarithmicGraphStep).im + 2 * Real.pi := by
            rw [hstep_eq]; simp [logarithmicGraphStep]
          have hj0 : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          have h2 := hw'.2.2.2; rw [him'] at h2
          exact ⟨by rw [hre]; exact hw.1, by rw [hre]; exact hw.2.1,
            by rw [him]; nlinarith only [hw.2.2.1, hj0, hpi], by linarith only [h2, hpi]⟩
        have h1 := ih w hw hmid_mem
        rw [hstep_eq] at hw' ⊢
        exact (hstep_mono _ hmid_mem hw').trans h1
    intro w₁ hw₁ w₂ hw₂ hΨeq
    have hexp_eq : Complex.exp w₁ = Complex.exp w₂ := by
      have h1 := (hΨ_p _ (hshift_in w₁ hw₁)).2.1
      have h2 := (hΨ_p _ (hshift_in w₂ hw₂)).2.1
      change Ψ_raw (w₁ + logarithmicGraphStep) = Ψ_raw (w₂ + logarithmicGraphStep) at hΨeq
      rw [hΨeq] at h1
      have hlg := h1.symm.trans h2
      have hexp_sh : Complex.exp (w₁ + logarithmicGraphStep) = Complex.exp (w₂ + logarithmicGraphStep) := by
        apply Complex.ext
        · have := congrFun hlg 0; simpa [logarithmicGraph] using this
        · have := congrFun hlg 1; simpa [logarithmicGraph] using this
      simpa [Complex.exp_add, show Complex.exp logarithmicGraphStep = 1 by simp [logarithmicGraphStep]] using hexp_sh
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
    obtain ⟨k, hk⟩ := hexp_eq
    have hu_eq : u_g w₁ = u_g w₂ := by
      have h1 := (hΨ_p _ (hshift_in w₁ hw₁)).2.1
      have h2 := (hΨ_p _ (hshift_in w₂ hw₂)).2.1
      change Ψ_raw (w₁ + logarithmicGraphStep) = Ψ_raw (w₂ + logarithmicGraphStep) at hΨeq
      rw [hΨeq] at h1
      have := congrFun (h1.symm.trans h2) 2; simpa [logarithmicGraph, u_g] using this
    rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
    · obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨(-k).toNat, by omega⟩
      have hm1 : 1 ≤ m := by omega
      have hw2_eq : w₂ = w₁ + (m : ℂ) * logarithmicGraphStep := by rw [hk, hm_eq]; unfold logarithmicGraphStep; push_cast; ring
      rw [hw2_eq] at hw₂ hu_eq
      exact absurd (congrArg (σ * ·) hu_eq.symm) (ne_of_lt (hiter_mono m hm1 w₁ hw₁ hw₂))
    · simpa using hk
    · obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.toNat, by omega⟩
      have hm1 : 1 ≤ m := by omega
      have hw1_eq : w₁ = w₂ + (m : ℂ) * logarithmicGraphStep := by rw [hk, hm_eq]; unfold logarithmicGraphStep; push_cast; ring
      rw [hw1_eq] at hw₁ hu_eq
      exact absurd (congrArg (σ * ·) hu_eq) (ne_of_lt (hiter_mono m hm1 w₂ hw₂ hw₁))
  exact ⟨hΨ_inj, hdich⟩


end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_propIII11_no_closing_and_inj
