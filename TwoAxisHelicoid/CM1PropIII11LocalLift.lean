import TwoAxisHelicoid.CM1PropIII11NonVert
import TwoAxisHelicoid.TubeLiftContinuation

/-!
# CM I Proposition III.1.1 — Stage 3B-1: Local Annular Sector Lift

Defines the log-polar sector coordinates and proves `cm1_propIII11_local_annular_lift`:
any sandwiched seed `(q_seed, w_seed) ∈ U_loc × cm1PropIII11LocalSector r θ_c` lifts cleanly
across the entire local annular sector `A(r) = (log (0.90 r), log (1.10 r)) × (θ_c - π / 5, θ_c + π / 5)`
via `cm1_propIII11_middle_nonvertical` (`CM1PropIII11NonVert`) and `convex_exhaustion_lift`
(`TubeLiftContinuation`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric InnerProductSpace Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Sector definitions & log-polar coordinate near ray `θ_c` -/

/-- Branch of complex logarithm centered along the ray `θ_c`. -/
def cm1PropIII11SectorLog (θ_c : ℝ) (z : ℂ) : ℂ :=
  (Real.log ‖z‖ : ℂ) + ((θ_c + Complex.arg (z * Complex.exp (-((θ_c : ℂ) * I))) : ℝ) : ℂ) * I

/-- Local annular log-polar sector around radius `r` and ray `θ_c`. -/
def cm1PropIII11LocalSector (r θ_c : ℝ) : Set ℂ :=
  {w : ℂ | Real.log (0.90 * r) < w.re ∧ w.re < Real.log (1.10 * r) ∧
    θ_c - Real.pi / 5 < w.im ∧ w.im < θ_c + Real.pi / 5}

/-- Full log-polar sector `(log r_lo, log r_hi) × (θ_c - π / 5, θ_c + π / 5)`. -/
def cm1PropIII11FullSector (r_lo r_hi θ_c : ℝ) : Set ℂ :=
  {w : ℂ | Real.log r_lo < w.re ∧ w.re < Real.log r_hi ∧
    θ_c - Real.pi / 5 < w.im ∧ w.im < θ_c + Real.pi / 5}

/-- Exact inversion, modulus, and angle bounds for `cm1PropIII11SectorLog θ_c z` near `ρ e^{i θ_c}`. -/
theorem cm1_propIII11_sector_log_spec {θ_c ρ δ : ℝ} (hρ : 0 < ρ) (_hδ : 0 ≤ δ) (hδρ : δ ≤ 0.08 * ρ)
    {z : ℂ} (hz : ‖z - (ρ : ℂ) * Complex.exp ((θ_c : ℂ) * I)‖ ≤ δ) :
    0.92 * ρ ≤ ‖z‖ ∧ ‖z‖ ≤ 1.08 * ρ ∧
    Complex.exp (cm1PropIII11SectorLog θ_c z) = z ∧
    |Complex.arg (z * Complex.exp (-((θ_c : ℂ) * I)))| < Real.pi / 6 ∧
    (cm1PropIII11SectorLog θ_c z).re = Real.log ‖z‖ ∧
    (cm1PropIII11SectorLog θ_c z).im = θ_c + Complex.arg (z * Complex.exp (-((θ_c : ℂ) * I))) := by
  have hnorm_ray : ‖(ρ : ℂ) * Complex.exp ((θ_c : ℂ) * I)‖ = ρ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hlo : 0.92 * ρ ≤ ‖z‖ := by
    have htri := norm_sub_norm_le ((ρ : ℂ) * Complex.exp ((θ_c : ℂ) * I)) z
    rw [norm_sub_rev, hnorm_ray] at htri; linarith only [htri, hz, hδρ]
  have hhi : ‖z‖ ≤ 1.08 * ρ := by
    have htri := norm_sub_norm_le z ((ρ : ℂ) * Complex.exp ((θ_c : ℂ) * I))
    rw [hnorm_ray] at htri; linarith only [htri, hz, hδρ]
  have hz_pos : 0 < ‖z‖ := by linarith only [hlo, hρ]
  let u : ℂ := z * Complex.exp (-((θ_c : ℂ) * I))
  have hu_norm : ‖u‖ = ‖z‖ := by
    dsimp only [u]; rw [norm_mul, show -((θ_c : ℂ) * I) = ((-θ_c : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hu_diff : ‖u - (ρ : ℂ)‖ ≤ δ := by
    have h1 : u - (ρ : ℂ) = (z - (ρ : ℂ) * Complex.exp ((θ_c : ℂ) * I)) * Complex.exp (-((θ_c : ℂ) * I)) := by
      dsimp only [u]; rw [sub_mul, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    rw [h1, norm_mul, show -((θ_c : ℂ) * I) = ((-θ_c : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hz
  have hu_re : 0.92 * ρ ≤ u.re := by
    have h1 := (Complex.abs_re_le_norm (u - (ρ : ℂ))).trans hu_diff
    simp only [Complex.sub_re, Complex.ofReal_re] at h1
    linarith only [(abs_le.mp h1).1, hδρ]
  have hexp : Complex.exp (cm1PropIII11SectorLog θ_c z) = z := by
    unfold cm1PropIII11SectorLog
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hz_pos]
    rw [show (((θ_c + Complex.arg u : ℝ) : ℂ) * I) = ((θ_c : ℂ) * I) + ((Complex.arg u : ℂ) * I) by push_cast; ring,
      Complex.exp_add, ← mul_assoc, mul_comm (‖z‖ : ℂ) (Complex.exp ((θ_c : ℂ) * I)), mul_assoc, ← hu_norm,
      Complex.norm_mul_exp_arg_mul_I]
    dsimp only [u]; rw [mul_comm z, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have harg_lt : |Complex.arg u| < Real.pi / 6 := by
    have hu_im : |u.im| ≤ 0.08 * ρ := by
      have h1 := (Complex.abs_im_le_norm (u - (ρ : ℂ))).trans hu_diff
      simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h1
      linarith only [h1, hδρ]
    have hu_norm_le : ‖u‖ ≤ 1.01 * u.re := by
      have hsq_u : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have him_sq : u.im ^ 2 ≤ (0.08 * ρ) ^ 2 := by
        have := abs_le.mp hu_im
        nlinarith only [this.1, this.2, hρ]
      have hsq_le : ‖u‖ ^ 2 ≤ (1.01 * u.re) ^ 2 := by
        nlinarith only [hsq_u, him_sq, hu_re, hρ]
      nlinarith only [hsq_le, norm_nonneg u, hu_re, hρ]
    have hcos_u : 0.98 < Real.cos (Complex.arg u) := by
      rw [Complex.cos_arg (by intro h0; rw [h0, norm_zero] at hu_norm; linarith only [hu_norm, hz_pos])]
      rw [lt_div_iff₀ (by rw [hu_norm]; exact hz_pos)]
      nlinarith only [hu_norm_le, hu_re, hρ]
    have hcos_abs : Real.cos |Complex.arg u| = Real.cos (Complex.arg u) := by
      rcases le_total 0 (Complex.arg u) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, Real.cos_neg]
    have hcos_pi6 : Real.cos (Real.pi / 6) < 0.87 := by
      rw [Real.cos_pi_div_six]
      have hsq : Real.sqrt 3 < 1.74 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith only [hsq]
    have hlt_cos : Real.cos (Real.pi / 6) < Real.cos |Complex.arg u| := by linarith only [hcos_u, hcos_abs, hcos_pi6]
    have habs_mem : |Complex.arg u| ∈ Icc (0 : ℝ) Real.pi :=
      ⟨abs_nonneg _, abs_le.mpr ⟨(Complex.neg_pi_lt_arg u).le, Complex.arg_le_pi u⟩⟩
    have hpi6_mem : Real.pi / 6 ∈ Icc (0 : ℝ) Real.pi := ⟨by positivity, by linarith only [Real.pi_pos]⟩
    by_contra hge; push Not at hge
    have hle := Real.strictAntiOn_cos.antitoneOn hpi6_mem habs_mem hge
    linarith only [hle, hlt_cos]
  exact ⟨hlo, hhi, hexp, harg_lt, by simp [cm1PropIII11SectorLog], by simp [cm1PropIII11SectorLog]⟩

theorem cm1_propIII11_localSector_open (r θ_c : ℝ) : IsOpen (cm1PropIII11LocalSector r θ_c) := by
  have h1 : IsOpen {w : ℂ | Real.log (0.90 * r) < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {w : ℂ | w.re < Real.log (1.10 * r)} := isOpen_lt Complex.continuous_re continuous_const
  have h3 : IsOpen {w : ℂ | θ_c - Real.pi / 5 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have h4 : IsOpen {w : ℂ | w.im < θ_c + Real.pi / 5} := isOpen_lt Complex.continuous_im continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

theorem cm1_propIII11_fullSector_open (r_lo r_hi θ_c : ℝ) :
    IsOpen (cm1PropIII11FullSector r_lo r_hi θ_c) := by
  have h1 : IsOpen {w : ℂ | Real.log r_lo < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {w : ℂ | w.re < Real.log r_hi} := isOpen_lt Complex.continuous_re continuous_const
  have h3 : IsOpen {w : ℂ | θ_c - Real.pi / 5 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have h4 : IsOpen {w : ℂ | w.im < θ_c + Real.pi / 5} := isOpen_lt Complex.continuous_im continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

private lemma cm1_propIII11_localSector_exp_in_ball {r θ_c : ℝ} (hr : 0 < r)
    {w : ℂ} (hw : w ∈ cm1PropIII11LocalSector r θ_c) :
    Complex.exp w ∈ ball (spatialGraphProjection 0 1 ![r * Real.cos θ_c, r * Real.sin θ_c, 0]) (0.85 * (0.95 * r)) := by
  rw [mem_ball, dist_eq_norm]
  have hr_lo : 0.90 * r < Real.exp w.re := by
    calc 0.90 * r = Real.exp (Real.log (0.90 * r)) := (Real.exp_log (by positivity)).symm
      _ < Real.exp w.re := Real.exp_lt_exp.mpr hw.1
  have hr_hi : Real.exp w.re < 1.10 * r := by
    calc Real.exp w.re < Real.exp (Real.log (1.10 * r)) := Real.exp_lt_exp.mpr hw.2.1
      _ = 1.10 * r := Real.exp_log (by positivity)
  have hang : |w.im - θ_c| ≤ Real.pi / 5 := abs_le.mpr ⟨by linarith only [hw.2.2.1], by linarith only [hw.2.2.2]⟩
  have hcos : (0.80 : ℝ) ≤ Real.cos (w.im - θ_c) := cm1_propIII11_cos_ge_080 hang
  have hsq : ‖Complex.exp w - spatialGraphProjection 0 1 ![r * Real.cos θ_c, r * Real.sin θ_c, 0]‖ ^ 2 ≤
      (0.68 * r) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (Complex.exp w - spatialGraphProjection 0 1 ![r * Real.cos θ_c, r * Real.sin θ_c, 0]).re =
        Real.exp w.re * Real.cos w.im - r * Real.cos θ_c := by
      simp only [Complex.sub_re, Complex.exp_re, spatialGraphProjection, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe,
        Complex.equivRealProdCLM_symm_apply, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.I_re, Complex.I_im, Matrix.cons_val_zero]
      ring
    have him : (Complex.exp w - spatialGraphProjection 0 1 ![r * Real.cos θ_c, r * Real.sin θ_c, 0]).im =
        Real.exp w.re * Real.sin w.im - r * Real.sin θ_c := by
      simp only [Complex.sub_im, Complex.exp_im, spatialGraphProjection, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe,
        Complex.equivRealProdCLM_symm_apply, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
    rw [hre, him]
    have htrig : (Real.exp w.re * Real.cos w.im - r * Real.cos θ_c) *
          (Real.exp w.re * Real.cos w.im - r * Real.cos θ_c) +
        (Real.exp w.re * Real.sin w.im - r * Real.sin θ_c) *
          (Real.exp w.re * Real.sin w.im - r * Real.sin θ_c) =
        Real.exp w.re ^ 2 + r ^ 2 - 2 * Real.exp w.re * r * Real.cos (w.im - θ_c) := by
      rw [Real.cos_sub]
      linear_combination Real.exp w.re ^ 2 * Real.cos_sq_add_sin_sq w.im + r ^ 2 * Real.cos_sq_add_sin_sq θ_c
    have hmul_cos : 0.80 * (Real.exp w.re * r) ≤ Real.exp w.re * r * Real.cos (w.im - θ_c) := by
      have hpos : 0 < Real.exp w.re * r := mul_pos (Real.exp_pos w.re) hr
      nlinarith only [hcos, hpos]
    rw [htrig]; nlinarith only [hmul_cos, hr_lo, hr_hi, hr]
  have hle : ‖Complex.exp w - spatialGraphProjection 0 1 ![r * Real.cos θ_c, r * Real.sin θ_c, 0]‖ ≤ 0.68 * r := by
    nlinarith only [hsq, norm_nonneg (Complex.exp w - spatialGraphProjection 0 1 ![r * Real.cos θ_c, r * Real.sin θ_c, 0]), hr]
  linarith only [hle, hr]

private lemma cm1_propIII11_local_log_section
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {U : Set M} (hUopen : IsOpen U)
    {S : Set ℂ} (hSopen : IsOpen S)
    {v_lo v_hi : ℂ → ℝ} (hvlo_cont : ContinuousOn v_lo (Complex.exp '' S))
    (hvhi_cont : ContinuousOn v_hi (Complex.exp '' S))
    {q : M} {w : ℂ} (hqU : q ∈ U) (hwS : w ∈ S)
    (hproj : spatialGraphProjection 0 1 (Y q) = Complex.exp w)
    (hlo : v_lo (Complex.exp w) < Y q 2) (hhi : Y q 2 < v_hi (Complex.exp w))
    (hnonvert : Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q))) :
    ∃ δ : ℝ, 0 < δ ∧
      ∃ σ : ℂ → M,
        σ w = q ∧
        ContinuousOn σ (ball w δ) ∧
        ContDiffAt ℝ ∞ (fun z => Y (σ z) 2) w ∧
        (∀ z ∈ ball w δ, z ∈ S ∧ σ z ∈ U ∧
          spatialGraphProjection 0 1 (Y (σ z)) = Complex.exp z ∧
          v_lo (Complex.exp z) < Y (σ z) 2 ∧ Y (σ z) 2 < v_hi (Complex.exp z)) ∧
        (∃ O ∈ 𝓝 q, ∀ m ∈ O, ∀ z ∈ ball w δ,
          spatialGraphProjection 0 1 (Y m) = Complex.exp z → m = σ z) := by
  let c := chartAt ℂ q
  let z₀ := c q
  have hqc : q ∈ c.source := mem_chart_source ℂ q
  have hz₀ : z₀ ∈ c.target := c.map_source hqc
  let P : ℂ → ℂ := (spatialGraphProjection 0 1 ∘ Y) ∘ c.symm
  have hP_sm : ContDiffAt ℝ ∞ P z₀ :=
    (spatialGraphProjection 0 1).contDiff.contDiffAt.comp z₀ (regular q z₀ hz₀).1
  have hP_bij : Bijective (fderiv ℝ P z₀) :=
    ⟨hnonvert, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
      (f := (fderiv ℝ P z₀).toLinearMap)).mp hnonvert⟩
  let A : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℝ P z₀).toLinearMap hP_bij).toContinuousLinearEquiv
  have hP_strict : HasStrictFDerivAt P A.toContinuousLinearMap z₀ :=
    hP_sm.hasStrictFDerivAt (by simp)
  let e := hP_strict.toOpenPartialHomeomorph P
  have hz₀_e : z₀ ∈ e.source := hP_strict.mem_toOpenPartialHomeomorph_source
  have hez₀ : e z₀ = Complex.exp w := by
    change spatialGraphProjection 0 1 (Y (c.symm z₀)) = Complex.exp w
    rw [c.left_inv hqc]; exact hproj
  let V_src : Set ℂ := e.source ∩ (c.target ∩ c.symm ⁻¹' U)
  have hV_open : IsOpen V_src :=
    e.open_source.inter (c.continuousOn_symm.isOpen_inter_preimage c.open_target hUopen)
  have hz₀_V : z₀ ∈ V_src := ⟨hz₀_e, hz₀, by simpa [z₀, c.left_inv hqc] using hqU⟩
  let W_dom : Set ℂ := e.target ∩ e.symm ⁻¹' V_src
  have hW_open : IsOpen W_dom := e.continuousOn_symm.isOpen_inter_preimage e.open_target hV_open
  have hexpw_W : Complex.exp w ∈ W_dom := by
    refine ⟨hez₀ ▸ e.map_source hz₀_e, ?_⟩
    change e.symm (Complex.exp w) ∈ V_src
    rw [← hez₀, e.left_inv hz₀_e]; exact hz₀_V
  let σ : ℂ → M := fun z => c.symm (e.symm (Complex.exp z))
  have hσw : σ w = q := by dsimp only [σ]; rw [← hez₀, e.left_inv hz₀_e, c.left_inv hqc]
  have hYσ_contAt : ContinuousAt (fun z => Y (σ z) 2) w := by
    have hY_at : ContinuousAt (Y ∘ c.symm) z₀ := (regular q z₀ hz₀).1.continuousAt
    have h1 : ContinuousAt (fun z => (Y ∘ c.symm) (e.symm (Complex.exp z))) w :=
      ContinuousAt.comp (g := Y ∘ c.symm) (f := fun z => e.symm (Complex.exp z))
        (by rw [← hez₀, e.left_inv hz₀_e]; exact hY_at)
        (ContinuousAt.comp (g := e.symm) (f := Complex.exp)
          (e.symm.continuousAt (hez₀ ▸ e.map_source hz₀_e)) Complex.continuous_exp.continuousAt)
    exact (continuous_apply 2).continuousAt.comp h1
  have hvlo_at : ContinuousAt (fun z => v_lo (Complex.exp z)) w :=
    (hvlo_cont.comp Complex.continuous_exp.continuousOn (mapsTo_image Complex.exp S)).continuousAt
      (hSopen.mem_nhds hwS)
  have hvhi_at : ContinuousAt (fun z => v_hi (Complex.exp z)) w :=
    (hvhi_cont.comp Complex.continuous_exp.continuousOn (mapsTo_image Complex.exp S)).continuousAt
      (hSopen.mem_nhds hwS)
  have hnear : ∀ᶠ z in 𝓝 w, z ∈ S ∧ Complex.exp z ∈ W_dom ∧
      v_lo (Complex.exp z) < Y (σ z) 2 ∧ Y (σ z) 2 < v_hi (Complex.exp z) := by
    filter_upwards [hSopen.mem_nhds hwS,
      Complex.continuous_exp.continuousAt.preimage_mem_nhds (hW_open.mem_nhds hexpw_W),
      hvlo_at.eventually_lt hYσ_contAt (by rwa [hσw]),
      hYσ_contAt.eventually_lt hvhi_at (by rwa [hσw])] with z hz hW h1 h2
    exact ⟨hz, hW, h1, h2⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnear
  have he_symm_sm : ContDiffAt ℝ ∞ e.symm (Complex.exp w) := by
    have hsm' : ContDiffAt ℝ ∞ e.symm (e z₀) := hP_sm.to_localInverse hP_strict.hasFDerivAt (by simp)
    simpa only [hez₀] using hsm'
  have hYσ_sm : ContDiffAt ℝ ∞ (fun z => Y (σ z) 2) w := by
    have hexp_sm : ContDiffAt ℝ ∞ Complex.exp w :=
      (Complex.contDiff_exp (𝕜 := ℂ)).contDiffAt.restrict_scalars ℝ
    have hes_exp : ContDiffAt ℝ ∞ (fun z => e.symm (Complex.exp z)) w := he_symm_sm.comp w hexp_sm
    have hYc_sm : ContDiffAt ℝ ∞ (Y ∘ c.symm) (e.symm (Complex.exp w)) := by
      rw [← hez₀, e.left_inv hz₀_e]; exact (regular q z₀ hz₀).1
    have hcomp : ContDiffAt ℝ ∞ (fun z => (Y ∘ c.symm) (e.symm (Complex.exp z))) w :=
      ContDiffAt.comp (g := Y ∘ c.symm) (f := fun z => e.symm (Complex.exp z)) w hYc_sm hes_exp
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff.contDiffAt.comp w hcomp
  refine ⟨δ, hδ_pos, σ, hσw, ?_, hYσ_sm, ?_, ?_⟩
  · intro z hz
    have hW := (hδ_sub hz).2.1
    have h1 : ContinuousAt (fun x => e.symm (Complex.exp x)) z :=
      ContinuousAt.comp (g := e.symm) (f := Complex.exp)
        (e.symm.continuousAt hW.1) Complex.continuous_exp.continuousAt
    exact (ContinuousAt.comp (g := c.symm) (f := fun x => e.symm (Complex.exp x))
      (c.continuousAt_symm hW.2.2.1) h1).continuousWithinAt
  · intro z hz
    obtain ⟨hzS, hW, h1, h2⟩ := hδ_sub hz
    refine ⟨hzS, hW.2.2.2, ?_, h1, h2⟩
    change P (e.symm (Complex.exp z)) = Complex.exp z
    exact e.right_inv hW.1
  · let O : Set M := c.source ∩ c ⁻¹' e.source
    have hO_open : IsOpen O := c.continuousOn.isOpen_inter_preimage c.open_source e.open_source
    refine ⟨O, hO_open.mem_nhds ⟨hqc, hz₀_e⟩, fun m hm z hz hpm => ?_⟩
    have hW := (hδ_sub hz).2.1
    have he_eq : e (c m) = e (e.symm (Complex.exp z)) := by
      rw [e.right_inv hW.1]
      change spatialGraphProjection 0 1 (Y (c.symm (c m))) = Complex.exp z
      rw [c.left_inv hm.1]; exact hpm
    have hcm : c m = e.symm (Complex.exp z) := e.injOn hm.2 (e.map_target hW.1) he_eq
    calc m = c.symm (c m) := (c.left_inv hm.1).symm
      _ = σ z := congrArg c.symm hcm

/-! ### 2. Local annular sector lift (`cm1_propIII11_local_annular_lift`) -/

/-- **Local annular sector lift**: lifts a sandwiched seed `(q_seed, w_seed) ∈ U_loc × A(r)`
across the entire open local annular sector `A(r) = cm1PropIII11LocalSector r θ_c` via
`cm1_propIII11_middle_nonvertical` + `convex_exhaustion_lift`. -/
theorem cm1_propIII11_local_annular_lift
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {R_loc : ℝ} (hR_loc : 0 < R_loc)
    {U_loc : Set M} {p_loc : M} (hUloc_open : IsOpen U_loc) (hploc_mem : p_loc ∈ U_loc)
    (D_loc : closedBall (0 : ℂ) 1 ≃ₜ closure U_loc)
    (hDloc : ∀ z : closedBall (0 : ℂ) 1, z.1 ∈ ball (0 : ℂ) 1 ↔ (D_loc z).1 ∈ U_loc)
    (hUloc_maps : MapsTo (coordinateToEuclidean ∘ Y) U_loc (ball (0 : 𝔼) R_loc))
    (hUloc_fr : ∀ q ∈ frontier U_loc, coordinateToEuclidean (Y q) ∈ sphere (0 : 𝔼) R_loc)
    (htransv_loc : ∀ q : M, dist (coordinateToEuclidean (Y q)) (0 : 𝔼) = R_loc → ∃ a : M,
      q ∈ (chartAt ℂ a).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
          (0 : 𝔼) - coordinateToEuclidean (Y q)⟫ ≠ 0)
    {r h_slab θ_c : ℝ} (hr : 0 < r) (hr_le : r ≤ 0.20 * R_loc)
    (hh_le : h_slab ≤ cm1PropIII11SepSlabRatio * (0.42 * r))
    (hUloc_slab : ∀ q ∈ closure U_loc, |Y q 2| ≤ h_slab)
    {v_lo v_hi : ℂ → ℝ}
    (hvlo_sm : ContDiffOn ℝ ∞ v_lo (ball (spatialGraphProjection 0 1 ![r * Real.cos θ_c, r * Real.sin θ_c, 0]) (0.85 * (0.95 * r))))
    (hvhi_sm : ContDiffOn ℝ ∞ v_hi (ball (spatialGraphProjection 0 1 ![r * Real.cos θ_c, r * Real.sin θ_c, 0]) (0.85 * (0.95 * r))))
    (hvlo_grad : ∀ w ∈ ball (spatialGraphProjection 0 1 ![r * Real.cos θ_c, r * Real.sin θ_c, 0]) (0.85 * (0.95 * r)),
      ∀ u : ℂ, |fderiv ℝ v_lo w u| ≤ (1 / 1000 : ℝ) * ‖u‖)
    (hvhi_grad : ∀ w ∈ ball (spatialGraphProjection 0 1 ![r * Real.cos θ_c, r * Real.sin θ_c, 0]) (0.85 * (0.95 * r)),
      ∀ u : ℂ, |fderiv ℝ v_hi w u| ≤ (1 / 1000 : ℝ) * ‖u‖)
    (hv_miss : ∀ q ∈ U_loc,
      spatialGraphProjection 0 1 (Y q) ∈ ball (spatialGraphProjection 0 1 ![r * Real.cos θ_c, r * Real.sin θ_c, 0]) (0.85 * (0.95 * r)) →
      Y q 2 ≠ v_lo (spatialGraphProjection 0 1 (Y q)) ∧ Y q 2 ≠ v_hi (spatialGraphProjection 0 1 (Y q)))
    {a_bot a_top : M} (habU : a_bot ∈ U_loc) (hatU : a_top ∈ U_loc)
    (hab_near : dist (coordinateToEuclidean (Y a_bot))
      (coordinateToEuclidean ![0.30 * r * Real.cos θ_c, 0.30 * r * Real.sin θ_c, 0]) < 0.012 * r)
    (hat_near : dist (coordinateToEuclidean (Y a_top))
      (coordinateToEuclidean ![0.30 * r * Real.cos θ_c, 0.30 * r * Real.sin θ_c, 0]) < 0.012 * r)
    (hab_lo : Y a_bot 2 < v_lo (spatialGraphProjection 0 1 (Y a_bot)))
    (hat_hi : v_hi (spatialGraphProjection 0 1 (Y a_top)) < Y a_top 2)
    (hjoin_bt : a_top ∈ connectedComponentIn (U_loc ∩ (spatialGraphProjection 0 1 ∘ Y) ⁻¹'
      ball (spatialGraphProjection 0 1 ![0.30 * r * Real.cos θ_c, 0.30 * r * Real.sin θ_c, 0]) (0.85 * (0.42 * r)))
      a_bot)
    {q_seed : M} {w_seed : ℂ} (hqsU : q_seed ∈ U_loc) (hws_mem : w_seed ∈ cm1PropIII11LocalSector r θ_c)
    (hseed_proj : spatialGraphProjection 0 1 (Y q_seed) = Complex.exp w_seed)
    (hseed_lo : v_lo (Complex.exp w_seed) < Y q_seed 2)
    (hseed_hi : Y q_seed 2 < v_hi (Complex.exp w_seed)) :
    ∃ (Ψ : ℂ → M) (u : ℂ → ℝ),
      ContinuousOn Ψ (cm1PropIII11LocalSector r θ_c) ∧
      Ψ w_seed = q_seed ∧
      ∀ w ∈ cm1PropIII11LocalSector r θ_c,
        Ψ w ∈ U_loc ∧
        Y (Ψ w) = logarithmicGraph u w ∧
        ContDiffAt ℝ ∞ u w ∧
        v_lo (Complex.exp w) < u w ∧ u w < v_hi (Complex.exp w) ∧
        Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ (Ψ w)).symm) ((chartAt ℂ (Ψ w)) (Ψ w))) := by
  classical
  let S_loc : Set ℂ := cm1PropIII11LocalSector r θ_c
  have hS_open : IsOpen S_loc := cm1_propIII11_localSector_open r θ_c
  have hclU_comp : IsCompact (closure U_loc) := by
    have h1 : IsCompact (univ : Set (closedBall (0 : ℂ) 1)) :=
      (isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)).isCompact_univ
    have hEq : closure U_loc = (Subtype.val : closure U_loc → M) '' (D_loc '' univ) := by
      rw [Set.image_univ, D_loc.surjective.range_eq]; simp
    rw [hEq]; exact (h1.image D_loc.continuous).image continuous_subtype_val
  have hCge1 : (1 : ℝ) ≤ universalStableCurvatureConstant := universalStableCurvatureConstant_ge_one
  have hh_tiny : h_slab ≤ r / 10 ^ 13 := by
    have hrat : cm1PropIII11SepSlabRatio ≤ 1 / 10 ^ 13 := by
      unfold cm1PropIII11SepSlabRatio
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [hCge1])
    have h1 : h_slab ≤ (1 / 10 ^ 13) * (0.42 * r) := hh_le.trans (mul_le_mul_of_nonneg_right hrat (by positivity))
    linarith only [h1, hr]
  have hexp_sub : Complex.exp '' S_loc ⊆
      ball (spatialGraphProjection 0 1 ![r * Real.cos θ_c, r * Real.sin θ_c, 0]) (0.85 * (0.95 * r)) := by
    rintro _ ⟨w, hw, rfl⟩; exact cm1_propIII11_localSector_exp_in_ball hr hw
  let E_sub := {p : M × ℂ // p.1 ∈ U_loc ∧ p.2 ∈ S_loc ∧
    spatialGraphProjection 0 1 (Y p.1) = Complex.exp p.2 ∧
    v_lo (Complex.exp p.2) < Y p.1 2 ∧ Y p.1 2 < v_hi (Complex.exp p.2)}
  let proj : E_sub → ℂ := fun p => p.1.2
  have hproj_cont : Continuous proj := continuous_snd.comp continuous_subtype_val
  let x_seed : E_sub := ⟨(q_seed, w_seed), hqsU, hws_mem, hseed_proj, hseed_lo, hseed_hi⟩
  have hE_nv : ∀ x : E_sub,
      Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ x.1.1).symm) ((chartAt ℂ x.1.1) x.1.1)) := fun x => by
    have hw := x.2.2.1
    have hr_lo : 0.90 * r ≤ Real.exp x.1.2.re := le_of_lt (by
      calc 0.90 * r = Real.exp (Real.log (0.90 * r)) := (Real.exp_log (by positivity)).symm
        _ < Real.exp x.1.2.re := Real.exp_lt_exp.mpr hw.1)
    have hr_hi : Real.exp x.1.2.re ≤ 1.10 * r := le_of_lt (by
      calc Real.exp x.1.2.re < Real.exp (Real.log (1.10 * r)) := Real.exp_lt_exp.mpr hw.2.1
        _ = 1.10 * r := Real.exp_log (by positivity))
    have hang : |x.1.2.im - θ_c| ≤ Real.pi / 5 := abs_le.mpr ⟨by linarith only [hw.2.2.1], by linarith only [hw.2.2.2]⟩
    exact cm1_propIII11_middle_nonvertical embedded regular minimal hR_loc hUloc_open hploc_mem
      D_loc hDloc hUloc_maps hUloc_fr htransv_loc hr hr_le hh_le hUloc_slab hvlo_sm hvhi_sm
      hvlo_grad hvhi_grad hv_miss x.2.1 x.2.2.2.1 hr_lo hr_hi hang x.2.2.2.2.1 x.2.2.2.2.2
      habU hatU hab_near hat_near hab_lo hat_hi hjoin_bt
  have hloc_sec : ∀ x : E_sub,
      ∃ δ : ℝ, 0 < δ ∧
        ∃ σ : ℂ → E_sub,
          σ (proj x) = x ∧
          ContinuousOn σ (ball (proj x) δ) ∧
          ContDiffAt ℝ ∞ (fun z => Y (σ z).1.1 2) (proj x) ∧
          (∀ z ∈ ball (proj x) δ, proj (σ z) = z ∧ LocallyInjectiveAt proj (σ z)) ∧
          (∃ O_E ∈ 𝓝 x, ∀ y ∈ O_E, ∀ z ∈ ball (proj x) δ, proj y = z → y = σ z) := by
    intro x
    obtain ⟨δ, hδ_pos, σM, hσM0, hσM_cont, hσM_sm, hσM_mem, O, hO_nhd, hO_uniq⟩ :=
      cm1_propIII11_local_log_section regular hUloc_open hS_open
        (hvlo_sm.continuousOn.mono hexp_sub) (hvhi_sm.continuousOn.mono hexp_sub)
        x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 (hE_nv x)
    let σ : ℂ → E_sub := fun z =>
      if hz : z ∈ ball (proj x) δ then
        ⟨(σM z, z), (hσM_mem z hz).2.1, (hσM_mem z hz).1, (hσM_mem z hz).2.2.1,
          (hσM_mem z hz).2.2.2.1, (hσM_mem z hz).2.2.2.2⟩
      else x
    have hσ_val : ∀ z ∈ ball (proj x) δ, (σ z).1 = (σM z, z) := fun z hz => by
      dsimp only [σ]; split_ifs; rfl
    have hσ_x : σ (proj x) = x := by
      apply Subtype.ext; rw [hσ_val _ (mem_ball_self hδ_pos), hσM0]
    have hσ_cont : ContinuousOn σ (ball (proj x) δ) := by
      have h1 : ContinuousOn (fun z => (σ z).1) (ball (proj x) δ) :=
        (hσM_cont.prodMk continuousOn_id).congr (fun z hz => hσ_val z hz)
      exact continuousOn_iff_continuous_domRestrict.mpr
        (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp h1) _)
    have hσ_sm : ContDiffAt ℝ ∞ (fun z => Y (σ z).1.1 2) (proj x) := by
      refine hσM_sm.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ_pos)] with z hz; rw [hσ_val z hz]
    have hσ_locInj : ∀ z ∈ ball (proj x) δ, LocallyInjectiveAt proj (σ z) := by
      intro z hz
      have hsz := hσM_mem z hz
      have hnvz : Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ (σM z)).symm) ((chartAt ℂ (σM z)) (σM z))) := by
        have h1 := hE_nv (σ z); rwa [show (σ z).1.1 = σM z from congrArg Prod.fst (hσ_val z hz)] at h1
      obtain ⟨δz, hδz_pos, σz, _, _, _, _, Oz, hOz_nhd, hOz_uniq⟩ :=
        cm1_propIII11_local_log_section regular hUloc_open hS_open
          (hvlo_sm.continuousOn.mono hexp_sub) (hvhi_sm.continuousOn.mono hexp_sub)
          hsz.2.1 hsz.1 hsz.2.2.1 hsz.2.2.2.1 hsz.2.2.2.2 hnvz
      let Nz : Set E_sub := {y : E_sub | y.1.1 ∈ Oz ∧ y.1.2 ∈ ball z δz}
      have hNz_nhd : Nz ∈ 𝓝 (σ z) := Filter.inter_mem
        ((continuous_fst.comp continuous_subtype_val).continuousAt.preimage_mem_nhds
          (by change Oz ∈ 𝓝 (σ z).1.1; rw [hσ_val z hz]; exact hOz_nhd))
        (hproj_cont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds
          (by rw [show proj (σ z) = z from by dsimp only [proj]; rw [hσ_val z hz]]; exact mem_ball_self hδz_pos)))
      refine ⟨Nz, hNz_nhd, fun y₁ hy₁ y₂ hy₂ heq => ?_⟩
      apply Subtype.ext; apply Prod.ext
      · rw [hOz_uniq y₁.1.1 hy₁.1 y₁.1.2 hy₁.2 y₁.2.2.2.1, hOz_uniq y₂.1.1 hy₂.1 y₂.1.2 hy₂.2 y₂.2.2.2.1]
        exact congrArg σz heq
      · exact heq
    let O_E : Set E_sub := {y : E_sub | y.1.1 ∈ O ∧ y.1.2 ∈ ball (proj x) δ}
    refine ⟨δ, hδ_pos, σ, hσ_x, hσ_cont, hσ_sm,
      fun z hz => ⟨by dsimp only [proj]; rw [hσ_val z hz], hσ_locInj z hz⟩,
      O_E, Filter.inter_mem
        ((continuous_fst.comp continuous_subtype_val).continuousAt.preimage_mem_nhds hO_nhd)
        (hproj_cont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hδ_pos))),
      fun y hy z hz hpy => ?_⟩
    apply Subtype.ext; rw [hσ_val z hz]; apply Prod.ext
    · exact hO_uniq y.1.1 hy.1 z hz (hpy ▸ y.2.2.2.1)
    · exact hpy
  have hproper : ∀ K : Set ℂ, IsCompact K → K ⊆ S_loc → IsCompact (proj ⁻¹' K) := by
    intro K hKc hKS
    let A : Set (M × ℂ) := {p | p ∈ closure U_loc ×ˢ K ∧
      spatialGraphProjection 0 1 (Y p.1) = Complex.exp p.2 ∧
      v_lo (Complex.exp p.2) ≤ Y p.1 2 ∧ Y p.1 2 ≤ v_hi (Complex.exp p.2)}
    have hA_sub : ∀ p ∈ A, p.1 ∈ U_loc ∧ p.2 ∈ S_loc ∧
        spatialGraphProjection 0 1 (Y p.1) = Complex.exp p.2 ∧
        v_lo (Complex.exp p.2) < Y p.1 2 ∧ Y p.1 2 < v_hi (Complex.exp p.2) := by
      intro p ⟨⟨hpUcl, hpK⟩, hpr, hlo, hhi⟩
      have hpS : p.2 ∈ S_loc := hKS hpK
      have hpU : p.1 ∈ U_loc := by
        by_contra hnot
        have hfr : p.1 ∈ frontier U_loc := ⟨hpUcl, by rwa [hUloc_open.interior_eq]⟩
        have hqR : ‖coordinateToEuclidean (Y p.1)‖ = R_loc := by
          simpa [dist_zero_right] using mem_sphere.mp (hUloc_fr p.1 hfr)
        have hnorm_sq : ‖coordinateToEuclidean (Y p.1)‖ ^ 2 =
            Real.exp p.2.re ^ 2 + (Y p.1 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          have h0 : Y p.1 0 = (Complex.exp p.2).re := by
            simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.re hpr
          have h1 : Y p.1 1 = (Complex.exp p.2).im := by
            simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.im hpr
          simp only [coordinateToEuclidean_apply, Real.norm_eq_abs, sq_abs, h0, h1, Complex.exp_re, Complex.exp_im]
          linear_combination Real.exp p.2.re ^ 2 * Real.cos_sq_add_sin_sq p.2.im
        have hexp_lt : Real.exp p.2.re < 1.10 * r := by
          calc Real.exp p.2.re < Real.exp (Real.log (1.10 * r)) := Real.exp_lt_exp.mpr hpS.2.1
            _ = 1.10 * r := Real.exp_log (by positivity)
        have hz_le : (Y p.1 2) ^ 2 ≤ (r / 10 ^ 13) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((hUloc_slab p.1 hpUcl).trans hh_tiny) 2
        nlinarith only [hqR, hnorm_sq, hexp_lt, hz_le, hr_le, hr, Real.exp_pos p.2.re]
      have hexp_in := cm1_propIII11_localSector_exp_in_ball hr hpS
      have hmiss := hv_miss p.1 hpU (hpr.symm ▸ hexp_in)
      rw [hpr] at hmiss
      exact ⟨hpU, hpS, hpr, lt_of_le_of_ne hlo hmiss.1.symm, lt_of_le_of_ne hhi hmiss.2⟩
    have hA_comp : IsCompact A := by
      have hprod_c : IsCompact (closure U_loc ×ˢ K) := hclU_comp.prod hKc
      let _instCompProd : CompactSpace (closure U_loc ×ˢ K) := isCompact_iff_compactSpace.mp hprod_c
      have hclosed_in : IsClosed {x : (closure U_loc ×ˢ K) | x.1 ∈ A} := by
        have hvlo_c : Continuous (fun x : (closure U_loc ×ˢ K) => v_lo (Complex.exp x.1.2)) :=
          continuousOn_univ.mp ((hvlo_sm.continuousOn.mono hexp_sub).comp
            (Complex.continuous_exp.comp (continuous_snd.comp continuous_subtype_val)).continuousOn
            fun x _ => mem_image_of_mem Complex.exp (hKS x.2.2))
        have hvhi_c : Continuous (fun x : (closure U_loc ×ˢ K) => v_hi (Complex.exp x.1.2)) :=
          continuousOn_univ.mp ((hvhi_sm.continuousOn.mono hexp_sub).comp
            (Complex.continuous_exp.comp (continuous_snd.comp continuous_subtype_val)).continuousOn
            fun x _ => mem_image_of_mem Complex.exp (hKS x.2.2))
        have hY2 : Continuous (fun x : (closure U_loc ×ˢ K) => Y x.1.1 2) :=
          (continuous_apply 2).comp (embedded.continuous.comp (continuous_fst.comp continuous_subtype_val))
        have hpr_c : Continuous (fun x : (closure U_loc ×ˢ K) => spatialGraphProjection 0 1 (Y x.1.1)) :=
          (spatialGraphProjection 0 1).continuous.comp
            (embedded.continuous.comp (continuous_fst.comp continuous_subtype_val))
        have hexp_c : Continuous (fun x : (closure U_loc ×ˢ K) => Complex.exp x.1.2) :=
          Complex.continuous_exp.comp (continuous_snd.comp continuous_subtype_val)
        have hEq : {x : (closure U_loc ×ˢ K) | x.1 ∈ A} =
            {x : (closure U_loc ×ˢ K) | spatialGraphProjection 0 1 (Y x.1.1) = Complex.exp x.1.2} ∩
            ({x : (closure U_loc ×ˢ K) | v_lo (Complex.exp x.1.2) ≤ Y x.1.1 2} ∩
             {x : (closure U_loc ×ˢ K) | Y x.1.1 2 ≤ v_hi (Complex.exp x.1.2)}) := by
          ext x; exact ⟨fun hx => ⟨hx.2.1, hx.2.2.1, hx.2.2.2⟩, fun hx => ⟨x.2, hx.1, hx.2.1, hx.2.2⟩⟩
        rw [hEq]; exact (isClosed_eq hpr_c hexp_c).inter ((isClosed_le hvlo_c hY2).inter (isClosed_le hY2 hvhi_c))
      have himg : A = (Subtype.val : (closure U_loc ×ˢ K) → M × ℂ) '' {x : (closure U_loc ×ˢ K) | x.1 ∈ A} := by
        ext p; constructor
        · intro hp; exact ⟨⟨p, hp.1⟩, hp, rfl⟩
        · rintro ⟨⟨p, _⟩, hp, rfl⟩; exact hp
      rw [himg]; exact hclosed_in.isCompact.image continuous_subtype_val
    have hpre : (Subtype.val : E_sub → M × ℂ) ⁻¹' A = proj ⁻¹' K := by
      ext x; constructor
      · intro hx; exact hx.1.2
      · intro hx; exact ⟨⟨subset_closure x.2.1, hx⟩, x.2.2.2.1, x.2.2.2.2.1.le, x.2.2.2.2.2.le⟩
    have hrange_A : A ⊆ range (Subtype.val : E_sub → M × ℂ) := fun p hp => ⟨⟨p, hA_sub p hp⟩, rfl⟩
    rw [← hpre]; exact (Topology.IsInducing.subtypeVal.isCompact_preimage_iff hrange_A).mpr hA_comp
  have hlift_K : ∀ K : Set ℂ, IsCompact K → Convex ℝ K → K ⊆ S_loc → w_seed ∈ K →
      ∃ φ : ℂ → E_sub, ContinuousOn φ K ∧ (∀ w ∈ K, proj (φ w) = w) ∧ φ w_seed = x_seed := by
    intro K hKc hKconv hKS hwK
    have hPK_comp : IsCompact (proj ⁻¹' K) := hproper K hKc hKS
    let U_cov : E_sub → Set E_sub := fun x =>
      let δ := Classical.choose (hloc_sec x)
      let O_E := Classical.choose (Classical.choose_spec (Classical.choose_spec (hloc_sec x)).2).2.2.2.2
      interior O_E ∩ proj ⁻¹' ball (proj x) (δ / 2)
    obtain ⟨F_fin, hF_cov⟩ := hPK_comp.elim_finite_subcover U_cov
      (fun x => isOpen_interior.inter (isOpen_ball.preimage hproj_cont))
      (fun x _ => mem_iUnion.mpr ⟨x,
        mem_interior_iff_mem_nhds.mpr (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_sec x)).2).2.2.2.2).1,
        mem_ball_self (half_pos (Classical.choose_spec (hloc_sec x)).1)⟩)
    have hF_ne : F_fin.Nonempty := by
      by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
      have := hF_cov (show x_seed ∈ proj ⁻¹' K from hwK); simp [h0] at this
    let r_K : ℝ := (F_fin.image fun x => Classical.choose (hloc_sec x) / 2).min' (hF_ne.image _)
    have hrK_pos : 0 < r_K := by
      have hmem : r_K ∈ F_fin.image (fun x => Classical.choose (hloc_sec x) / 2) :=
        Finset.min'_mem _ (hF_ne.image _)
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
      rw [← hx]; exact half_pos (Classical.choose_spec (hloc_sec x)).1
    have hsec_unif : ∀ x : E_sub, proj x ∈ K →
        ∃ σ : ℂ → E_sub, σ (proj x) = x ∧ ContinuousOn σ (ball (proj x) r_K) ∧
          ∀ w ∈ ball (proj x) r_K, proj (σ w) = w ∧ LocallyInjectiveAt proj (σ w) := by
      intro x hxK
      obtain ⟨x₀, hx₀F, hx_in⟩ := mem_iUnion₂.mp (hF_cov hxK)
      let δ₀ := Classical.choose (hloc_sec x₀)
      have hspec₀ := Classical.choose_spec (hloc_sec x₀)
      let σ₀ := Classical.choose hspec₀.2
      have hσ₀ := Classical.choose_spec hspec₀.2
      have hrK_le : r_K ≤ δ₀ / 2 := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x₀, hx₀F, rfl⟩)
      have hsub_ball : ball (proj x) r_K ⊆ ball (proj x₀) δ₀ := fun w hw => by
        rw [mem_ball] at hw ⊢
        have hx_dist : dist (proj x) (proj x₀) < δ₀ / 2 := hx_in.2
        exact (dist_triangle w (proj x) (proj x₀)).trans_lt (by linarith only [hw, hx_dist, hrK_le])
      have hx_eq : σ₀ (proj x) = x :=
        ((Classical.choose_spec hσ₀.2.2.2.2).2 x (interior_subset hx_in.1) (proj x)
          (ball_subset_ball (by linarith only [hspec₀.1]) hx_in.2) rfl).symm
      exact ⟨σ₀, hx_eq, hσ₀.2.1.mono hsub_ball, fun w hw => hσ₀.2.2.2.1 w (hsub_ball hw)⟩
    let σ_unif : E_sub → ℂ → E_sub := fun x =>
      if h : proj x ∈ K then Classical.choose (hsec_unif x h) else fun _ => x
    obtain ⟨φ, hφ_cont, hφ_lift, hφ_seed⟩ := convex_exhaustion_lift (N := E_sub) (E := ℂ)
      hKconv hKc.isBounded hwK (x₀ := x_seed) rfl (r := r_K) (s := r_K / 2)
      (half_pos hrK_pos) (half_lt_self hrK_pos) (Good := fun x => proj x ∈ K) hwK σ_unif
      (fun x hx => by dsimp only [σ_unif]; rw [dite_eq_left hx]; exact (Classical.choose_spec (hsec_unif x hx)).1)
      (fun x hx => by dsimp only [σ_unif]; rw [dite_eq_left hx]; exact (Classical.choose_spec (hsec_unif x hx)).2.1)
      (fun x hx w hw => by dsimp only [σ_unif]; rw [dite_eq_left hx]; exact ((Classical.choose_spec (hsec_unif x hx)).2.2 w hw).1)
      (fun x hx w hw => by dsimp only [σ_unif]; rw [dite_eq_left hx]; exact ((Classical.choose_spec (hsec_unif x hx)).2.2 w hw).2)
      (fun n ψ _ hlift _ _ _ u hu => by rw [hlift u (convex_ball_step_subset_thickening hKconv hwK
        (mul_nonneg (Nat.cast_nonneg n) (half_pos hrK_pos).le) hrK_pos (half_lt_self hrK_pos) hu)]; exact hu.1)
    exact ⟨φ, hφ_cont, fun w hw => (hφ_lift w hw).1, hφ_seed⟩
  let rectOf : ℂ → Set ℂ := fun w =>
    {z : ℂ | min w_seed.re w.re ≤ z.re ∧ z.re ≤ max w_seed.re w.re ∧
      min w_seed.im w.im ≤ z.im ∧ z.im ≤ max w_seed.im w.im}
  have hrect_props : ∀ w ∈ S_loc,
      IsCompact (rectOf w) ∧ Convex ℝ (rectOf w) ∧ rectOf w ⊆ S_loc ∧ w_seed ∈ rectOf w ∧ w ∈ rectOf w := by
    intro w hw
    have hEq : rectOf w = Complex.equivRealProdCLM.symm ''
        (Icc (min w_seed.re w.re) (max w_seed.re w.re) ×ˢ Icc (min w_seed.im w.im) (max w_seed.im w.im)) := by
      ext z; constructor
      · intro hz; exact ⟨(z.re, z.im), ⟨⟨hz.1, hz.2.1⟩, ⟨hz.2.2.1, hz.2.2.2⟩⟩, Complex.ext rfl rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩; exact ⟨h1, h2, h3, h4⟩
    exact ⟨by rw [hEq]; exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous,
      by rw [hEq]; exact ((convex_Icc _ _).prod (convex_Icc _ _)).linear_image Complex.equivRealProdCLM.symm.toLinearMap,
      fun z hz => ⟨lt_of_lt_of_le (lt_min hws_mem.1 hw.1) hz.1, lt_of_le_of_lt hz.2.1 (max_lt hws_mem.2.1 hw.2.1),
        lt_of_lt_of_le (lt_min hws_mem.2.2.1 hw.2.2.1) hz.2.2.1, lt_of_le_of_lt hz.2.2.2 (max_lt hws_mem.2.2.2 hw.2.2.2)⟩,
      ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _, le_max_left _ _⟩,
      ⟨min_le_right _ _, le_max_right _ _, min_le_right _ _, le_max_right _ _⟩⟩
  have hlift_uniq : ∀ (K₁ K₂ : Set ℂ) (φ₁ φ₂ : ℂ → E_sub),
      Convex ℝ K₁ → Convex ℝ K₂ → w_seed ∈ K₁ → w_seed ∈ K₂ →
      ContinuousOn φ₁ K₁ → ContinuousOn φ₂ K₂ →
      (∀ w ∈ K₁, proj (φ₁ w) = w) → (∀ w ∈ K₂, proj (φ₂ w) = w) →
      φ₁ w_seed = x_seed → φ₂ w_seed = x_seed → ∀ w ∈ K₁ ∩ K₂, φ₁ w = φ₂ w := by
    intro K₁ K₂ φ₁ φ₂ hC₁ hC₂ hw₁ hw₂ hc₁ hc₂ hl₁ hl₂ hs₁ hs₂ w hw
    have hEq : EqOn φ₁ φ₂ (K₁ ∩ K₂) :=
      @lift_eqOn_of_isPreconnected _ _ _ _ _ proj (K₁ ∩ K₂) (hC₁.inter hC₂).isPreconnected φ₁ φ₂
        (hc₁.mono inter_subset_left) (hc₂.mono inter_subset_right)
        (fun z hz => by rw [hl₁ z hz.1, hl₂ z hz.2])
        (fun z _ => by
          obtain ⟨δ, hδ, σ, hσ0, _, _, hσp, _⟩ := hloc_sec (φ₁ z)
          have h1 := (hσp (proj (φ₁ z)) (mem_ball_self hδ)).2
          rwa [hσ0] at h1)
        w_seed ⟨hw₁, hw₂⟩ (hs₁.trans hs₂.symm)
    exact hEq hw
  let Φ_glob : ℂ → E_sub := fun w =>
    if hw : w ∈ S_loc then
      let hp := hrect_props w hw
      Classical.choose (hlift_K (rectOf w) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1) w
    else x_seed
  have hΦ_agree_K : ∀ K : Set ℂ, IsCompact K → Convex ℝ K → K ⊆ S_loc → w_seed ∈ K →
      ∀ φ : ℂ → E_sub, ContinuousOn φ K → (∀ w ∈ K, proj (φ w) = w) → φ w_seed = x_seed →
      ∀ w ∈ K, Φ_glob w = φ w := by
    intro K _ hKconv hKS hwK φ hφc hφl hφs w hwK_w
    have hwS : w ∈ S_loc := hKS hwK_w
    dsimp only [Φ_glob]; rw [dite_eq_left hwS]
    have hp := hrect_props w hwS
    have hspec := Classical.choose_spec (hlift_K (rectOf w) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1)
    exact hlift_uniq (rectOf w) K _ φ hp.2.1 hKconv hp.2.2.2.1 hwK hspec.1 hφc hspec.2.1 hφl hspec.2.2 hφs w ⟨hp.2.2.2.2, hwK_w⟩
  have hΦ_proj : ∀ w ∈ S_loc, proj (Φ_glob w) = w := fun w hw => by
    have hp := hrect_props w hw
    obtain ⟨φ, hφc, hφl, hφs⟩ := hlift_K (rectOf w) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1
    rw [hΦ_agree_K _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 φ hφc hφl hφs w hp.2.2.2.2]; exact hφl w hp.2.2.2.2
  have hΦ_seed : Φ_glob w_seed = x_seed := by
    have hp := hrect_props w_seed hws_mem
    obtain ⟨φ, hφc, hφl, hφs⟩ := hlift_K (rectOf w_seed) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1
    rw [hΦ_agree_K _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 φ hφc hφl hφs w_seed hp.2.2.2.1]; exact hφs
  have hΦ_loc : ∀ w ∈ S_loc, ∃ δ > 0, ∃ σ : ℂ → E_sub,
      σ w = Φ_glob w ∧ ContinuousOn σ (ball w δ) ∧ ContDiffAt ℝ ∞ (fun z => Y (σ z).1.1 2) w ∧
      ∀ z ∈ ball w δ, Φ_glob z = σ z := by
    intro w hw
    have hpw := hΦ_proj w hw
    obtain ⟨δ, hδ_pos, σ, hσ0, hσc, hσsm, hσp, _⟩ := hloc_sec (Φ_glob w)
    rw [hpw] at hσ0 hσc hσsm hσp
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hS_open w hw
    let δ' : ℝ := min (δ / 2) (δ₁ / 2)
    have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (half_pos hδ₁_pos)
    have hball_sub_δ : ball w δ' ⊆ ball w δ := ball_subset_ball (by linarith only [min_le_left (δ / 2) (δ₁ / 2), hδ_pos])
    have hcb_sub_S : closedBall w δ' ⊆ S_loc :=
      (closedBall_subset_ball (by linarith only [min_le_right (δ / 2) (δ₁ / 2), hδ₁_pos])).trans hδ₁_sub
    let a := min w_seed.re (w.re - δ'); let b := max w_seed.re (w.re + δ')
    let c := min w_seed.im (w.im - δ'); let d := max w_seed.im (w.im + δ')
    let K_big : Set ℂ := {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ c ≤ z.im ∧ z.im ≤ d}
    have hK_eq : K_big = Complex.equivRealProdCLM.symm '' (Icc a b ×ˢ Icc c d) := by
      ext z; constructor
      · intro hz; exact ⟨(z.re, z.im), ⟨⟨hz.1, hz.2.1⟩, ⟨hz.2.2.1, hz.2.2.2⟩⟩, Complex.ext rfl rfl⟩
      · rintro ⟨⟨x, y⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩; exact ⟨h1, h2, h3, h4⟩
    have hK_comp : IsCompact K_big := by
      rw [hK_eq]; exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
    have hK_conv : Convex ℝ K_big := by
      rw [hK_eq]; exact ((convex_Icc a b).prod (convex_Icc c d)).linear_image Complex.equivRealProdCLM.symm.toLinearMap
    have hK_sub_S : K_big ⊆ S_loc := fun z hz => by
      have hwd : w - (δ' : ℂ) ∈ closedBall w δ' := by
        rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_of_nonneg hδ'_pos.le]
      have hwu : w + (δ' : ℂ) ∈ closedBall w δ' := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hδ'_pos.le]
      have hwi_lo : w - (δ' : ℂ) * I ∈ closedBall w δ' := by
        rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg hδ'_pos.le]
      have hwi_hi : w + (δ' : ℂ) * I ∈ closedBall w δ' := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg hδ'_pos.le]
      have h1 := (hcb_sub_S hwd).1; simp only [Complex.sub_re, Complex.ofReal_re] at h1
      have h2 := (hcb_sub_S hwu).2.1; simp only [Complex.add_re, Complex.ofReal_re] at h2
      have h3 := (hcb_sub_S hwi_lo).2.2.1; simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero] at h3
      have h4 := (hcb_sub_S hwi_hi).2.2.2; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero] at h4
      exact ⟨lt_of_lt_of_le (lt_min hws_mem.1 h1) hz.1, lt_of_le_of_lt hz.2.1 (max_lt hws_mem.2.1 h2),
        lt_of_lt_of_le (lt_min hws_mem.2.2.1 h3) hz.2.2.1, lt_of_le_of_lt hz.2.2.2 (max_lt hws_mem.2.2.2 h4)⟩
    have hball_sub_K : ball w δ' ⊆ K_big := fun z hz => by
      have hdist : ‖z - w‖ < δ' := by rw [← dist_eq_norm]; exact mem_ball.mp hz
      have hre := (Complex.abs_re_le_norm (z - w)).trans hdist.le
      have him := (Complex.abs_im_le_norm (z - w)).trans hdist.le
      simp only [Complex.sub_re, Complex.sub_im] at hre him
      exact ⟨le_trans (min_le_right _ _) (by linarith only [(abs_le.mp hre).1]),
        le_trans (by linarith only [(abs_le.mp hre).2]) (le_max_right _ _),
        le_trans (min_le_right _ _) (by linarith only [(abs_le.mp him).1]),
        le_trans (by linarith only [(abs_le.mp him).2]) (le_max_right _ _)⟩
    have hw_seed_K : w_seed ∈ K_big := ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _, le_max_left _ _⟩
    obtain ⟨φK, hφKc, hφKl, hφKs⟩ := hlift_K K_big hK_comp hK_conv hK_sub_S hw_seed_K
    have hEq_ball : EqOn φK σ (ball w δ') :=
      @lift_eqOn_of_isPreconnected _ _ _ _ _ proj (ball w δ') (convex_ball w δ').isPreconnected φK σ
        (hφKc.mono hball_sub_K) (hσc.mono hball_sub_δ)
        (fun z hz => by rw [hφKl z (hball_sub_K hz), (hσp z (hball_sub_δ hz)).1])
        (fun z _ => by
          obtain ⟨δz, hδz, σz, hσz0, _, _, hσzp, _⟩ := hloc_sec (φK z)
          have h1 := (hσzp (proj (φK z)) (mem_ball_self hδz)).2
          rwa [hσz0] at h1)
        w (mem_ball_self hδ'_pos)
        (by rw [← hΦ_agree_K K_big hK_comp hK_conv hK_sub_S hw_seed_K φK hφKc hφKl hφKs w
              (hball_sub_K (mem_ball_self hδ'_pos)), hσ0])
    exact ⟨δ', hδ'_pos, σ, hσ0, hσc.mono hball_sub_δ, hσsm, fun z hz =>
      (hΦ_agree_K K_big hK_comp hK_conv hK_sub_S hw_seed_K φK hφKc hφKl hφKs z (hball_sub_K hz)).trans (hEq_ball hz)⟩
  let Ψ : ℂ → M := fun w => (Φ_glob w).1.1
  let u : ℂ → ℝ := fun w => Y (Ψ w) 2
  refine ⟨Ψ, u, ?_, by dsimp only [Ψ]; rw [hΦ_seed], fun w hw => ?_⟩
  · intro w hw
    obtain ⟨δ, hδ, σ, _, hσc, _, hEq⟩ := hΦ_loc w hw
    have hger : Ψ =ᶠ[𝓝 w] fun z => (σ z).1.1 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδ)) fun z hz => by
        dsimp only [Ψ]; rw [hEq z hz]
    exact (((continuous_fst.comp continuous_subtype_val).continuousAt.comp
      (hσc.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ)))).congr hger.symm).continuousWithinAt
  · obtain ⟨δ, hδ, σ, _, _, hσsm, hEq⟩ := hΦ_loc w hw
    have hpw := hΦ_proj w hw
    have hU := (Φ_glob w).2.1
    have hpr := (Φ_glob w).2.2.2.1; rw [show (Φ_glob w).1.2 = w from hpw] at hpr
    have hlo := (Φ_glob w).2.2.2.2.1; rw [show (Φ_glob w).1.2 = w from hpw] at hlo
    have hhi := (Φ_glob w).2.2.2.2.2; rw [show (Φ_glob w).1.2 = w from hpw] at hhi
    have hgraph : Y (Ψ w) = logarithmicGraph u w := by
      ext j; fin_cases j
      · change Y (Ψ w) 0 = (Complex.exp w).re
        simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.re hpr
      · change Y (Ψ w) 1 = (Complex.exp w).im
        simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.im hpr
      · rfl
    have hu_sm : ContDiffAt ℝ ∞ u w :=
      hσsm.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδ)) fun z hz => by
        dsimp only [u, Ψ]; rw [hEq z hz])
    exact ⟨hU, hgraph, hu_sm, hlo, hhi, hE_nv (Φ_glob w)⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_propIII11_sector_log_spec
#print axioms TwoAxisHelicoid.cm1_propIII11_local_annular_lift
