import TwoAxisHelicoid.ThinSlabPropII13TightRegraph

/-!
# Thin-slab CM IV Prop II.1.3 nesting Lipschitz & radial shift bounds (`NestingLip`)

1. `thinSlab_tight_u_h_lipschitz_segment`: `|th.u_h (L p_b) - th.u_h (L p_a)| ≤ (1 / 500) * ‖p_b - p_a‖`
   along any segment inside a single open half-annulus `thinSlabHalfAnnulus ... θ_mid`
   (`θ_mid ∈ Icc (th.α_lo + 5π) (th.α_hi - 5π)`).
2. `thinSlab_g_radial_shift_bounds`: radial increment bounds for `g.Ψ (log (ρ + δ) + θ i)` vs `g.Ψ (log ρ + θ i)`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Lipschitz bound for `th.u_h ∘ L` along segments in a half-annulus -/

private theorem nlip_norm_exp_sub_one_ge_half {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1 / 4) :
    (1 / 2 : ℝ) * ‖ζ‖ ≤ ‖exp ζ - 1‖ := by
  have hexp_lip : ∀ u ∈ closedBall (0 : ℂ) (1 / 4), ‖fderiv ℝ Complex.exp u‖ ≤ 2 := by
    intro u hu
    rw [mem_closedBall, dist_zero_right] at hu
    have hfd : fderiv ℝ Complex.exp u =
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (exp u)).restrictScalars ℝ :=
      ((Complex.hasDerivAt_exp u).hasFDerivAt.restrictScalars ℝ).fderiv
    rw [hfd]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun v => ?_)
    change ‖v * exp u‖ ≤ 2 * ‖v‖
    rw [norm_mul, Complex.norm_exp]
    have hre : u.re ≤ 1 / 4 := (le_abs_self u.re).trans ((Complex.abs_re_le_norm u).trans hu)
    have he : Real.exp u.re ≤ 2 := by
      have h1 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
        have h2 : 1 - (1 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
        rw [Real.exp_neg] at h2
        have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (1 / 4 : ℝ)).le
        rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at h3; linarith only [h3]
      exact (Real.exp_le_exp.mpr hre).trans h1
    nlinarith only [he, norm_nonneg v]
  have hsub_lip : ∀ u ∈ closedBall (0 : ℂ) (1 / 4), ‖fderiv ℝ (fun z : ℂ => exp z - z) u‖ ≤ 1 / 2 := by
    intro u hu
    have h1 : ‖exp u - 1‖ ≤ 2 * ‖u‖ := by
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := Complex.exp)
        (fun w _ => ((Complex.hasDerivAt_exp w).hasFDerivAt.restrictScalars ℝ).differentiableAt)
        hexp_lip (convex_closedBall (0 : ℂ) (1 / 4))
        (mem_closedBall_self (by norm_num)) hu
      simpa using hmvt
    have hu_le : ‖u‖ ≤ 1 / 4 := by simpa [mem_closedBall, dist_zero_right] using hu
    have hd : HasDerivAt (fun z : ℂ => exp z - z) (exp u - 1) u := (Complex.hasDerivAt_exp u).sub (hasDerivAt_id u)
    have hfd : fderiv ℝ (fun z : ℂ => exp z - z) u =
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (exp u - 1)).restrictScalars ℝ :=
      (hd.hasFDerivAt.restrictScalars ℝ).fderiv
    rw [hfd]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun v => ?_)
    change ‖v * (exp u - 1)‖ ≤ 1 / 2 * ‖v‖
    rw [norm_mul]
    have hle : ‖exp u - 1‖ ≤ 1 / 2 := by linarith only [h1, hu_le]
    nlinarith only [hle, norm_nonneg v]
  have hmvt2 := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun z : ℂ => exp z - z)
    (fun w _ => (((Complex.hasDerivAt_exp w).sub (hasDerivAt_id w)).hasFDerivAt.restrictScalars ℝ).differentiableAt)
    hsub_lip (convex_closedBall (0 : ℂ) (1 / 4))
    (mem_closedBall_self (by norm_num)) (by simpa [mem_closedBall, dist_zero_right] using hζ)
  simp only [exp_zero, sub_zero] at hmvt2
  have htri := norm_sub_le (exp ζ - 1) (exp ζ - ζ - 1)
  have heq : (exp ζ - 1) - (exp ζ - ζ - 1) = ζ := by ring
  rw [heq] at htri
  linarith only [htri, hmvt2]

theorem thinSlab_tight_u_h_lipschitz_segment
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10000)
    (hC₂ : 8 ≤ C₂) (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    (hβ : β₀ * r ≤ (1 / (16000 * C₂)) * R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    (th : ThinSlabTightHorizData g.mg)
    {θ_mid : ℝ} (hθ₁ : th.α_lo + 5 * Real.pi ≤ θ_mid) (hθ₂ : θ_mid ≤ th.α_hi - 5 * Real.pi)
    {p_a p_b : ℂ}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1,
      p_a + (t : ℂ) * (p_b - p_a) ∈
        thinSlabHalfAnnulus (spatialGraphProjection 0 1 (Y y))
          ((25 / 24 : ℝ) * (s / 4)) ((24 / 25 : ℝ) * (R_loc / (2 * C₂))) θ_mid) :
    |th.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y)) θ_mid p_b) -
     th.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y)) θ_mid p_a)| ≤
      (1 / 500 : ℝ) * ‖p_b - p_a‖ := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have htilt_g : Real.sqrt ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000 :=
    thinSlab_frame_almost_vertical d hp hN hε_pos hε_le hC₂ hscale hβ g
  set y₁' : ℂ := spatialGraphProjection 0 1 (Y y)
  set U : Set ℂ := thinSlabHalfAnnulus y₁' ((25 / 24 : ℝ) * (s / 4)) ((24 / 25 : ℝ) * (R_loc / (2 * C₂))) θ_mid
  set L : ℂ → ℂ := thinSlabHalfLog y₁' θ_mid
  have hθ₁' : th.α_lo + Real.pi / 2 ≤ θ_mid := by linarith only [hθ₁, Real.pi_pos]
  have hθ₂' : θ_mid ≤ th.α_hi - Real.pi / 2 := by linarith only [hθ₂, Real.pi_pos]
  obtain ⟨hL_mem, hΦ_cont, hf_sm, hY_eq⟩ :=
    thinSlab_tight_horiz_sheet_on_halfplane th (by positivity) hθ₁' hθ₂'
  have hU_open : IsOpen U := by
    have hEq : U = {z : ℂ | 0 < ((z - y₁') * exp (-((θ_mid : ℂ) * I))).re} ∩
        ({z : ℂ | (25 / 24 : ℝ) * (s / 4) < ‖z - y₁'‖} ∩
         {z : ℂ | ‖z - y₁'‖ < (24 / 25 : ℝ) * (R_loc / (2 * C₂))}) := by
      ext z; simp [U, thinSlabHalfAnnulus]
    rw [hEq]
    exact (isOpen_lt continuous_const (Complex.continuous_re.comp ((continuous_id.sub continuous_const).mul continuous_const))).inter
      ((isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter
        (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const))
  have hlog2524 : (1 / 25 : ℝ) ≤ Real.log (25 / 24 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 24 / 25)
    have h2 : Real.log (25 / 24 : ℝ) = -Real.log (24 / 25 : ℝ) := by rw [← Real.log_inv]; norm_num
    linarith only [h1, h2]
  have hN4 : ((N - 4 : ℕ) : ℝ) + 4 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 4 ≤ N)
  have hL_cont : ContinuousOn L U := by
    intro z hz
    have hlin : ContinuousAt (fun ζ : ℂ => (ζ - y₁') * exp (-((θ_mid : ℂ) * I))) z :=
      (continuousAt_id.sub continuousAt_const).mul continuousAt_const
    have hlog : ContinuousAt Complex.log ((z - y₁') * exp (-((θ_mid : ℂ) * I))) :=
      ((analyticAt_id (𝕜 := ℂ)).clog (Complex.mem_slitPlane_iff.mpr (Or.inl hz.1))).continuousAt
    have hcomp : ContinuousAt (fun ζ : ℂ => Complex.log ((ζ - y₁') * exp (-((θ_mid : ℂ) * I)))) z :=
      ContinuousAt.comp (g := Complex.log) (f := fun ζ : ℂ => (ζ - y₁') * exp (-((θ_mid : ℂ) * I))) hlog hlin
    exact (hcomp.add continuousAt_const).continuousWithinAt
  have hlog_open : IsOpen (almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N) := by
    have hEq : almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N =
        ({w : ℂ | Real.log (s / 4) < w.re} ∩ {w : ℂ | w.re < Real.log (R_loc / (2 * C₂))}) ∩
        ({w : ℂ | g.α < w.im} ∩ {w : ℂ | w.im < g.α + 2 * Real.pi * (N : ℝ)}) := by
      ext w; simp [almostFlatLogRegion, and_assoc]
    rw [hEq]
    exact ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))
  -- Pointwise directional derivative bound at every `z ∈ U` and unit direction `v : ℂ`.
  have hgrad_unit : ∀ z ∈ U, ∀ v : ℂ, ‖v‖ = 1 →
      |fderiv ℝ (fun ζ => Y y 2 + th.u_h (L ζ)) z v| ≤ 1 / 500 := by
    intro z hz v hv1
    set ξ₀ : ℂ := L z
    set w₀ : ℂ := th.w_map ξ₀
    have hξ₀_mem := hL_mem z hz
    set R_c : Set ℂ := {w : ℂ | ξ₀.re - 1 / 50 ≤ w.re ∧ w.re ≤ ξ₀.re + 1 / 50 ∧
      g.α + 4 * Real.pi ≤ w.im ∧ w.im ≤ g.α + 4 * Real.pi + 2 * Real.pi * ((N - 4 : ℕ) : ℝ)}
    have hRc_sub : R_c ⊆ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
      intro w hw
      have hlog_l : Real.log ((25 / 24 : ℝ) * (s / 4)) = Real.log (25 / 24 : ℝ) + Real.log (s / 4) :=
        Real.log_mul (by norm_num) (by positivity)
      have hlog_u : Real.log ((24 / 25 : ℝ) * (R_loc / (2 * C₂))) =
          Real.log (R_loc / (2 * C₂)) - Real.log (25 / 24 : ℝ) := by
        rw [show (24 / 25 : ℝ) * (R_loc / (2 * C₂)) = (R_loc / (2 * C₂)) / (25 / 24 : ℝ) by ring,
          Real.log_div (by linarith only [hs_out, hs_pos] : R_loc / (2 * C₂) ≠ 0) (by norm_num)]
      exact ⟨by linarith only [hw.1, hξ₀_mem.1, hlog_l, hlog2524],
        by linarith only [hw.2.1, hξ₀_mem.2.1, hlog_u, hlog2524],
        by linarith only [hw.2.2.1, Real.pi_pos],
        by nlinarith only [hw.2.2.2, hN4, Real.pi_pos]⟩
    have hRc_cpt : IsCompact R_c := by
      have heq : R_c = Complex.equivRealProdCLM.symm '' (Icc (ξ₀.re - 1 / 50) (ξ₀.re + 1 / 50) ×ˢ
          Icc (g.α + 4 * Real.pi) (g.α + 4 * Real.pi + 2 * Real.pi * ((N - 4 : ℕ) : ℝ))) := by
        ext w; constructor
        · intro hw
          refine ⟨(w.re, w.im), ⟨⟨hw.1, hw.2.1⟩, ⟨hw.2.2.1, hw.2.2.2⟩⟩, ?_⟩
          apply Complex.ext <;> simp
        · rintro ⟨⟨a, b⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
          exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩
      rw [heq]
      exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
    have hw_in_Rc : ∀ᶠ ζ in 𝓝 z, th.w_map (L ζ) ∈ R_c := by
      have hre_cont : ContinuousAt (fun ζ => (L ζ).re) z :=
        Complex.continuous_re.continuousAt.comp ((hL_cont z hz).continuousAt (hU_open.mem_nhds hz))
      have hnear_re : ∀ᶠ ζ in 𝓝 z, |(L ζ).re - ξ₀.re| < 1 / 100 :=
        (Metric.tendsto_nhds.mp hre_cont.tendsto (1 / 100) (by norm_num)).mono fun ζ hζ => by
          simpa [Real.dist_eq] using hζ
      filter_upwards [hU_open.mem_nhds hz, hnear_re] with ζ hζ hreζ
      have hLζ_mem := hL_mem ζ hζ
      have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hζ.1))
      have him_L : (L ζ).im = Complex.arg ((ζ - y₁') * exp (-((θ_mid : ℂ) * I))) + θ_mid := by
        simp [L, thinSlabHalfLog, Complex.log_im]
      have hwζ_in4 := th.w_map_inner4 (L ζ) hLζ_mem
        (by rw [him_L]; linarith only [harg.1, hθ₁, Real.pi_pos])
        (by rw [him_L]; linarith only [harg.2, hθ₂, Real.pi_pos])
      have hrc := abs_le.mp (th.re_close (L ζ) hLζ_mem)
      have hre_ab := abs_lt.mp hreζ
      exact ⟨by linarith only [hrc.1, hre_ab.1], by linarith only [hrc.2, hre_ab.2],
        hwζ_in4.2.2.1.le, hwζ_in4.2.2.2.le⟩
    have hw₀_in_Rc : w₀ ∈ R_c := hw_in_Rc.self_of_nhds
    have hw_cont : ContinuousAt (fun ζ => th.w_map (L ζ)) z := by
      rw [ContinuousAt, _root_.tendsto_nhds]
      intro W hW hw₀W
      have hIm_cl : IsClosed (g.Ψ '' (R_c \ W)) :=
        ((hRc_cpt.diff hW).image_of_continuousOn (g.mg.continuous.mono (sdiff_subset.trans hRc_sub))).isClosed
      have hnot_mem : g.Ψ w₀ ∉ g.Ψ '' (R_c \ W) := fun ⟨w, hw, heq⟩ =>
        hw.2 (g.injOn (hRc_sub hw.1) (hRc_sub hw₀_in_Rc) heq ▸ hw₀W)
      have hΦ_at : ContinuousAt ((g.Ψ ∘ th.w_map) ∘ L) z := (hΦ_cont z hz).continuousAt (hU_open.mem_nhds hz)
      have hpre : ∀ᶠ ζ in 𝓝 z, g.Ψ (th.w_map (L ζ)) ∈ (g.Ψ '' (R_c \ W))ᶜ :=
        hΦ_at.preimage_mem_nhds (hIm_cl.isOpen_compl.mem_nhds hnot_mem)
      filter_upwards [hw_in_Rc, hpre] with ζ hζRc hζnot
      by_contra hnotW
      exact hζnot ⟨th.w_map (L ζ), ⟨hζRc, hnotW⟩, rfl⟩
    -- Pick a small closed ball around `w₀` inside `almostFlatLogRegion`.
    obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.isOpen_iff.mp hlog_open w₀ (hRc_sub hw₀_in_Rc)
    set δ : ℝ := min (δ₀ / 2) (1 / 10)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ_le10 : δ ≤ 1 / 10 := min_le_right _ _
    have hball_sub : closedBall w₀ δ ⊆ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
      (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (by linarith only [hδ₀_pos]))).trans hδ₀_sub
    have hu_lip : ∀ w ∈ closedBall w₀ δ, ‖fderiv ℝ g.u w‖ ≤ ε * Real.exp (w₀.re + δ) := by
      intro w hw
      have hdom := hball_sub hw
      have hgr := g.mg.gradient w hdom
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun h => ?_)
      have hdecomp : h = (h.re : ℝ) • (1 : ℂ) + (h.im : ℝ) • I := by
        apply Complex.ext <;> simp [Complex.real_smul]
      have hmap : fderiv ℝ g.u w h = h.re * fderiv ℝ g.u w 1 + h.im * fderiv ℝ g.u w I := by
        conv_lhs => rw [hdecomp]
        simp only [map_add, map_smul, smul_eq_mul]
      have hcs : (fderiv ℝ g.u w h) ^ 2 ≤ (h.re ^ 2 + h.im ^ 2) *
          ((fderiv ℝ g.u w 1) ^ 2 + (fderiv ℝ g.u w I) ^ 2) := by
        rw [hmap]
        nlinarith only [sq_nonneg (h.re * fderiv ℝ g.u w I - h.im * fderiv ℝ g.u w 1)]
      have hh2 : h.re ^ 2 + h.im ^ 2 = ‖h‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hre_le : w.re ≤ w₀.re + δ := by
        rw [mem_closedBall, dist_eq_norm] at hw
        have h1 := (abs_le.mp ((Complex.abs_re_le_norm (w - w₀)).trans hw)).2
        simp only [sub_re] at h1; linarith only [h1]
      have hexp2 : Real.exp (2 * w.re) ≤ Real.exp (w₀.re + δ) ^ 2 := by
        rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by push_cast; linarith only [hre_le])
      have hsq : |fderiv ℝ g.u w h| ^ 2 ≤ (ε * Real.exp (w₀.re + δ) * ‖h‖) ^ 2 := by
        rw [sq_abs]
        calc (fderiv ℝ g.u w h) ^ 2
            ≤ ‖h‖ ^ 2 * (ε ^ 2 * Real.exp (2 * w.re)) := by rw [hh2] at hcs; exact hcs.trans (mul_le_mul_of_nonneg_left hgr (sq_nonneg _))
          _ ≤ ‖h‖ ^ 2 * (ε ^ 2 * Real.exp (w₀.re + δ) ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp2 (sq_nonneg _)) (sq_nonneg _)
          _ = (ε * Real.exp (w₀.re + δ) * ‖h‖) ^ 2 := by ring
      exact le_of_sq_le_sq hsq (by positivity)
    -- Differentiate `t ↦ Y (g.Ψ (th.w_map (L (z + t v))))` at `t = 0`.
    let γ : ℝ → ℂ := fun t => z + (t : ℂ) * v
    let h_fn : ℂ → ℝ := fun ζ => Y y 2 + th.u_h (L ζ)
    let dfv : ℝ := fderiv ℝ h_fn z v
    let dF : Fin 3 → ℝ := ![v.re, v.im, dfv]
    let a : Fin 3 → ℝ := g.T dF
    have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 z) := by
      have hcont : Continuous γ := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have h0 : γ 0 = z := by simp [γ]
      exact (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans (by rw [h0])
    have hslope_le : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        |g.u (th.w_map (L (γ t))) - g.u w₀| / t ≤
          3 * ε * (‖exp (th.w_map (L (γ t))) - exp w₀‖ / t) := by
      have hw_ball : ∀ᶠ t in 𝓝[>] (0 : ℝ), th.w_map (L (γ t)) ∈ closedBall w₀ δ :=
        (hw_cont.tendsto.comp hγ_tend) (closedBall_mem_nhds w₀ hδ_pos)
      filter_upwards [self_mem_nhdsWithin, hw_ball] with t ht_pos hwt
      have hu_diff : |g.u (th.w_map (L (γ t))) - g.u w₀| ≤
          ε * Real.exp (w₀.re + δ) * ‖th.w_map (L (γ t)) - w₀‖ := by
        have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := g.u)
          (fun w hw => (g.mg.smooth w (hball_sub hw)).differentiableAt (by simp))
          hu_lip (convex_closedBall w₀ δ) (mem_closedBall_self hδ_pos.le) hwt
        simpa [Real.norm_eq_abs] using hmvt
      have hζ_le : ‖th.w_map (L (γ t)) - w₀‖ ≤ 1 / 4 := by
        rw [mem_closedBall, dist_eq_norm] at hwt; linarith only [hwt, hδ_le10]
      have hexp_lb : (1 / 2 : ℝ) * Real.exp w₀.re * ‖th.w_map (L (γ t)) - w₀‖ ≤
          ‖exp (th.w_map (L (γ t))) - exp w₀‖ := by
        have hfac : exp (th.w_map (L (γ t))) - exp w₀ = exp w₀ * (exp (th.w_map (L (γ t)) - w₀) - 1) := by
          rw [mul_sub, mul_one, ← exp_add, add_sub_cancel]
        rw [hfac, norm_mul, Complex.norm_exp]
        have h1 := nlip_norm_exp_sub_one_ge_half hζ_le
        nlinarith only [h1, Real.exp_pos w₀.re]
      have hexp_δ : Real.exp δ ≤ 3 / 2 := by
        have h1 : 1 - (1 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
        rw [Real.exp_neg] at h1
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 10 : ℝ)).le
        rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at h2
        exact (Real.exp_le_exp.mpr hδ_le10).trans (by linarith only [h2])
      have hnum : |g.u (th.w_map (L (γ t))) - g.u w₀| ≤ 3 * ε * ‖exp (th.w_map (L (γ t))) - exp w₀‖ := by
        rw [Real.exp_add] at hu_diff
        have h1 : ε * (Real.exp w₀.re * Real.exp δ) * ‖th.w_map (L (γ t)) - w₀‖ ≤
            ε * (Real.exp w₀.re * (3 / 2 : ℝ)) * ‖th.w_map (L (γ t)) - w₀‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_δ (Real.exp_pos _).le) hε_pos.le) (norm_nonneg _)
        nlinarith only [hu_diff, h1, hexp_lb, hε_pos]
      have hdiv := div_le_div_of_nonneg_right hnum ht_pos.le
      rwa [mul_div_assoc] at hdiv
    -- Compute the `t → 0⁺` limit of `t⁻¹ • g.T (Y (g.Ψ (th.w_map (L (γ t)))) - Y (g.Ψ w₀))`.
    have hdiff_F : HasDerivAt (fun t : ℝ => euclideanGraph h_fn (γ t)) dF 0 := by
      have hγd : HasDerivAt γ v 0 := by
        simpa [γ] using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const v).const_add z
      have hhd0 : HasFDerivAt h_fn (fderiv ℝ h_fn z) (γ 0) := by
        have h0 : γ 0 = z := by simp [γ]
        rw [h0]
        exact ((hf_sm z hz).differentiableAt (by simp)).hasFDerivAt
      have hhd : HasDerivAt (fun t : ℝ => h_fn (γ t)) dfv 0 := hhd0.comp_hasDerivAt 0 hγd
      rw [hasDerivAt_pi]
      intro j; fin_cases j
      · simpa [euclideanGraph, γ, dF] using ((hasDerivAt_id (0 : ℝ)).mul_const v.re).const_add z.re
      · simpa [euclideanGraph, γ, dF] using ((hasDerivAt_id (0 : ℝ)).mul_const v.im).const_add z.im
      · simpa [euclideanGraph, dF] using hhd
    have hTF_deriv : HasDerivAt (fun t : ℝ => g.T (euclideanGraph h_fn (γ t))) a 0 :=
      g.T.hasFDerivAt.comp_hasDerivAt 0 hdiff_F
    have hslope_tend : Tendsto (fun t : ℝ => t⁻¹ • (g.T (euclideanGraph h_fn (γ t)) - g.T (euclideanGraph h_fn (γ 0))))
        (𝓝[>] (0 : ℝ)) (𝓝 a) := by
      have h1 := (hasDerivAt_iff_tendsto_slope.mp hTF_deriv).mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Ioi (0 : ℝ)) (fun t ht => ne_of_gt ht))
      refine h1.congr fun t => ?_
      simp [slope_def_module, sub_zero]
    have hmatch_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        t⁻¹ • (g.T (euclideanGraph h_fn (γ t)) - g.T (euclideanGraph h_fn (γ 0))) =
          ![(exp (th.w_map (L (γ t))) - exp w₀).re / t,
            (exp (th.w_map (L (γ t))) - exp w₀).im / t,
            (g.u (th.w_map (L (γ t))) - g.u w₀) / t] := by
      filter_upwards [hγ_tend (hU_open.mem_nhds hz)] with t htU
      have hwt_dom := th.mapsTo_w (hL_mem (γ t) htU)
      have hw₀_dom := th.mapsTo_w hξ₀_mem
      have hYt : euclideanGraph h_fn (γ t) = Y (g.Ψ (th.w_map (L (γ t)))) := (hY_eq (γ t) htU).symm
      have hY0 : euclideanGraph h_fn (γ 0) = Y (g.Ψ w₀) := by simpa [γ] using (hY_eq z hz).symm
      rw [hYt, hY0, ← map_sub,
        show Y (g.Ψ (th.w_map (L (γ t)))) - Y (g.Ψ w₀) =
          (Y (g.Ψ (th.w_map (L (γ t)))) - Y y) - (Y (g.Ψ w₀) - Y y) by abel,
        map_sub, g.mg.graph _ hwt_dom, g.mg.graph _ hw₀_dom]
      ext j; fin_cases j <;> simp [logarithmicGraph, div_eq_inv_mul, L, w₀, ξ₀, y₁']
    have hlim_vec : Tendsto (fun t : ℝ =>
        ![(exp (th.w_map (L (γ t))) - exp w₀).re / t,
          (exp (th.w_map (L (γ t))) - exp w₀).im / t,
          (g.u (th.w_map (L (γ t))) - g.u w₀) / t]) (𝓝[>] (0 : ℝ)) (𝓝 a) :=
      hslope_tend.congr' hmatch_ev
    have hlim_lhs : Tendsto (fun t : ℝ => |g.u (th.w_map (L (γ t))) - g.u w₀| / t)
        (𝓝[>] (0 : ℝ)) (𝓝 |a 2|) := by
      have h2 := (continuous_apply (2 : Fin 3)).continuousAt.tendsto.comp hlim_vec
      have habs := continuous_abs.continuousAt.tendsto.comp h2
      refine habs.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [Function.comp_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        abs_div, abs_of_pos ht]
    have hlim_rhs : Tendsto (fun t : ℝ => 3 * ε * (‖exp (th.w_map (L (γ t))) - exp w₀‖ / t))
        (𝓝[>] (0 : ℝ)) (𝓝 (3 * ε * Real.sqrt (a 0 ^ 2 + a 1 ^ 2))) := by
      have h0 := (continuous_apply (0 : Fin 3)).continuousAt.tendsto.comp hlim_vec
      have h1 := (continuous_apply (1 : Fin 3)).continuousAt.tendsto.comp hlim_vec
      have hsq : Tendsto (fun t : ℝ =>
          3 * ε * Real.sqrt (((exp (th.w_map (L (γ t))) - exp w₀).re / t) ^ 2 +
            ((exp (th.w_map (L (γ t))) - exp w₀).im / t) ^ 2))
          (𝓝[>] (0 : ℝ)) (𝓝 (3 * ε * Real.sqrt (a 0 ^ 2 + a 1 ^ 2))) :=
        tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp ((h0.pow 2).add (h1.pow 2)))
      refine hsq.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      congr 1
      have hsqt : (‖exp (th.w_map (L (γ t))) - exp w₀‖ / t) ^ 2 =
          ((exp (th.w_map (L (γ t))) - exp w₀).re / t) ^ 2 +
          ((exp (th.w_map (L (γ t))) - exp w₀).im / t) ^ 2 := by
        rw [div_pow, Complex.sq_norm, Complex.normSq_apply]; ring
      rw [← hsqt, Real.sqrt_sq (div_nonneg (norm_nonneg _) ht.le)]
    have ha2_le : |a 2| ≤ 3 * ε * Real.sqrt (a 0 ^ 2 + a 1 ^ 2) :=
      le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hslope_le
    -- Translate back from `a = g.T dF` to `dfv = dF 2` via `htilt_g ≤ 1 / 2000`.
    have ha_norm_sq : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 + dfv ^ 2 := by
      have hv2 : v.re ^ 2 + v.im ^ 2 = 1 := by
        have h := Complex.sq_norm v; rw [hv1, one_pow, Complex.normSq_apply] at h; linarith only [h]
      have h1 := g.mg.orthogonal dF dF
      simp only [dotProduct, Fin.sum_univ_three, dF, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1
      change a 0 * a 0 + a 1 * a 1 + a 2 * a 2 = v.re * v.re + v.im * v.im + dfv * dfv at h1
      nlinarith only [h1, hv2]
    have hnorm_a_ge : Real.sqrt (a 0 ^ 2 + a 1 ^ 2) ≤ Real.sqrt (1 + dfv ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith only [ha_norm_sq, sq_nonneg (a 2)])
    have hTe3_unit : (g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2 + (g.T ![0, 0, 1] 2) ^ 2 = 1 := by
      have h1 := g.mg.orthogonal ![0, 0, 1] ![0, 0, 1]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add] at h1
      nlinarith only [h1]
    have hTe3_2_le : |g.T ![0, 0, 1] 2| ≤ 1 :=
      abs_le_of_sq_le_sq (by nlinarith only [hTe3_unit, sq_nonneg (g.T ![0, 0, 1] 0), sq_nonneg (g.T ![0, 0, 1] 1)])
        zero_le_one
    have hdfv_eq : dfv = a 0 * g.T ![0, 0, 1] 0 + a 1 * g.T ![0, 0, 1] 1 + a 2 * g.T ![0, 0, 1] 2 := by
      have hdot := (g.mg.orthogonal dF ![0, 0, 1]).symm
      simp only [dotProduct, Fin.sum_univ_three, dF, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_add, mul_one] at hdot
      exact hdot
    have hcs_h : |a 0 * g.T ![0, 0, 1] 0 + a 1 * g.T ![0, 0, 1] 1| ≤
        Real.sqrt (a 0 ^ 2 + a 1 ^ 2) * (1 / 2000 : ℝ) := by
      have h1 : (a 0 * g.T ![0, 0, 1] 0 + a 1 * g.T ![0, 0, 1] 1) ^ 2 ≤
          (a 0 ^ 2 + a 1 ^ 2) * ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) := by
        nlinarith only [sq_nonneg (a 0 * g.T ![0, 0, 1] 1 - a 1 * g.T ![0, 0, 1] 0)]
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity)] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left htilt_g (Real.sqrt_nonneg _))
    have hdfv_abs : |dfv| ≤ (1 / 1000 : ℝ) * Real.sqrt (1 + dfv ^ 2) := by
      have htri := abs_add_le (a 0 * g.T ![0, 0, 1] 0 + a 1 * g.T ![0, 0, 1] 1) (a 2 * g.T ![0, 0, 1] 2)
      have h3 : |a 2 * g.T ![0, 0, 1] 2| ≤ |a 2| := by
        rw [abs_mul]; nlinarith only [hTe3_2_le, abs_nonneg (a 2), abs_nonneg (g.T ![0, 0, 1] 2)]
      have h4 : |a 2| ≤ (3 / 10000 : ℝ) * Real.sqrt (a 0 ^ 2 + a 1 ^ 2) :=
        ha2_le.trans (mul_le_mul_of_nonneg_right (by linarith only [hε_le]) (Real.sqrt_nonneg _))
      calc |dfv| = |a 0 * g.T ![0, 0, 1] 0 + a 1 * g.T ![0, 0, 1] 1 + a 2 * g.T ![0, 0, 1] 2| := by rw [hdfv_eq]
        _ ≤ (1 / 1000 : ℝ) * Real.sqrt (1 + dfv ^ 2) := by
            linarith only [htri, hcs_h, h3, h4, hnorm_a_ge, Real.sqrt_nonneg (a 0 ^ 2 + a 1 ^ 2)]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hdfv_abs 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at hsq
    exact abs_le_of_sq_le_sq (by nlinarith only [hsq]) (by norm_num)
  -- Apply 1D MVT along `t ↦ p_a + t * (p_b - p_a)` on `Icc 0 1`.
  by_cases hEq_ab : p_b = p_a
  · simp [hEq_ab]
  have hnorm_pos : 0 < ‖p_b - p_a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hEq_ab)
  let σ : ℝ → ℂ := fun t => p_a + (t : ℂ) * (p_b - p_a)
  let φ : ℝ → ℝ := fun t => Y y 2 + th.u_h (L (σ t))
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ φ t ∧ ‖deriv φ t‖ ≤ (1 / 500 : ℝ) * ‖p_b - p_a‖ := by
    intro t ht
    have hσt : σ t ∈ U := hseg t ht
    have hσd : HasDerivAt σ (p_b - p_a) t := by
      simpa [σ] using ((hasDerivAt_id t).ofReal_comp.mul_const (p_b - p_a)).const_add p_a
    have hφd : HasDerivAt φ (fderiv ℝ (fun ζ => Y y 2 + th.u_h (L ζ)) (σ t) (p_b - p_a)) t :=
      ((hf_sm (σ t) hσt).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hσd
    refine ⟨hφd.differentiableAt, ?_⟩
    rw [hφd.deriv, Real.norm_eq_abs]
    set u_dir : ℂ := (‖p_b - p_a‖⁻¹ : ℝ) • (p_b - p_a)
    have hu_norm : ‖u_dir‖ = 1 := by
      dsimp only [u_dir]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnorm_pos, inv_mul_cancel₀ hnorm_pos.ne']
    have hscale_v : p_b - p_a = ‖p_b - p_a‖ • u_dir := by
      dsimp only [u_dir]; rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
    conv_lhs => rw [hscale_v]
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hnorm_pos]
    have h1 := hgrad_unit (σ t) hσt u_dir hu_norm
    nlinarith only [h1, hnorm_pos]
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hφ_deriv t ht).1) (fun t ht => (hφ_deriv t ht).2)
    (convex_Icc (0 : ℝ) 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simp only [φ, σ, Complex.ofReal_one, one_mul, add_sub_cancel, Complex.ofReal_zero, zero_mul, add_zero,
    Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
  have hsub : (Y y 2 + th.u_h (L p_b)) - (Y y 2 + th.u_h (L p_a)) = th.u_h (L p_b) - th.u_h (L p_a) := by ring
  rwa [hsub] at hmvt


theorem thinSlab_g_radial_shift_bounds
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10000)
    (hC₂ : 8 ≤ C₂) (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    (hβ : β₀ * r ≤ (1 / (16000 * C₂)) * R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {ρ δ θ : ℝ} (hρ_lo : s / 4 < ρ) (hδ_pos : 0 < δ) (hρ_hi : ρ + δ < R_loc / (2 * C₂))
    (hθ1 : g.α < θ) (hθ2 : θ < g.α + 2 * Real.pi * (N : ℝ)) :
    let w := (Real.log ρ : ℂ) + (θ : ℂ) * I
    let w' := (Real.log (ρ + δ) : ℂ) + (θ : ℂ) * I
    (99 / 100 : ℝ) * δ ≤ ‖spatialGraphProjection 0 1 (Y (g.Ψ w')) - spatialGraphProjection 0 1 (Y (g.Ψ w))‖ ∧
    ‖spatialGraphProjection 0 1 (Y (g.Ψ w')) - spatialGraphProjection 0 1 (Y (g.Ψ w))‖ ≤ (101 / 100 : ℝ) * δ ∧
    |Y (g.Ψ w') 2 - Y (g.Ψ w) 2| ≤ (1 / 1000 : ℝ) * δ := by
  intro w w'
  have hs_pos : 0 < s := hp.s_pos
  have hρ_pos : 0 < ρ := (by positivity : (0 : ℝ) < s / 4).trans hρ_lo
  have htilt_g : Real.sqrt ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000 :=
    thinSlab_frame_almost_vertical d hp hN hε_pos hε_le hC₂ hscale hβ g
  have hdom : ∀ t ∈ Icc ρ (ρ + δ), (Real.log t : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
    fun t ht => ⟨by simp; exact Real.log_lt_log (by positivity) (hρ_lo.trans_le ht.1),
      by simp; exact Real.log_lt_log (hρ_pos.trans_le ht.1) (ht.2.trans_lt hρ_hi),
      by simp; exact hθ1, by simp; exact hθ2⟩
  -- Radial MVT on `t ↦ g.u (log t + θ i)`.
  have hdu : |g.u w' - g.u w| ≤ ε * δ := by
    let φ : ℝ → ℝ := fun t => g.u ((Real.log t : ℂ) + (θ : ℂ) * I)
    have hφ : ∀ t ∈ Icc ρ (ρ + δ), DifferentiableAt ℝ φ t ∧ ‖deriv φ t‖ ≤ ε := by
      intro t ht
      have htp : 0 < t := hρ_pos.trans_le ht.1
      have htd := hdom t ht
      have hγd : HasDerivAt (fun x : ℝ => (Real.log x : ℂ) + (θ : ℂ) * I) ((t⁻¹ : ℝ) • (1 : ℂ)) t := by
        simpa [Complex.real_smul] using (Real.hasDerivAt_log htp.ne').ofReal_comp.add_const ((θ : ℂ) * I)
      have hcd := ((g.mg.smooth _ htd).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hγd
      rw [map_smul, smul_eq_mul] at hcd
      change HasDerivAt φ _ t at hcd
      refine ⟨hcd.differentiableAt, ?_⟩
      rw [hcd.deriv, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos htp]
      have hgr := g.mg.gradient _ htd
      have hre : ((Real.log t : ℂ) + (θ : ℂ) * I).re = Real.log t := by simp
      rw [hre, show 2 * Real.log t = Real.log (t ^ 2) by rw [Real.log_pow]; ring,
        Real.exp_log (sq_pos_of_pos htp)] at hgr
      have hf1 : |fderiv ℝ g.u ((Real.log t : ℂ) + (θ : ℂ) * I) 1| ≤ ε * t :=
        abs_le_of_sq_le_sq (by nlinarith only [hgr, sq_nonneg (fderiv ℝ g.u ((Real.log t : ℂ) + (θ : ℂ) * I) I)]) (by positivity)
      calc t⁻¹ * |fderiv ℝ g.u ((Real.log t : ℂ) + (θ : ℂ) * I) 1|
          ≤ t⁻¹ * (ε * t) := mul_le_mul_of_nonneg_left hf1 (inv_nonneg.mpr htp.le)
        _ = ε := by field_simp [htp.ne']
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hφ t ht).1) (fun t ht => (hφ t ht).2)
      (convex_Icc ρ (ρ + δ)) (left_mem_Icc.mpr (by linarith only [hδ_pos]))
      (right_mem_Icc.mpr (by linarith only [hδ_pos]))
    simpa [φ, w, w', Real.norm_eq_abs, abs_of_pos hδ_pos] using hmvt
  -- Decompose `ΔY := Y (g.Ψ w') - Y (g.Ψ w)` via `g.T`.
  set ΔY : Fin 3 → ℝ := Y (g.Ψ w') - Y (g.Ψ w)
  have hTΔ : g.T ΔY = ![δ * Real.cos θ, δ * Real.sin θ, g.u w' - g.u w] := by
    rw [show ΔY = (Y (g.Ψ w') - Y y) - (Y (g.Ψ w) - Y y) by dsimp only [ΔY]; abel, map_sub,
      g.mg.graph w' (hdom (ρ + δ) (right_mem_Icc.mpr (by linarith only [hδ_pos]))),
      g.mg.graph w (hdom ρ (left_mem_Icc.mpr (by linarith only [hδ_pos])))]
    have hexp_w : exp w = (ρ : ℂ) * exp ((θ : ℂ) * I) := by
      dsimp only [w]; rw [exp_add, ← Complex.ofReal_exp, Real.exp_log hρ_pos]
    have hexp_w' : exp w' = ((ρ + δ : ℝ) : ℂ) * exp ((θ : ℂ) * I) := by
      dsimp only [w']; rw [exp_add, ← Complex.ofReal_exp, Real.exp_log (by linarith only [hρ_pos, hδ_pos])]
    ext j; fin_cases j
    · simp [logarithmicGraph, hexp_w, hexp_w', Complex.exp_ofReal_mul_I_re]; ring
    · simp [logarithmicGraph, hexp_w, hexp_w', Complex.exp_ofReal_mul_I_im]; ring
    · simp [logarithmicGraph]
  have hΔY_sq : ΔY 0 ^ 2 + ΔY 1 ^ 2 + ΔY 2 ^ 2 = δ ^ 2 + (g.u w' - g.u w) ^ 2 := by
    have ho := g.mg.orthogonal ΔY ΔY
    rw [hTΔ] at ho
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at ho
    have hcs := Real.cos_sq_add_sin_sq θ
    nlinarith only [ho, hcs]
  have hTe3_unit : (g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2 + (g.T ![0, 0, 1] 2) ^ 2 = 1 := by
    have h1 := g.mg.orthogonal ![0, 0, 1] ![0, 0, 1]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add] at h1
    nlinarith only [h1]
  have hTe3_2_le : |g.T ![0, 0, 1] 2| ≤ 1 :=
    abs_le_of_sq_le_sq (by nlinarith only [hTe3_unit, sq_nonneg (g.T ![0, 0, 1] 0), sq_nonneg (g.T ![0, 0, 1] 1)]) zero_le_one
  have hΔY2_abs : |ΔY 2| ≤ (1 / 1000 : ℝ) * δ := by
    have hdot := (g.mg.orthogonal ΔY ![0, 0, 1]).symm
    rw [hTΔ] at hdot
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_add, mul_one] at hdot
    have hcs : |δ * Real.cos θ * g.T ![0, 0, 1] 0 + δ * Real.sin θ * g.T ![0, 0, 1] 1| ≤
        (1 / 2000 : ℝ) * δ := by
      have h1 : (δ * Real.cos θ * g.T ![0, 0, 1] 0 + δ * Real.sin θ * g.T ![0, 0, 1] 1) ^ 2 ≤
          ((δ * Real.cos θ) ^ 2 + (δ * Real.sin θ) ^ 2) *
            ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) := by
        nlinarith only [sq_nonneg (δ * Real.cos θ * g.T ![0, 0, 1] 1 - δ * Real.sin θ * g.T ![0, 0, 1] 0)]
      have h2 : (δ * Real.cos θ) ^ 2 + (δ * Real.sin θ) ^ 2 = δ ^ 2 := by
        nlinarith only [Real.cos_sq_add_sin_sq θ]
      rw [h2] at h1
      have h3 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ_pos.le] at h3
      nlinarith only [h3, htilt_g, hδ_pos]
    rw [hdot]
    have htri := abs_add_le (δ * Real.cos θ * g.T ![0, 0, 1] 0 + δ * Real.sin θ * g.T ![0, 0, 1] 1)
      ((g.u w' - g.u w) * g.T ![0, 0, 1] 2)
    have hu3 : |(g.u w' - g.u w) * g.T ![0, 0, 1] 2| ≤ (1 / 10000 : ℝ) * δ := by
      rw [abs_mul]; nlinarith only [hdu, hε_le, hTe3_2_le, abs_nonneg (g.u w' - g.u w), abs_nonneg (g.T ![0, 0, 1] 2), hδ_pos]
    linarith only [htri, hcs, hu3, hδ_pos]
  have hp_sq : ‖spatialGraphProjection 0 1 (Y (g.Ψ w')) - spatialGraphProjection 0 1 (Y (g.Ψ w))‖ ^ 2 =
      ΔY 0 ^ 2 + ΔY 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [spatialGraphProjection, ΔY]; ring
  have hdu_sq : (g.u w' - g.u w) ^ 2 ≤ ((1 / 10000 : ℝ) * δ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdu.trans (by nlinarith only [hε_le, hδ_pos])) 2
  have hΔ2_sq : ΔY 2 ^ 2 ≤ ((1 / 1000 : ℝ) * δ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hΔY2_abs 2
  refine ⟨?_, ?_, hΔY2_abs⟩
  · exact le_of_sq_le_sq (by nlinarith only [hp_sq, hΔY_sq, hΔ2_sq, sq_nonneg (g.u w' - g.u w), hδ_pos]) (norm_nonneg _)
  · exact le_of_sq_le_sq (by nlinarith only [hp_sq, hΔY_sq, hdu_sq, sq_nonneg (ΔY 2), hδ_pos]) (by positivity)


end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_tight_u_h_lipschitz_segment
#print axioms TwoAxisHelicoid.thinSlab_g_radial_shift_bounds
