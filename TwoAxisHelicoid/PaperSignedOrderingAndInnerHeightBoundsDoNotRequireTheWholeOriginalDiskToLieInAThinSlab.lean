import TwoAxisHelicoid.ThinSlabPropII13Normal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal
local notation "𝔼" => EuclideanSpace ℝ (Fin 3)
/-- This is the order and inner-height part of CM IV's disk normalization.
Only the initial multigraph and its true intrinsic anchor are used here. -/
theorem the_graph_of_any_true_disk_blowup_pair_has_ordered_turns_and_small_inner_height_without_global_slab_thickness
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ C₀ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000)
    (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100)
    (hC₂ : 8 ≤ C₂) (hC₀ : 100 ≤ C₀)
    (hscale : 8 * C₂ * C₀ * s < R_loc)
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃) :
    ∃ (L_norm : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (u_norm : ℂ → ℝ) (flipped : Bool),
      (∀ a b, L_norm a ⬝ᵥ L_norm b = a ⬝ᵥ b) ∧
      ((flipped = false ∧ L_norm = g.T ∧ u_norm = g.u) ∨
       (flipped = true ∧ L_norm = g.T.trans utsMgHeightFlip ∧ u_norm = fun w => -g.u w)) ∧
      AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) L_norm g.Ψ u_norm
        (s / 4) (R_loc / (2 * C₂)) g.α N ε ∧
      (∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
        w + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N →
        u_norm (w + logarithmicGraphStep) < u_norm w) ∧
      (∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
        |u_norm ((Real.log s : ℂ) + (θ : ℂ) * I)| ≤ (175 / 100 : ℝ) * s) ∧
      (∀ ρ ∈ Icc (3 * s / 4) (3 * s), ∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
        |u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I)| ≤ (176 / 100 : ℝ) * s) ∧
      (∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
        (3/4:ℝ)*s ≤ Real.exp w.re → |u_norm w| ≤ 3*Real.exp w.re) := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * C₀ * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₀ (by positivity)) hs_pos.le
    have h2 : 8 * C₂ * 100 * s < R_loc := h1.trans_lt hscale
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h2, hC₂_pos, hs_pos]
  -- Step 1: `sublinearSepSeparation g.u` is continuous and nowhere zero on the overlap region.
  let R_ov : Set ℂ := almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α (N - 1)
  have hstep_re : ∀ w : ℂ, (w + logarithmicGraphStep).re = w.re := fun w => by
    simp [logarithmicGraphStep]
  have hstep_im : ∀ w : ℂ, (w + logarithmicGraphStep).im = w.im + 2 * Real.pi := fun w => by
    simp [logarithmicGraphStep]
  have hR_ov_sub : ∀ w ∈ R_ov,
      w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N ∧
      w + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
    intro w hw
    have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
    refine ⟨⟨hw.1, hw.2.1, hw.2.2.1, by nlinarith only [hw.2.2.2, hN1, Real.pi_pos]⟩, ?_⟩
    refine ⟨by rw [hstep_re]; exact hw.1,
            by rw [hstep_re]; exact hw.2.1,
            by rw [hstep_im]; linarith only [hw.2.2.1, Real.pi_pos],
            by rw [hstep_im]; nlinarith only [hw.2.2.2, hN1, Real.pi_pos]⟩
  have hsep_ne : ∀ w ∈ R_ov, sublinearSepSeparation g.u w ≠ 0 := by
    intro w hw h0
    have hmem := hR_ov_sub w hw
    have hu_eq : g.u (w + logarithmicGraphStep) = g.u w := sub_eq_zero.mp h0
    have hT_eq : g.T (Y (g.Ψ (w + logarithmicGraphStep)) - Y y) = g.T (Y (g.Ψ w) - Y y) := by
      rw [g.mg.graph _ hmem.2, g.mg.graph _ hmem.1]
      ext j; fin_cases j
      · simp [logarithmicGraph, logarithmicGraphStep, Complex.exp_add, Complex.exp_two_pi_mul_I]
      · simp [logarithmicGraph, logarithmicGraphStep, Complex.exp_add, Complex.exp_two_pi_mul_I]
      · simp [logarithmicGraph, hu_eq]
    have hY_eq : Y (g.Ψ (w + logarithmicGraphStep)) = Y (g.Ψ w) :=
      sub_left_inj.mp (g.T.injective hT_eq)
    have hΨ_eq : g.Ψ (w + logarithmicGraphStep) = g.Ψ w := d.closedEmbedding.injective hY_eq
    have hw_eq : w + logarithmicGraphStep = w := g.injOn hmem.2 hmem.1 hΨ_eq
    have hstep0 : logarithmicGraphStep = 0 := add_left_cancel (a := w) (by simpa using hw_eq)
    have him := congrArg Complex.im hstep0
    simp [logarithmicGraphStep] at him
  have hR_ov_conv : Convex ℝ R_ov := by
    have hgt : ∀ {a b x y L : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → L < x → L < y → L < a * x + b * y := by
      intro a b x y L ha hb hab hx hy
      by_cases ha0 : a = 0
      · subst ha0; simp at hab; subst hab; simpa using hy
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1 : a * L < a * x := mul_lt_mul_of_pos_left hx ha_pos
        have h2 : b * L ≤ b * y := mul_le_mul_of_nonneg_left hy.le hb
        have h3 : L = a * L + b * L := by linear_combination -L * hab
        linarith only [h1, h2, h3]
    have hlt : ∀ {a b x y U : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → x < U → y < U → a * x + b * y < U := by
      intro a b x y U ha hb hab hx hy
      have h := hgt ha hb hab (show -U < -x by linarith only [hx]) (show -U < -y by linarith only [hy])
      linarith only [h]
    intro x hx z hz a b ha hb hab
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      exact hgt ha hb hab hx.1 hz.1
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      exact hlt ha hb hab hx.2.1 hz.2.1
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      exact hgt ha hb hab hx.2.2.1 hz.2.2.1
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      exact hlt ha hb hab hx.2.2.2 hz.2.2.2
  have hsep_cont : ContinuousOn (sublinearSepSeparation g.u) R_ov := by
    intro w hw
    have hmem := hR_ov_sub w hw
    have h1 : ContinuousAt (fun z => g.u (z + logarithmicGraphStep)) w :=
      ContinuousAt.comp ((g.mg.smooth _ hmem.2).continuousAt) (continuousAt_id.add continuousAt_const)
    have h2 : ContinuousAt g.u w := (g.mg.smooth _ hmem.1).continuousAt
    exact (h1.sub h2).continuousWithinAt
  let w_ref : ℂ := (Real.log s : ℂ) + ((g.α + Real.pi : ℝ) : ℂ) * I
  have hw_ref : w_ref ∈ R_ov := by
    have hN1 : (23 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 23 ≤ N - 1 by omega)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [w_ref]
    · exact Real.log_lt_log (by positivity) (by linarith only [hs_pos])
    · exact Real.log_lt_log hs_pos (by linarith only [hs_out, hs_pos])
    · exact Real.pi_pos
    · nlinarith only [hN1, Real.pi_pos]
  have hsep_const_sign :
      (∀ w ∈ R_ov, sublinearSepSeparation g.u w < 0) ∨
      (∀ w ∈ R_ov, 0 < sublinearSepSeparation g.u w) := by
    have hconn := hR_ov_conv.isPreconnected.image _ hsep_cont
    rcases lt_or_gt_of_ne (hsep_ne w_ref hw_ref) with hneg | hpos
    · left; intro w hw
      by_contra hge; push Not at hge
      have h0 : (0 : ℝ) ∈ sublinearSepSeparation g.u '' R_ov :=
        hconn.Icc_subset ⟨w_ref, hw_ref, rfl⟩ ⟨w, hw, rfl⟩ ⟨hneg.le, hge⟩
      obtain ⟨z, hz, hz0⟩ := h0; exact hsep_ne z hz hz0
    · right; intro w hw
      by_contra hle; push Not at hle
      have h0 : (0 : ℝ) ∈ sublinearSepSeparation g.u '' R_ov :=
        hconn.Icc_subset ⟨w, hw, rfl⟩ ⟨w_ref, hw_ref, rfl⟩ ⟨hle, hpos.le⟩
      obtain ⟨z, hz, hz0⟩ := h0; exact hsep_ne z hz hz0
  let flipped : Bool := decide (0 < sublinearSepSeparation g.u w_ref)
  let L_norm : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    if flipped then g.T.trans utsMgHeightFlip else g.T
  let u_norm : ℂ → ℝ := if flipped then (fun w => -g.u w) else g.u
  have hchoice : (flipped = false ∧ L_norm = g.T ∧ u_norm = g.u) ∨
      (flipped = true ∧ L_norm = g.T.trans utsMgHeightFlip ∧ u_norm = fun w => -g.u w) := by
    cases hf : flipped
    · left; exact ⟨rfl, by simp [L_norm, hf], by simp [u_norm, hf]⟩
    · right; exact ⟨rfl, by simp [L_norm, hf], by simp [u_norm, hf]⟩
  have hmg_norm : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) L_norm
      g.Ψ u_norm (s / 4) (R_loc / (2 * C₂)) g.α N ε := by
    rcases hchoice with ⟨_, hL, hu⟩ | ⟨_, hL, hu⟩
    · rw [hL, hu]; exact g.mg
    · rw [hL, hu]; exact almostFlatMultigraph_flip_sign g.mg
  have hL_orth : ∀ a b, L_norm a ⬝ᵥ L_norm b = a ⬝ᵥ b := hmg_norm.orthogonal
  have hsep_norm : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
      w + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N →
      u_norm (w + logarithmicGraphStep) < u_norm w := by
    intro w hw hw_step
    have hw_ov : w ∈ R_ov := by
      have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
      refine ⟨hw.1, hw.2.1, hw.2.2.1, ?_⟩
      have him := hw_step.2.2.2
      rw [hstep_im] at him
      nlinarith only [him, hN1, Real.pi_pos]
    rcases hchoice with ⟨hff, _, hu_eq⟩ | ⟨hft, _, hu_eq⟩
    · have hnot : ¬ (0 < sublinearSepSeparation g.u w_ref) := by
        simpa [flipped] using hff
      rcases hsep_const_sign with hall_neg | hall_pos
      · rw [hu_eq]; exact sub_neg.mp (hall_neg w hw_ov)
      · exact (hnot (hall_pos w_ref hw_ref)).elim
    · have hpos : 0 < sublinearSepSeparation g.u w_ref := by
        simpa [flipped] using hft
      rcases hsep_const_sign with hall_neg | hall_pos
      · linarith only [hpos, hall_neg w_ref hw_ref]
      · rw [hu_eq]; dsimp; linarith only [sub_pos.mp (hall_pos w hw_ov)]
  -- Step 2: Polar Lipschitz helper (exact radial & angular MVT on `almostFlatLogRegion`).
  have hrad_lip : ∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
      ∀ ρ₁ ∈ Ioo (s / 4) (R_loc / (2 * C₂)), ∀ ρ₂ ∈ Ioo (s / 4) (R_loc / (2 * C₂)),
        |u_norm ((Real.log ρ₁ : ℂ) + (θ : ℂ) * I) - u_norm ((Real.log ρ₂ : ℂ) + (θ : ℂ) * I)| ≤
          ε * |ρ₁ - ρ₂| := by
    intro θ hθ ρ₁ hρ₁ ρ₂ hρ₂
    wlog hle : ρ₁ ≤ ρ₂ generalizing ρ₁ ρ₂
    · rw [abs_sub_comm, abs_sub_comm ρ₁ ρ₂]
      exact this ρ₂ hρ₂ ρ₁ hρ₁ (le_of_not_ge hle)
    let γ : ℝ → ℂ := fun ρ => (Real.log ρ : ℂ) + (θ : ℂ) * I
    have hγ_mem : ∀ ρ ∈ Icc ρ₁ ρ₂, γ ρ ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
      intro ρ hρ
      have hρ_pos : 0 < ρ := (by positivity : (0 : ℝ) < s / 4).trans (hρ₁.1.trans_le hρ.1)
      refine ⟨by simp [γ]; exact Real.log_lt_log (by positivity) (hρ₁.1.trans_le hρ.1),
              by simp [γ]; exact Real.log_lt_log hρ_pos (hρ.2.trans_lt hρ₂.2),
              by simp [γ]; exact hθ.1, by simp [γ]; exact hθ.2⟩
    have hderiv : ∀ ρ ∈ Icc ρ₁ ρ₂,
        HasDerivAt (fun t => u_norm (γ t)) (ρ⁻¹ * fderiv ℝ u_norm (γ ρ) 1) ρ := by
      intro ρ hρ
      have hρ_pos : 0 < ρ := (by positivity : (0 : ℝ) < s / 4).trans (hρ₁.1.trans_le hρ.1)
      have hdu := (hmg_norm.smooth _ (hγ_mem ρ hρ)).differentiableAt (by simp)
      have hγd : HasDerivAt γ ((ρ⁻¹ : ℝ) • (1 : ℂ)) ρ := by
        have h1 := (Real.hasDerivAt_log hρ_pos.ne').ofReal_comp.add_const ((θ : ℂ) * I)
        simpa [γ, Complex.real_smul] using h1
      have hcomp := hdu.hasFDerivAt.comp_hasDerivAt ρ hγd
      rwa [map_smul, smul_eq_mul] at hcomp
    have hspeed : ∀ ρ ∈ Icc ρ₁ ρ₂, ‖deriv (fun t => u_norm (γ t)) ρ‖ ≤ ε := by
      intro ρ hρ
      have hρ_pos : 0 < ρ := (by positivity : (0 : ℝ) < s / 4).trans (hρ₁.1.trans_le hρ.1)
      rw [(hderiv ρ hρ).deriv, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hρ_pos]
      have hgr := hmg_norm.gradient _ (hγ_mem ρ hρ)
      have hre : (γ ρ).re = Real.log ρ := by simp [γ]
      have hexp : Real.exp (2 * Real.log ρ) = ρ ^ 2 := by
        rw [show 2 * Real.log ρ = Real.log ρ * 2 by ring, Real.exp_mul, Real.exp_log hρ_pos]; norm_num
      rw [hre, hexp] at hgr
      have habs : |fderiv ℝ u_norm (γ ρ) 1| ≤ ε * ρ := by
        apply abs_le_of_sq_le_sq _ (mul_nonneg hε_pos.le hρ_pos.le)
        nlinarith only [hgr, sq_nonneg (fderiv ℝ u_norm (γ ρ) I)]
      calc ρ⁻¹ * |fderiv ℝ u_norm (γ ρ) 1| ≤ ρ⁻¹ * (ε * ρ) :=
            mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hρ_pos.le)
        _ = ε := by field_simp [hρ_pos.ne']
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun ρ hρ => (hderiv ρ hρ).differentiableAt) hspeed (convex_Icc ρ₁ ρ₂)
      (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
    simpa only [Real.norm_eq_abs, abs_sub_comm] using hmvt
  have hang_lip : ∀ ρ ∈ Ioo (s / 4) (R_loc / (2 * C₂)),
      ∀ θ₁ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
      ∀ θ₂ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
        |u_norm ((Real.log ρ : ℂ) + (θ₁ : ℂ) * I) - u_norm ((Real.log ρ : ℂ) + (θ₂ : ℂ) * I)| ≤
          ε * ρ * |θ₁ - θ₂| := by
    intro ρ hρ θ₁ hθ₁ θ₂ hθ₂
    have hρ_pos : 0 < ρ := (by positivity : (0 : ℝ) < s / 4).trans hρ.1
    wlog hle : θ₁ ≤ θ₂ generalizing θ₁ θ₂
    · rw [abs_sub_comm, abs_sub_comm θ₁ θ₂]
      exact this θ₂ hθ₂ θ₁ hθ₁ (le_of_not_ge hle)
    let γ : ℝ → ℂ := fun θ => (Real.log ρ : ℂ) + (θ : ℂ) * I
    have hγ_mem : ∀ θ ∈ Icc θ₁ θ₂, γ θ ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
      intro θ hθ
      refine ⟨by simp [γ]; exact Real.log_lt_log (by positivity) hρ.1,
              by simp [γ]; exact Real.log_lt_log hρ_pos hρ.2,
              by simp [γ]; exact hθ₁.1.trans_le hθ.1,
              by simp [γ]; exact hθ.2.trans_lt hθ₂.2⟩
    have hderiv : ∀ θ ∈ Icc θ₁ θ₂, HasDerivAt (fun t => u_norm (γ t)) (fderiv ℝ u_norm (γ θ) I) θ := by
      intro θ hθ
      have hdu := (hmg_norm.smooth _ (hγ_mem θ hθ)).differentiableAt (by simp)
      have hγd : HasDerivAt γ I θ := by
        simpa [γ] using ((hasDerivAt_id θ).ofReal_comp.mul_const I).const_add (Real.log ρ : ℂ)
      exact hdu.hasFDerivAt.comp_hasDerivAt θ hγd
    have hspeed : ∀ θ ∈ Icc θ₁ θ₂, ‖deriv (fun t => u_norm (γ t)) θ‖ ≤ ε * ρ := by
      intro θ hθ
      rw [(hderiv θ hθ).deriv, Real.norm_eq_abs]
      have hgr := hmg_norm.gradient _ (hγ_mem θ hθ)
      have hre : (γ θ).re = Real.log ρ := by simp [γ]
      have hexp : Real.exp (2 * Real.log ρ) = ρ ^ 2 := by
        rw [show 2 * Real.log ρ = Real.log ρ * 2 by ring, Real.exp_mul, Real.exp_log hρ_pos]; norm_num
      rw [hre, hexp] at hgr
      apply abs_le_of_sq_le_sq _ (mul_nonneg hε_pos.le hρ_pos.le)
      nlinarith only [hgr, sq_nonneg (fderiv ℝ u_norm (γ θ) 1)]
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun θ hθ => (hderiv θ hθ).differentiableAt) hspeed (convex_Icc θ₁ θ₂)
      (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
    simpa only [Real.norm_eq_abs, abs_sub_comm] using hmvt
  -- Step 3: Base height at `ρ = s` from `g.near_center`: `s^2 + u^2 ≤ 4 s^2 ⇒ |u| ≤ (174 / 100) s`.
  obtain ⟨θ₀, hθ₀_lo, hθ₀_hi, hθ₀_edist⟩ := g.near_center
  have hθ₀_dist : dist (coordinateToEuclidean (Y y))
      (coordinateToEuclidean (Y (g.Ψ ((Real.log s : ℂ) + (θ₀ : ℂ) * I)))) ≤ 2 * s :=
    dist_le_of_thinSlabIntrinsicEDist_le d (by positivity) hθ₀_edist
  have hs_Ioo : s ∈ Ioo (s / 4) (R_loc / (2 * C₂)) :=
    ⟨by linarith only [hs_pos], by linarith only [hs_out, hs_pos]⟩
  have hw₀_mem : (Real.log s : ℂ) + (θ₀ : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
    ⟨by simp; exact Real.log_lt_log (by positivity) hs_Ioo.1,
     by simp; exact Real.log_lt_log hs_pos hs_Ioo.2,
     by simp; exact hθ₀_lo, by simp; exact hθ₀_hi⟩
  have hbase_θ₀ : |u_norm ((Real.log s : ℂ) + (θ₀ : ℂ) * I)| ≤ (174 / 100 : ℝ) * s := by
    have hnorm_le : ‖coordinateToEuclidean (L_norm (Y (g.Ψ ((Real.log s : ℂ) + (θ₀ : ℂ) * I)) - Y y))‖ ≤
        2 * s := by
      rw [orthogonal_coord_norm_eq hL_orth, map_sub, ← dist_eq_norm, dist_comm]
      exact hθ₀_dist
    rw [hmg_norm.graph _ hw₀_mem] at hnorm_le
    have hsq : ‖coordinateToEuclidean (logarithmicGraph u_norm ((Real.log s : ℂ) + (θ₀ : ℂ) * I))‖ ^ 2 ≤
        (2 * s) ^ 2 := sq_le_sq' (by linarith only [norm_nonneg (coordinateToEuclidean (logarithmicGraph u_norm ((Real.log s : ℂ) + (θ₀ : ℂ) * I))), hs_pos]) hnorm_le
    rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
      star_trivial] at hsq
    simp only [dotProduct, Fin.sum_univ_three, logarithmicGraph, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hsq
    have hexp_sq : (Complex.exp ((Real.log s : ℂ) + (θ₀ : ℂ) * I)).re ^ 2 +
        (Complex.exp ((Real.log s : ℂ) + (θ₀ : ℂ) * I)).im ^ 2 = s ^ 2 := by
      have h1 : (Complex.exp ((Real.log s : ℂ) + (θ₀ : ℂ) * I)).re ^ 2 +
          (Complex.exp ((Real.log s : ℂ) + (θ₀ : ℂ) * I)).im ^ 2 =
          ‖Complex.exp ((Real.log s : ℂ) + (θ₀ : ℂ) * I)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [h1, Complex.norm_exp]; simp [Real.exp_log hs_pos]
    have hu_sq : u_norm ((Real.log s : ℂ) + (θ₀ : ℂ) * I) ^ 2 ≤ 3 * s ^ 2 := by
      nlinarith only [hsq, hexp_sq]
    apply abs_le_of_sq_le_sq _ (by positivity)
    nlinarith only [hu_sq, sq_nonneg s]
  have hheight_s : ∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
      |u_norm ((Real.log s : ℂ) + (θ : ℂ) * I)| ≤ (175 / 100 : ℝ) * s := by
    intro θ hθ
    have hdiff := hang_lip s hs_Ioo θ hθ θ₀ ⟨hθ₀_lo, hθ₀_hi⟩
    have hθ_dist : |θ - θ₀| ≤ 2 * Real.pi * (N : ℝ) :=
      abs_le.mpr ⟨by linarith only [hθ.1, hθ₀_hi], by linarith only [hθ.2, hθ₀_lo]⟩
    have hdiff_le : |u_norm ((Real.log s : ℂ) + (θ : ℂ) * I) -
        u_norm ((Real.log s : ℂ) + (θ₀ : ℂ) * I)| ≤ (1 / 100 : ℝ) * s := by
      calc _ ≤ ε * s * |θ - θ₀| := hdiff
        _ ≤ ε * s * (2 * Real.pi * (N : ℝ)) := mul_le_mul_of_nonneg_left hθ_dist (by positivity)
        _ = (2 * Real.pi * (N : ℝ) * ε) * s := by ring
        _ ≤ (1 / 100 : ℝ) * s := mul_le_mul_of_nonneg_right hNε hs_pos.le
    have htri := abs_add_le (u_norm ((Real.log s : ℂ) + (θ : ℂ) * I) -
      u_norm ((Real.log s : ℂ) + (θ₀ : ℂ) * I)) (u_norm ((Real.log s : ℂ) + (θ₀ : ℂ) * I))
    rw [sub_add_cancel] at htri
    linarith only [htri, hdiff_le, hbase_θ₀]
  have hheight_3s : ∀ ρ ∈ Icc (3 * s / 4) (3 * s), ∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
      |u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I)| ≤ (176 / 100 : ℝ) * s := by
    intro ρ hρ θ hθ
    have hρ_Ioo : ρ ∈ Ioo (s / 4) (R_loc / (2 * C₂)) :=
      ⟨by linarith only [hs_pos, hρ.1], by linarith only [hs_out, hs_pos, hρ.2]⟩
    have hdiff := hrad_lip θ hθ ρ hρ_Ioo s hs_Ioo
    have habs : |ρ - s| ≤ 2 * s := abs_le.mpr ⟨by linarith only [hρ.1, hs_pos], by linarith only [hρ.2]⟩
    have hprod : ε * |ρ - s| ≤ (1 / 1000 : ℝ) * (2 * s) :=
      mul_le_mul hε_milli habs (abs_nonneg _) (by norm_num)
    have htri := abs_add_le (u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I) -
      u_norm ((Real.log s : ℂ) + (θ : ℂ) * I)) (u_norm ((Real.log s : ℂ) + (θ : ℂ) * I))
    rw [sub_add_cancel] at htri
    have hs1 := hheight_s θ hθ
    linarith only [htri, hdiff, hprod, hs1, hs_pos]
  have hR_pos : 0 < R_loc := lt_trans (by positivity) hscale
  have hheight_3ρ : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
      ((3 / 4 : ℝ) * s) ≤ Real.exp w.re → |u_norm w| ≤ 3 * Real.exp w.re := by
    intro w hw hρ_ge
    set ρ : ℝ := Real.exp w.re
    have hρ_Ioo : ρ ∈ Ioo (s / 4) (R_loc / (2 * C₂)) :=
      ⟨by rw [← Real.exp_log (by positivity : (0 : ℝ) < s / 4)]; exact Real.exp_lt_exp.mpr hw.1,
       by rw [← Real.exp_log (by positivity : (0 : ℝ) < R_loc / (2 * C₂))]; exact Real.exp_lt_exp.mpr hw.2.1⟩
    have hw_eq : (Real.log ρ : ℂ) + (w.im : ℂ) * I = w := by
      rw [Real.log_exp]; exact Complex.re_add_im w
    have hdiff := hrad_lip w.im ⟨hw.2.2.1, hw.2.2.2⟩ ρ hρ_Ioo s hs_Ioo
    rw [hw_eq] at hdiff
    have hs1 := hheight_s w.im ⟨hw.2.2.1, hw.2.2.2⟩
    have htri := abs_add_le (u_norm w - u_norm ((Real.log s : ℂ) + (w.im : ℂ) * I))
      (u_norm ((Real.log s : ℂ) + (w.im : ℂ) * I))
    rw [sub_add_cancel] at htri
    have habs_le : |ρ - s| ≤ ρ + s := by
      have h1 := abs_sub_le ρ 0 s
      rw [sub_zero, zero_sub, abs_neg, abs_of_pos (Real.exp_pos w.re), abs_of_pos hs_pos] at h1
      exact h1
    have hprod : ε * |ρ - s| ≤ (1 / 1000 : ℝ) * (ρ + s) :=
      mul_le_mul hε_milli habs_le (abs_nonneg _) (by norm_num)
    linarith only [htri, hdiff, hprod, hs1, hρ_ge, hs_pos, Real.exp_pos w.re]
  exact ⟨L_norm,u_norm,flipped,hL_orth,hchoice,hmg_norm,hsep_norm,hheight_s,hheight_3s,hheight_3ρ⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_graph_of_any_true_disk_blowup_pair_has_ordered_turns_and_small_inner_height_without_global_slab_thickness
