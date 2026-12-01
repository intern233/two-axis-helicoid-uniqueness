import TwoAxisHelicoid.ThinSlabStackingClopen

/-!
# Single-step sheet ordering for CM IV Corollary III.1.3 (Node C5 step)

Proves the unconditional single-step horizontal sheet ordering `g_{i+1} < g_i` for both Alt (1)
and Alt (2) of `ThinSlabPStarData` using v2 `ThinSlabOtherHalfData` (`below_graph`,
`frontier_sub_core`, `Ehat_inner_sub_comp`, `graph_sub_E`, `graph₂_sub_E`) and the clopen sheet
lemmas (`ThinSlabStackingClopen`):

* `thin_slab_exists_angle_in_band`, `thin_slab_halfLog_eq_of_angle_close`;
* `ThinSlabHorizontalPairGraph.canonical_sheets`: canonical consecutive horizontal sheets
  `θ_low, θ_hi` along any unit direction `e`, with `g_low < g_hi` and C4 separation lower bound;
* `thin_slab_propagate_sheet_lt`: propagates strict sheet ordering from an inner point `w_out`
  radially out to `R_min` and around the annulus in 3 steps of `Δθ / 3` to the target `p`;
* `thin_slab_lemma_III12_refined`: refines Node C6 with the exact Alt (1) / Alt (2) dichotomy;
* `thin_slab_step_sheet_lt`: unconditional proof of `g₂(θ₂, p) < g₁(θ₁, p)` for a stepped pair.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

/-! ## Angular helpers and canonical consecutive horizontal sheets -/

/-- Any unit complex number `u` has a unique angle `θ ∈ [a, a + 2π)` with `exp (θ * I) = u`. -/
theorem thin_slab_exists_angle_in_band (a : ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ θ : ℝ, a ≤ θ ∧ θ < a + 2 * Real.pi ∧ exp ((θ : ℂ) * I) = u := by
  set k : ℤ := Int.ceil ((a - Complex.arg u) / (2 * Real.pi))
  set θ : ℝ := Complex.arg u + 2 * Real.pi * (k : ℝ)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 : (a - Complex.arg u) / (2 * Real.pi) ≤ (k : ℝ) := Int.le_ceil _
  have h2 : (k : ℝ) < (a - Complex.arg u) / (2 * Real.pi) + 1 := Int.ceil_lt_add_one _
  have hle : a ≤ θ := by
    have hm := (div_le_iff₀ h2pi).mp h1; dsimp only [θ]; linarith only [hm]
  have hlt : θ < a + 2 * Real.pi := by
    have hm := mul_lt_mul_of_pos_left h2 h2pi
    have heq : 2 * Real.pi * ((a - Complex.arg u) / (2 * Real.pi) + 1) =
        a - Complex.arg u + 2 * Real.pi := by field_simp [Real.pi_pos.ne']
    dsimp only [θ]; linarith only [hm, heq]
  have hexp : exp ((θ : ℂ) * I) = u := by
    have hrew : (θ : ℂ) * I = (Complex.arg u : ℂ) * I + (k : ℂ) * (2 * Real.pi * I) := by
      dsimp only [θ]; push_cast; ring
    rw [hrew, exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hnorm := Complex.norm_mul_exp_arg_mul_I u
    rw [hu, ofReal_one, one_mul] at hnorm
    exact hnorm
  exact ⟨θ, hle, hlt, hexp⟩

/-- Two half-plane log branches whose axis angles differ by at most `π / 3` agree identically on
their common positive half-plane overlap. -/
theorem thin_slab_halfLog_eq_of_angle_close {y' w : ℂ} {θ₁ θ₂ : ℝ}
    (h1 : 0 < ((w - y') * exp (-((θ₁ : ℂ) * I))).re)
    (h2 : 0 < ((w - y') * exp (-((θ₂ : ℂ) * I))).re)
    (hclose : |θ₁ - θ₂| ≤ Real.pi / 3) :
    thinSlabHalfLog y' θ₁ w = thinSlabHalfLog y' θ₂ w := by
  have hne1 : (w - y') * exp (-((θ₁ : ℂ) * I)) ≠ 0 := by
    intro h0; rw [h0, zero_re] at h1; exact lt_irrefl 0 h1
  have hne2 : (w - y') * exp (-((θ₂ : ℂ) * I)) ≠ 0 := by
    intro h0; rw [h0, zero_re] at h2; exact lt_irrefl 0 h2
  have hexp_eq : exp (thinSlabHalfLog y' θ₁ w) = exp (thinSlabHalfLog y' θ₂ w) := by
    have he1 : exp (thinSlabHalfLog y' θ₁ w) = w - y' := by
      unfold thinSlabHalfLog
      rw [exp_add, Complex.exp_log hne1, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    have he2 : exp (thinSlabHalfLog y' θ₂ w) = w - y' := by
      unfold thinSlabHalfLog
      rw [exp_add, Complex.exp_log hne2, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    rw [he1, he2]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
  have ha1 : |Complex.arg ((w - y') * exp (-((θ₁ : ℂ) * I)))| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1)
  have ha2 : |Complex.arg ((w - y') * exp (-((θ₂ : ℂ) * I)))| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h2)
  have him_eq : (thinSlabHalfLog y' θ₁ w).im - (thinSlabHalfLog y' θ₂ w).im = (k : ℝ) * (2 * Real.pi) := by
    have h := congrArg Complex.im hk
    simp only [add_im, mul_im, mul_re, intCast_re, intCast_im, ofReal_re, ofReal_im, re_ofNat,
      im_ofNat, I_re, I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero] at h
    linarith only [h]
  have him1 : (thinSlabHalfLog y' θ₁ w).im = Complex.arg ((w - y') * exp (-((θ₁ : ℂ) * I))) + θ₁ := by
    simp [thinSlabHalfLog, Complex.log_im]
  have him2 : (thinSlabHalfLog y' θ₂ w).im = Complex.arg ((w - y') * exp (-((θ₂ : ℂ) * I))) + θ₂ := by
    simp [thinSlabHalfLog, Complex.log_im]
  have hpi := Real.pi_pos
  have ha1' := abs_lt.mp ha1
  have ha2' := abs_lt.mp ha2
  have hc' := abs_le.mp hclose
  have hk_lt : |(k : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith only [him_eq, him1, him2, ha1'.1, ha1'.2, ha2'.1, ha2'.2, hc'.1, hc'.2, hpi]
  have hk0 : k = 0 := by
    by_contra hne
    have hge : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    linarith only [hk_lt, hge]
  subst hk0; simpa using hk

/-- Canonical consecutive horizontal sheet pair `(θ_low, θ_hi)` for a `ThinSlabHorizontalPairGraph`
along a unit direction `e`, chosen inside the safe middle band so `±π` shifts stay inside
`almostFlatLogRegion` and `sep_lower` applies at every point of the half-annulus. -/
theorem ThinSlabHorizontalPairGraph.canonical_sheets {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r : ℝ}
    {c : ThinSlabPart3Constants} {d : ThinSlabVerticalDisk M Y V r c.β₀}
    {y : M} {s R_loc : ℝ} {g : ThinSlabPairGraph d y s R_loc part3N c.ε c.C₂ c.C₃}
    (hg : ThinSlabHorizontalPairGraph c d g) (hs : 0 < s) {e : ℂ} (he : ‖e‖ = 1) :
    ∃ (θ_low θ_hi : ℝ),
      hg.α_h + Real.pi * part3SepSheets + 5 * Real.pi + 2 ≤ θ_low ∧
      θ_low < hg.α_h + Real.pi * part3SepSheets + 9 * Real.pi + 2 ∧
      hg.α_h + Real.pi * part3SepSheets + 5 * Real.pi + 2 ≤ θ_hi ∧
      θ_hi < hg.α_h + Real.pi * part3SepSheets + 9 * Real.pi + 2 ∧
      exp ((θ_low : ℂ) * I) = e ∧ exp ((θ_hi : ℂ) * I) = e ∧
      (∀ w ∈ thinSlabHalfAnnulus (spatialGraphProjection 0 1 (Y y)) (2 * s) (R_loc / (4 * c.C₂)) θ_low,
        Y y 2 + hg.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y)) θ_low w) <
        Y y 2 + hg.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y)) θ_hi w)) ∧
      (∀ w ∈ thinSlabHalfAnnulus (spatialGraphProjection 0 1 (Y y)) (2 * s) (R_loc / (4 * c.C₂)) θ_low,
        4 * s ≤ ‖w - spatialGraphProjection 0 1 (Y y)‖ →
        Real.exp (part3SepSheets + 1) * ‖w - spatialGraphProjection 0 1 (Y y)‖ < R_loc / (4 * c.C₂) →
        (c.C₃ / (2 * part3HarnackFactor)) * (s / ‖w - spatialGraphProjection 0 1 (Y y)‖) ^ part3SepExp * s ≤
          (Y y 2 + hg.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y)) θ_hi w)) -
          (Y y 2 + hg.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y)) θ_low w))) := by
  obtain ⟨θ₀, hθ₀_ge, hθ₀_lt, hθ₀_exp⟩ :=
    thin_slab_exists_angle_in_band (hg.α_h + Real.pi * part3SepSheets + 5 * Real.pi + 2) he
  set θ₁ : ℝ := θ₀ + 2 * Real.pi
  have hθ₁_exp : exp ((θ₁ : ℂ) * I) = e := by
    rw [show (θ₁ : ℂ) * I = (θ₀ : ℂ) * I + 2 * Real.pi * I by dsimp [θ₁]; push_cast; ring,
      exp_add, Complex.exp_two_pi_mul_I, mul_one, hθ₀_exp]
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hNS := part3SepSheets_gt_ten
  have hNsep := part3N_ge_sep
  have hN30 := part3N_ge_30
  have hN2 : ((part3N - 5 : ℕ) : ℝ) = (part3N : ℝ) - 5 := by
    simpa using Nat.cast_sub (R := ℝ) (show 5 ≤ part3N by omega)
  have hθ₀_hi : θ₀ ≤ hg.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - Real.pi / 2 := by
    rw [hN2]; nlinarith only [hθ₀_lt, hNsep, hNS, hpi3]
  have hθ₁_hi : θ₁ ≤ hg.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - Real.pi / 2 := by
    rw [hN2]; dsimp [θ₁]; nlinarith only [hθ₀_lt, hNsep, hNS, hpi3]
  have hsh0 := thin_slab_horizontal_multigraph_sheet_on_halfplane hg.mg_h (by positivity)
    (by nlinarith only [hθ₀_ge, hNS, hpi3]) hθ₀_hi
  have hsh1 := thin_slab_horizontal_multigraph_sheet_on_halfplane hg.mg_h (by positivity)
    (by dsimp [θ₁]; nlinarith only [hθ₀_ge, hNS, hpi3]) hθ₁_hi
  set y' := spatialGraphProjection 0 1 (Y y)
  have hstep_L : ∀ w : ℂ, thinSlabHalfLog y' θ₁ w = thinSlabHalfLog y' θ₀ w + logarithmicGraphStep := by
    intro w
    have hneg_exp : exp (-((θ₁ : ℂ) * I)) = exp (-((θ₀ : ℂ) * I)) := by
      rw [Complex.exp_neg, Complex.exp_neg, hθ₁_exp, hθ₀_exp]
    unfold thinSlabHalfLog logarithmicGraphStep
    rw [hneg_exp]; dsimp [θ₁]; push_cast; ring
  have hU_eq : thinSlabHalfAnnulus y' (2 * s) (R_loc / (4 * c.C₂)) θ₁ =
      thinSlabHalfAnnulus y' (2 * s) (R_loc / (4 * c.C₂)) θ₀ := by
    have hneg_exp : exp (-((θ₁ : ℂ) * I)) = exp (-((θ₀ : ℂ) * I)) := by
      rw [Complex.exp_neg, Complex.exp_neg, hθ₁_exp, hθ₀_exp]
    simp [thinSlabHalfAnnulus, hneg_exp]
  have hsep_at : ∀ w ∈ thinSlabHalfAnnulus y' (2 * s) (R_loc / (4 * c.C₂)) θ₀,
      4 * s ≤ ‖w - y'‖ → Real.exp (part3SepSheets + 1) * ‖w - y'‖ < R_loc / (4 * c.C₂) →
      (c.C₃ / (2 * part3HarnackFactor)) * (s / ‖w - y'‖) ^ part3SepExp * s ≤
        |sublinearSepSeparation hg.u_h (thinSlabHalfLog y' θ₀ w)| := by
    intro w hw h4s hout
    set L0 := thinSlabHalfLog y' θ₀ w
    have hnorm_e : ‖exp (-((θ₀ : ℂ) * I))‖ = 1 := by rw [Complex.norm_exp]; simp
    have hL0_re : L0.re = Real.log ‖w - y'‖ := by simp [L0, thinSlabHalfLog, Complex.log_re, hnorm_e]
    have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw.1))
    have hL0_im : L0.im = Complex.arg ((w - y') * exp (-((θ₀ : ℂ) * I))) + θ₀ := by
      simp [L0, thinSlabHalfLog, Complex.log_im]
    have hL0_eq : L0 = (Real.log ‖w - y'‖ : ℂ) + (L0.im : ℂ) * I := by
      rw [← hL0_re]; exact (Complex.re_add_im L0).symm
    rw [hL0_eq]
    exact hg.sep_lower ‖w - y'‖ L0.im h4s hout
      (by rw [hL0_im]; linarith only [harg.1, hθ₀_ge, hpi])
      (by rw [hL0_im, hN2]; nlinarith only [harg.2, hθ₀_lt, hNsep, hNS, hpi3])
  rcases hg.sep_sign with hpos | hneg
  · refine ⟨θ₀, θ₁, hθ₀_ge, by linarith only [hθ₀_lt, hpi],
      by dsimp [θ₁]; linarith only [hθ₀_ge, hpi], by dsimp [θ₁]; linarith only [hθ₀_lt, hpi],
      hθ₀_exp, hθ₁_exp, ?_, ?_⟩
    · intro w hw
      have h1 := hsh0.1 w hw
      have h2 : thinSlabHalfLog y' θ₀ w + logarithmicGraphStep ∈
          almostFlatLogRegion (2 * s) (R_loc / (4 * c.C₂)) hg.α_h (part3N - 5) := by
        rw [← hstep_L w]; exact hsh1.1 w (by rwa [hU_eq])
      have hp := hpos _ h1 h2
      rw [hstep_L w]; unfold sublinearSepSeparation at hp; linarith only [hp]
    · intro w hw h4s hout
      have h1 := hsh0.1 w hw
      have h2 : thinSlabHalfLog y' θ₀ w + logarithmicGraphStep ∈
          almostFlatLogRegion (2 * s) (R_loc / (4 * c.C₂)) hg.α_h (part3N - 5) := by
        rw [← hstep_L w]; exact hsh1.1 w (by rwa [hU_eq])
      have hs_lo := hsep_at w hw h4s hout
      rw [abs_of_pos (hpos _ h1 h2)] at hs_lo
      rw [hstep_L w]; unfold sublinearSepSeparation at hs_lo; linarith only [hs_lo]
  · refine ⟨θ₁, θ₀, by dsimp [θ₁]; linarith only [hθ₀_ge, hpi],
      by dsimp [θ₁]; linarith only [hθ₀_lt, hpi], hθ₀_ge, by linarith only [hθ₀_lt, hpi],
      hθ₁_exp, hθ₀_exp, ?_, ?_⟩
    · intro w hw
      rw [hU_eq] at hw
      have h1 := hsh0.1 w hw
      have h2 : thinSlabHalfLog y' θ₀ w + logarithmicGraphStep ∈
          almostFlatLogRegion (2 * s) (R_loc / (4 * c.C₂)) hg.α_h (part3N - 5) := by
        rw [← hstep_L w]; exact hsh1.1 w (by rwa [hU_eq])
      have hn := hneg _ h1 h2
      rw [hstep_L w]; unfold sublinearSepSeparation at hn; linarith only [hn]
    · intro w hw h4s hout
      rw [hU_eq] at hw
      have h1 := hsh0.1 w hw
      have h2 : thinSlabHalfLog y' θ₀ w + logarithmicGraphStep ∈
          almostFlatLogRegion (2 * s) (R_loc / (4 * c.C₂)) hg.α_h (part3N - 5) := by
        rw [← hstep_L w]; exact hsh1.1 w (by rwa [hU_eq])
      have hs_lo := hsep_at w hw h4s hout
      rw [abs_of_neg (hneg _ h1 h2)] at hs_lo
      rw [hstep_L w]; unfold sublinearSepSeparation at hs_lo; linarith only [hs_lo]

/-! ## Annular propagation of strict sheet ordering via T2a -/

/-- Propagates strict sheet ordering `g₂ < g₁` from an inner witness `w_out` radially out to
`R_min` along `e_out`, then around the outer circle `‖w - y₀'‖ = R_min` in 3 steps of `Δθ / 3`
to the target direction `e_p`, and finally onto the target point `p`. -/
theorem thin_slab_propagate_sheet_lt {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r : ℝ}
    {c : ThinSlabPart3Constants} {d : ThinSlabVerticalDisk M Y V r c.β₀}
    {y₀ y₁ y₂ : M} {s₁ s₂ R_loc₁ R_loc₂ R_min : ℝ}
    {g₁ : ThinSlabPairGraph d y₁ s₁ R_loc₁ part3N c.ε c.C₂ c.C₃}
    {g₂ : ThinSlabPairGraph d y₂ s₂ R_loc₂ part3N c.ε c.C₂ c.C₃}
    (hg₁ : ThinSlabHorizontalPairGraph c d g₁) (hg₂ : ThinSlabHorizontalPairGraph c d g₂)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hRmin : 0 < R_min)
    (hy₁ : ‖spatialGraphProjection 0 1 (Y y₁) - spatialGraphProjection 0 1 (Y y₀)‖ < R_min / 16)
    (hy₂ : ‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₀)‖ < R_min / 16)
    (hs₁_R : s₁ < R_min / 32) (hs₂_R : s₂ < R_min / 32)
    (hRout₁ : 2 * R_min < R_loc₁ / (4 * c.C₂))
    (hRout₂ : 2 * R_min < R_loc₂ / (4 * c.C₂))
    {e_out e_p w_out p : ℂ} (he_out : ‖e_out‖ = 1) (he_p : ‖e_p‖ = 1)
    (hw_out1 : 2 * s₁ < ((w_out - spatialGraphProjection 0 1 (Y y₁)) * e_out⁻¹).re)
    (hw_out2 : 2 * s₂ < ((w_out - spatialGraphProjection 0 1 (Y y₂)) * e_out⁻¹).re)
    (hw_out_R : ‖w_out - spatialGraphProjection 0 1 (Y y₀)‖ < (7 / 4) * R_min)
    (hp_low : (7 / 16) * R_min ≤ ‖p - spatialGraphProjection 0 1 (Y y₀)‖)
    (hp_high : ‖p - spatialGraphProjection 0 1 (Y y₀)‖ ≤ (3 / 2) * R_min)
    (hp_dir : p - spatialGraphProjection 0 1 (Y y₀) = (‖p - spatialGraphProjection 0 1 (Y y₀)‖ : ℂ) * e_p)
    {θ₁ θ₂ : ℝ}
    (hθ₁_lo : hg₁.α_h + Real.pi * part3SepSheets + 5 * Real.pi + 2 ≤ θ₁)
    (hθ₁_hi : θ₁ < hg₁.α_h + Real.pi * part3SepSheets + 9 * Real.pi + 2)
    (hθ₂_lo : hg₂.α_h + Real.pi * part3SepSheets + 5 * Real.pi + 2 ≤ θ₂)
    (hθ₂_hi : θ₂ < hg₂.α_h + Real.pi * part3SepSheets + 9 * Real.pi + 2)
    (hθ₁_exp : exp ((θ₁ : ℂ) * I) = e_p) (hθ₂_exp : exp ((θ₂ : ℂ) * I) = e_p)
    (hstart : ∀ (α₁ α₂ : ℝ),
      hg₁.α_h + Real.pi / 2 ≤ α₁ → α₁ ≤ hg₁.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - Real.pi / 2 →
      hg₂.α_h + Real.pi / 2 ≤ α₂ → α₂ ≤ hg₂.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - Real.pi / 2 →
      exp ((α₁ : ℂ) * I) = e_out → exp ((α₂ : ℂ) * I) = e_out →
      Y y₂ 2 + hg₂.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y₂)) α₂ w_out) <
      Y y₁ 2 + hg₁.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y₁)) α₁ w_out)) :
    Y y₂ 2 + hg₂.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y₂)) θ₂ p) <
    Y y₁ 2 + hg₁.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y₁)) θ₁ p) := by
  set y₀' := spatialGraphProjection 0 1 (Y y₀)
  set y₁' := spatialGraphProjection 0 1 (Y y₁)
  set y₂' := spatialGraphProjection 0 1 (Y y₂)
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hNS := part3SepSheets_gt_ten
  have hNsep := part3N_ge_sep
  have hN30 := part3N_ge_30
  have hN2 : ((part3N - 5 : ℕ) : ℝ) = (part3N : ℝ) - 5 := by
    simpa using Nat.cast_sub (R := ℝ) (show 5 ≤ part3N by omega)
  -- Angular step `Δθ = arg (e_p * e_out⁻¹) ∈ (-π, π]`.
  set Δθ : ℝ := Complex.arg (e_p * e_out⁻¹)
  have hΔ_lo : -Real.pi < Δθ := Complex.neg_pi_lt_arg _
  have hΔ_hi : Δθ ≤ Real.pi := Complex.arg_le_pi _
  have hexp_Δ : exp ((Δθ : ℂ) * I) = e_p * e_out⁻¹ := by
    have hnorm : ‖e_p * e_out⁻¹‖ = 1 := by rw [norm_mul, norm_inv, he_p, he_out, inv_one, mul_one]
    have h := Complex.norm_mul_exp_arg_mul_I (e_p * e_out⁻¹)
    rwa [hnorm, ofReal_one, one_mul] at h
  have hstep_ang : ∀ k : ℕ, k ≤ 3 →
      let t : ℝ := (3 - (k : ℝ)) * (Δθ / 3)
      hg₁.α_h + Real.pi / 2 ≤ θ₁ - t ∧
      θ₁ - t ≤ hg₁.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - Real.pi / 2 ∧
      hg₂.α_h + Real.pi / 2 ≤ θ₂ - t ∧
      θ₂ - t ≤ hg₂.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - Real.pi / 2 := by
    intro k hk t
    have hk_le : (k : ℝ) ≤ 3 := by exact_mod_cast hk
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have ht_lo : -Real.pi ≤ t := by dsimp [t]; nlinarith only [hk_le, hk_nn, hΔ_lo, hΔ_hi]
    have ht_hi : t ≤ Real.pi := by dsimp [t]; nlinarith only [hk_le, hk_nn, hΔ_lo, hΔ_hi]
    rw [hN2]
    exact ⟨by nlinarith only [hθ₁_lo, ht_hi, hNS, hpi3], by nlinarith only [hθ₁_hi, ht_lo, hNsep, hNS, hpi3],
      by nlinarith only [hθ₂_lo, ht_hi, hNS, hpi3], by nlinarith only [hθ₂_hi, ht_lo, hNsep, hNS, hpi3]⟩
  -- Helper: convex half-disk `U_halfDisk c_dir` lies in both half-annuli for any `k ≤ 3`.
  have hstep_lt : ∀ (α₁ α₂ : ℝ) (u_dir : ℂ),
      hg₁.α_h + Real.pi / 2 ≤ α₁ → α₁ ≤ hg₁.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - Real.pi / 2 →
      hg₂.α_h + Real.pi / 2 ≤ α₂ → α₂ ≤ hg₂.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - Real.pi / 2 →
      ‖u_dir‖ = 1 → exp ((α₁ : ℂ) * I) = u_dir → exp ((α₂ : ℂ) * I) = u_dir →
      ∀ (w_a w_b : ℂ),
        2 * s₁ < ((w_a - y₁') * u_dir⁻¹).re → 2 * s₂ < ((w_a - y₂') * u_dir⁻¹).re →
        ‖w_a - y₀'‖ < (7 / 4) * R_min →
        2 * s₁ < ((w_b - y₁') * u_dir⁻¹).re → 2 * s₂ < ((w_b - y₂') * u_dir⁻¹).re →
        ‖w_b - y₀'‖ < (7 / 4) * R_min →
        Y y₂ 2 + hg₂.u_h (thinSlabHalfLog y₂' α₂ w_a) < Y y₁ 2 + hg₁.u_h (thinSlabHalfLog y₁' α₁ w_a) →
        Y y₂ 2 + hg₂.u_h (thinSlabHalfLog y₂' α₂ w_b) < Y y₁ 2 + hg₁.u_h (thinSlabHalfLog y₁' α₁ w_b) := by
    intro α₁ α₂ u_dir hα11 hα12 hα21 hα22 hu_norm hα1e hα2e w_a w_b hwa1 hwa2 hwaR hwb1 hwb2 hwbR hlt_a
    let U : Set ℂ :=
      {w : ℂ | 2 * s₁ < ((w - y₁') * u_dir⁻¹).re ∧ 2 * s₂ < ((w - y₂') * u_dir⁻¹).re ∧
        ‖w - y₀'‖ < (7 / 4) * R_min}
    have hU_open : IsOpen U := by
      have hc1 : Continuous (fun w : ℂ => ((w - y₁') * u_dir⁻¹).re) :=
        Complex.continuous_re.comp ((continuous_id.sub continuous_const).mul continuous_const)
      have hc2 : Continuous (fun w : ℂ => ((w - y₂') * u_dir⁻¹).re) :=
        Complex.continuous_re.comp ((continuous_id.sub continuous_const).mul continuous_const)
      have hc0 : Continuous (fun w : ℂ => ‖w - y₀'‖) := (continuous_id.sub continuous_const).norm
      exact (isOpen_lt continuous_const hc1).inter
        ((isOpen_lt continuous_const hc2).inter (isOpen_lt hc0 continuous_const))
    have hU_conv : Convex ℝ U := by
      intro x hx z hz a b ha hb hab
      have hmix_lt : ∀ {c₀ u v : ℝ}, c₀ < u → c₀ < v → c₀ < a * u + b * v := fun {c₀ u v} hu hv => by
        by_cases ha0 : a = 0
        · subst ha0; have hb1 : b = 1 := by linarith only [hab]
          rw [hb1]; linarith only [hv]
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have h1 : a * c₀ < a * u := mul_lt_mul_of_pos_left hu ha_pos
          have h2 : b * c₀ ≤ b * v := mul_le_mul_of_nonneg_left hv.le hb
          have hsum : a * c₀ + b * c₀ = c₀ := by linear_combination c₀ * hab
          linarith only [h1, h2, hsum]
      have hlin : ∀ z₀ : ℂ, ((a • x + b • z - z₀) * u_dir⁻¹).re =
          a * ((x - z₀) * u_dir⁻¹).re + b * ((z - z₀) * u_dir⁻¹).re := fun z₀ => by
        have hcomb : a • x + b • z - z₀ = (a : ℂ) * (x - z₀) + (b : ℂ) * (z - z₀) := by
          simp only [Complex.real_smul]
          have h1 : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
          linear_combination z₀ * h1
        rw [hcomb, add_mul, mul_assoc, mul_assoc, add_re, mul_re, mul_re]; simp
      have hball : a • x + b • z ∈ ball y₀' ((7 / 4) * R_min) :=
        convex_ball y₀' ((7 / 4) * R_min)
          (mem_ball.mpr (by simpa [dist_eq_norm] using hx.2.2))
          (mem_ball.mpr (by simpa [dist_eq_norm] using hz.2.2)) ha hb hab
      exact ⟨by rw [hlin y₁']; exact hmix_lt hx.1 hz.1, by rw [hlin y₂']; exact hmix_lt hx.2.1 hz.2.1,
        by simpa [mem_ball, dist_eq_norm] using hball⟩
    have hU_sub1 : U ⊆ thinSlabHalfAnnulus y₁' (2 * s₁) (R_loc₁ / (4 * c.C₂)) α₁ := by
      intro w hw
      have hinv : exp (-((α₁ : ℂ) * I)) = u_dir⁻¹ := by rw [Complex.exp_neg, hα1e]
      have hre : 2 * s₁ < ((w - y₁') * exp (-((α₁ : ℂ) * I))).re := by rw [hinv]; exact hw.1
      have hnorm : ‖w - y₁'‖ = ‖(w - y₁') * u_dir⁻¹‖ := by
        rw [norm_mul, norm_inv, hu_norm, inv_one, mul_one]
      have htri := norm_add_le (w - y₀') (y₀' - y₁')
      rw [sub_add_sub_cancel] at htri
      have hy1_sym : ‖y₀' - y₁'‖ = ‖y₁' - y₀'‖ := norm_sub_rev _ _
      exact ⟨by linarith only [hre, hs₁], by rw [hnorm]; exact lt_of_lt_of_le hw.1 (Complex.re_le_norm _),
        by linarith only [htri, hy1_sym, hw.2.2, hy₁, hRout₁, hRmin]⟩
    have hU_sub2 : U ⊆ thinSlabHalfAnnulus y₂' (2 * s₂) (R_loc₂ / (4 * c.C₂)) α₂ := by
      intro w hw
      have hinv : exp (-((α₂ : ℂ) * I)) = u_dir⁻¹ := by rw [Complex.exp_neg, hα2e]
      have hre : 2 * s₂ < ((w - y₂') * exp (-((α₂ : ℂ) * I))).re := by rw [hinv]; exact hw.2.1
      have hnorm : ‖w - y₂'‖ = ‖(w - y₂') * u_dir⁻¹‖ := by
        rw [norm_mul, norm_inv, hu_norm, inv_one, mul_one]
      have htri := norm_add_le (w - y₀') (y₀' - y₂')
      rw [sub_add_sub_cancel] at htri
      have hy2_sym : ‖y₀' - y₂'‖ = ‖y₂' - y₀'‖ := norm_sub_rev _ _
      exact ⟨by linarith only [hre, hs₂], by rw [hnorm]; exact lt_of_lt_of_le hw.2.1 (Complex.re_le_norm _),
        by linarith only [htri, hy2_sym, hw.2.2, hy₂, hRout₂, hRmin]⟩
    have hsh1 := thin_slab_horizontal_multigraph_sheet_on_halfplane hg₁.mg_h (by positivity) hα11 hα12
    have hsh2 := thin_slab_horizontal_multigraph_sheet_on_halfplane hg₂.mg_h (by positivity) hα21 hα22
    exact thin_slab_clopen_graph_lt d hU_open hU_conv.isPreconnected
      (hsh2.2.2.1.mono hU_sub2) (fun w hw => hsh2.2.2.2.1 w (hU_sub2 hw))
      (fun w hw => hsh2.2.2.2.2 w (hU_sub2 hw))
      (hsh1.2.2.1.mono hU_sub1) (fun w hw => hsh1.2.2.2.1 w (hU_sub1 hw))
      (fun w hw => hsh1.2.2.2.2 w (hU_sub1 hw))
      ⟨hwa1, hwa2, hwaR⟩ hlt_a w_b ⟨hwb1, hwb2, hwbR⟩
  -- Define the 4 circle points `q k = y₀' + R_min * u_k` and angles `β₁ k, β₂ k`.
  let u_dir : ℕ → ℂ := fun k => e_out * exp (((k : ℝ) * (Δθ / 3) : ℂ) * I)
  let β₁ : ℕ → ℝ := fun k => θ₁ - (3 - (k : ℝ)) * (Δθ / 3)
  let β₂ : ℕ → ℝ := fun k => θ₂ - (3 - (k : ℝ)) * (Δθ / 3)
  let q_pt : ℕ → ℂ := fun k => y₀' + (R_min : ℂ) * u_dir k
  have hu_norm : ∀ k, ‖u_dir k‖ = 1 := fun k => by
    dsimp [u_dir]; rw [norm_mul, he_out, one_mul, Complex.norm_exp]; simp
  have hβ_exp : ∀ k, exp ((β₁ k : ℂ) * I) = u_dir k ∧ exp ((β₂ k : ℂ) * I) = u_dir k := fun k => by
    have hce : exp (-((Δθ : ℂ) * I)) = e_out * e_p⁻¹ := by
      rw [Complex.exp_neg, hexp_Δ, mul_inv, inv_inv]; ring
    have h1 : ∀ θ : ℝ, exp ((θ : ℂ) * I) = e_p →
        exp (((θ - (3 - (k : ℝ)) * (Δθ / 3) : ℝ) : ℂ) * I) = u_dir k := fun θ hθ => by
      have hrew : ((θ - (3 - (k : ℝ)) * (Δθ / 3) : ℝ) : ℂ) * I =
          (θ : ℂ) * I + (-((Δθ : ℂ) * I)) + (((k : ℝ) * (Δθ / 3) : ℂ) * I) := by push_cast; ring
      rw [hrew, exp_add, exp_add, hθ, hce]
      have hep_ne : e_p ≠ 0 := by intro h0; rw [h0, norm_zero] at he_p; norm_num at he_p
      dsimp [u_dir]; field_simp [hep_ne]
    exact ⟨h1 θ₁ hθ₁_exp, h1 θ₂ hθ₂_exp⟩
  have hq_self : ∀ k, 2 * s₁ < ((q_pt k - y₁') * (u_dir k)⁻¹).re ∧
      2 * s₂ < ((q_pt k - y₂') * (u_dir k)⁻¹).re ∧ ‖q_pt k - y₀'‖ < (7 / 4) * R_min := by
    intro k
    have hu_ne : u_dir k ≠ 0 := by intro h0; have := hu_norm k; rw [h0, norm_zero] at this; norm_num at this
    have h1 : (q_pt k - y₁') * (u_dir k)⁻¹ = (R_min : ℂ) + (y₀' - y₁') * (u_dir k)⁻¹ := by
      dsimp [q_pt]; rw [show y₀' + (R_min : ℂ) * u_dir k - y₁' = (R_min : ℂ) * u_dir k + (y₀' - y₁') by ring,
        add_mul, mul_assoc, mul_inv_cancel₀ hu_ne, mul_one]
    have h2 : (q_pt k - y₂') * (u_dir k)⁻¹ = (R_min : ℂ) + (y₀' - y₂') * (u_dir k)⁻¹ := by
      dsimp [q_pt]; rw [show y₀' + (R_min : ℂ) * u_dir k - y₂' = (R_min : ℂ) * u_dir k + (y₀' - y₂') by ring,
        add_mul, mul_assoc, mul_inv_cancel₀ hu_ne, mul_one]
    have hb1 : |((y₀' - y₁') * (u_dir k)⁻¹).re| < R_min / 16 := by
      refine lt_of_le_of_lt (Complex.abs_re_le_norm _) ?_
      rw [norm_mul, norm_inv, hu_norm k, inv_one, mul_one, norm_sub_rev]; exact hy₁
    have hb2 : |((y₀' - y₂') * (u_dir k)⁻¹).re| < R_min / 16 := by
      refine lt_of_le_of_lt (Complex.abs_re_le_norm _) ?_
      rw [norm_mul, norm_inv, hu_norm k, inv_one, mul_one, norm_sub_rev]; exact hy₂
    have hqR : ‖q_pt k - y₀'‖ = R_min := by
      dsimp [q_pt]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hRmin.le, hu_norm k, mul_one]
    refine ⟨?_, ?_, by linarith only [hqR, hRmin]⟩
    · rw [h1, add_re, ofReal_re]; linarith only [(abs_lt.mp hb1).1, hs₁_R, hRmin]
    · rw [h2, add_re, ofReal_re]; linarith only [(abs_lt.mp hb2).1, hs₂_R, hRmin]
  have hq_next : ∀ k, 2 * s₁ < ((q_pt (k + 1) - y₁') * (u_dir k)⁻¹).re ∧
      2 * s₂ < ((q_pt (k + 1) - y₂') * (u_dir k)⁻¹).re := by
    intro k
    have hu_ne : u_dir k ≠ 0 := by intro h0; have := hu_norm k; rw [h0, norm_zero] at this; norm_num at this
    have hratio : u_dir (k + 1) * (u_dir k)⁻¹ = exp (((Δθ / 3 : ℝ) : ℂ) * I) := by
      dsimp [u_dir]
      have h1 : (((k + 1 : ℕ) : ℂ) * ((Δθ : ℂ) / 3) * I) =
          (((k : ℕ) : ℂ) * ((Δθ : ℂ) / 3) * I) + (((Δθ / 3 : ℝ) : ℂ) * I) := by push_cast; ring
      rw [h1, exp_add]
      have he0 : e_out ≠ 0 := by intro h0; rw [h0, norm_zero] at he_out; norm_num at he_out
      have hexp0 : exp (((k : ℕ) : ℂ) * ((Δθ : ℂ) / 3) * I) ≠ 0 := exp_ne_zero _
      field_simp [he0, hexp0]
    have hcos : (1 / 2 : ℝ) ≤ Real.cos (Δθ / 3) := by
      have habs : |Δθ / 3| ≤ Real.pi / 3 := by
        rw [abs_le]; constructor <;> linarith only [hΔ_lo, hΔ_hi]
      have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (Δθ / 3))
        (by linarith only [hpi]) habs
      rw [Real.cos_abs, Real.cos_pi_div_three] at h; exact h
    have hre_exp : (exp (((Δθ / 3 : ℝ) : ℂ) * I)).re = Real.cos (Δθ / 3) := by
      rw [exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.cos_ofReal_re, Complex.sin_ofReal_im]; ring
    have hcalc : ∀ z' : ℂ, ‖z' - y₀'‖ < R_min / 16 → ∀ s_ : ℝ, s_ < R_min / 32 →
        2 * s_ < ((q_pt (k + 1) - z') * (u_dir k)⁻¹).re := fun z' hz' s_ hs_ => by
      have h1 : (q_pt (k + 1) - z') * (u_dir k)⁻¹ =
          (R_min : ℂ) * exp (((Δθ / 3 : ℝ) : ℂ) * I) + (y₀' - z') * (u_dir k)⁻¹ := by
        dsimp [q_pt]
        rw [show y₀' + (R_min : ℂ) * u_dir (k + 1) - z' = (R_min : ℂ) * u_dir (k + 1) + (y₀' - z') by ring,
          add_mul, mul_assoc, hratio]
      have hb : |((y₀' - z') * (u_dir k)⁻¹).re| < R_min / 16 := by
        refine lt_of_le_of_lt (Complex.abs_re_le_norm _) ?_
        rw [norm_mul, norm_inv, hu_norm k, inv_one, mul_one, norm_sub_rev]; exact hz'
      rw [h1, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hre_exp]
      nlinarith only [hcos, (abs_lt.mp hb).1, hs_, hRmin]
    exact ⟨hcalc y₁' hy₁ s₁ hs₁_R, hcalc y₂' hy₂ s₂ hs₂_R⟩
  -- Step 0: from `w_out` to `q_pt 0` along `e_out = u_dir 0`.
  have hu0 : u_dir 0 = e_out := by simp [u_dir]
  have h0_lt : Y y₂ 2 + hg₂.u_h (thinSlabHalfLog y₂' (β₂ 0) (q_pt 0)) <
      Y y₁ 2 + hg₁.u_h (thinSlabHalfLog y₁' (β₁ 0) (q_pt 0)) := by
    have hba := hstep_ang 0 (by omega)
    have h0_w := hstart (β₁ 0) (β₂ 0) hba.1 hba.2.1 hba.2.2.1 hba.2.2.2
      (by rw [(hβ_exp 0).1, hu0]) (by rw [(hβ_exp 0).2, hu0])
    exact hstep_lt (β₁ 0) (β₂ 0) (u_dir 0) hba.1 hba.2.1 hba.2.2.1 hba.2.2.2 (hu_norm 0)
      (hβ_exp 0).1 (hβ_exp 0).2 w_out (q_pt 0) (by rwa [hu0]) (by rwa [hu0]) hw_out_R
      (hq_self 0).1 (hq_self 0).2.1 (hq_self 0).2.2 h0_w
  -- Inductive step `k → k + 1` for `k < 3`.
  have hcircle_step : ∀ k < 3,
      (Y y₂ 2 + hg₂.u_h (thinSlabHalfLog y₂' (β₂ k) (q_pt k)) <
       Y y₁ 2 + hg₁.u_h (thinSlabHalfLog y₁' (β₁ k) (q_pt k))) →
      (Y y₂ 2 + hg₂.u_h (thinSlabHalfLog y₂' (β₂ (k + 1)) (q_pt (k + 1))) <
       Y y₁ 2 + hg₁.u_h (thinSlabHalfLog y₁' (β₁ (k + 1)) (q_pt (k + 1)))) := by
    intro k hk hlt_k
    have hba := hstep_ang k (by omega)
    have hlt_mid := hstep_lt (β₁ k) (β₂ k) (u_dir k) hba.1 hba.2.1 hba.2.2.1 hba.2.2.2 (hu_norm k)
      (hβ_exp k).1 (hβ_exp k).2 (q_pt k) (q_pt (k + 1))
      (hq_self k).1 (hq_self k).2.1 (hq_self k).2.2
      (hq_next k).1 (hq_next k).2 (hq_self (k + 1)).2.2 hlt_k
    have hclose1 : |β₁ k - β₁ (k + 1)| ≤ Real.pi / 3 := by
      have hdiff : β₁ k - β₁ (k + 1) = -(Δθ / 3) := by dsimp [β₁]; push_cast; ring
      rw [hdiff, abs_neg, abs_le]; constructor <;> linarith only [hΔ_lo, hΔ_hi]
    have hclose2 : |β₂ k - β₂ (k + 1)| ≤ Real.pi / 3 := by
      have hdiff : β₂ k - β₂ (k + 1) = -(Δθ / 3) := by dsimp [β₂]; push_cast; ring
      rw [hdiff, abs_neg, abs_le]; constructor <;> linarith only [hΔ_lo, hΔ_hi]
    have hL1 := thin_slab_halfLog_eq_of_angle_close (y' := y₁') (w := q_pt (k + 1))
      (by rw [Complex.exp_neg, (hβ_exp k).1]; linarith only [(hq_next k).1, hs₁])
      (by rw [Complex.exp_neg, (hβ_exp (k + 1)).1]; linarith only [(hq_self (k + 1)).1, hs₁]) hclose1
    have hL2 := thin_slab_halfLog_eq_of_angle_close (y' := y₂') (w := q_pt (k + 1))
      (by rw [Complex.exp_neg, (hβ_exp k).2]; linarith only [(hq_next k).2, hs₂])
      (by rw [Complex.exp_neg, (hβ_exp (k + 1)).2]; linarith only [(hq_self (k + 1)).2, hs₂]) hclose2
    rwa [hL1, hL2] at hlt_mid
  have h3_lt := hcircle_step 2 (by omega) (hcircle_step 1 (by omega) (hcircle_step 0 (by omega) h0_lt))
  -- Final step: from `q_pt 3` to `p` along `u_dir 3 = e_p`.
  have hβ1_3 : β₁ 3 = θ₁ := by dsimp [β₁]; norm_num
  have hβ2_3 : β₂ 3 = θ₂ := by dsimp [β₂]; norm_num
  have hu3 : u_dir 3 = e_p := by
    dsimp [u_dir]
    have h1 : (3 : ℂ) * ((Δθ : ℂ) / 3) * I = (Δθ : ℂ) * I := by ring
    rw [h1, hexp_Δ]
    have he0 : e_out ≠ 0 := by intro h0; rw [h0, norm_zero] at he_out; norm_num at he_out
    field_simp [he0]
  have hp_in : 2 * s₁ < ((p - y₁') * e_p⁻¹).re ∧ 2 * s₂ < ((p - y₂') * e_p⁻¹).re ∧
      ‖p - y₀'‖ < (7 / 4) * R_min := by
    have hep_ne : e_p ≠ 0 := by intro h0; rw [h0, norm_zero] at he_p; norm_num at he_p
    have hcalc : ∀ z' : ℂ, ‖z' - y₀'‖ < R_min / 16 → ∀ s_ : ℝ, s_ < R_min / 32 →
        2 * s_ < ((p - z') * e_p⁻¹).re := fun z' hz' s_ hs_ => by
      have h1 : (p - z') * e_p⁻¹ = (‖p - y₀'‖ : ℂ) + (y₀' - z') * e_p⁻¹ := by
        calc (p - z') * e_p⁻¹ = ((p - y₀') + (y₀' - z')) * e_p⁻¹ := by ring
          _ = ((‖p - y₀'‖ : ℂ) * e_p + (y₀' - z')) * e_p⁻¹ :=
              congrArg (fun x : ℂ => (x + (y₀' - z')) * e_p⁻¹) hp_dir
          _ = (‖p - y₀'‖ : ℂ) + (y₀' - z') * e_p⁻¹ := by
            rw [add_mul, mul_assoc, mul_inv_cancel₀ hep_ne, mul_one]
      have hb : |((y₀' - z') * e_p⁻¹).re| < R_min / 16 := by
        refine lt_of_le_of_lt (Complex.abs_re_le_norm _) ?_
        rw [norm_mul, norm_inv, he_p, inv_one, mul_one, norm_sub_rev]; exact hz'
      rw [h1, add_re, ofReal_re]; linarith only [hp_low, (abs_lt.mp hb).1, hs_, hRmin]
    exact ⟨hcalc y₁' hy₁ s₁ hs₁_R, hcalc y₂' hy₂ s₂ hs₂_R, by linarith only [hp_high, hRmin]⟩
  have hba3 := hstep_ang 3 le_rfl
  rw [hβ1_3, hβ2_3] at h3_lt
  have hba3' : hg₁.α_h + Real.pi / 2 ≤ θ₁ ∧
      θ₁ ≤ hg₁.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - Real.pi / 2 ∧
      hg₂.α_h + Real.pi / 2 ≤ θ₂ ∧
      θ₂ ≤ hg₂.α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - Real.pi / 2 := by
    simpa [hβ1_3, hβ2_3] using hba3
  exact hstep_lt θ₁ θ₂ e_p hba3'.1 hba3'.2.1 hba3'.2.2.1 hba3'.2.2.2 he_p hθ₁_exp hθ₂_exp
    (q_pt 3) p (by rw [← hu3]; exact (hq_self 3).1) (by rw [← hu3]; exact (hq_self 3).2.1)
    (hq_self 3).2.2 hp_in.1 hp_in.2.1 hp_in.2.2 h3_lt

/-! ## Refined Node C6 (with exact Alt (1) / Alt (2) geometric dichotomy) -/

/-- Refined Lemma III.1.2 returning the exact dichotomy needed for unconditional `(III.1.4)`
ordering in both Alt (1) and Alt (2). -/
theorem thin_slab_lemma_III12_refined {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    (c : ThinSlabPart3Constants) (d : ThinSlabVerticalDisk M Y V r β)
    {y : M} {s R_loc : ℝ}
    (pair : ThinSlabPairIII11 d c.C₁ c.R₁ y s)
    (hR : 0 < R_loc) (hinside : dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r)
    (hscale : 4 * c.C₄ * c.C₂ * s < R_loc)
    (g : ThinSlabPairGraph d y s R_loc part3N c.ε c.C₂ c.C₃)
    (oh : ThinSlabOtherHalfData d g) :
    ∃ (y1 : M) (s1 : ℝ),
      ThinSlabPairIII11 d c.C₁ c.R₁ y1 s1 ∧
      y1 ∈ oh.SigmaMinus ∧
      y1 ∈ thinSlabExtrinsicBallComponent Y V y (c.C₄ * s) ∧
      thinSlabIntrinsicClosedBall d y1 (c.R₁ * s1) ⊆
        oh.SigmaMinus \ (oh.E ∪ thinSlabExtrinsicBallComponent Y V y (4 * s)) ∧
      dist (coordinateToEuclidean (Y y1)) (coordinateToEuclidean (Y y)) < c.C₄ * s ∧
      s1 < c.C₄ * s ∧
      ((4 * s < dist (coordinateToEuclidean (Y y1)) (coordinateToEuclidean (Y y)) ∧
          128 * s1 ≤ dist (coordinateToEuclidean (Y y1)) (coordinateToEuclidean (Y y))) ∨
        (dist (coordinateToEuclidean (Y y1)) (coordinateToEuclidean (Y y)) ≤ 4 * s ∧
          32 * s1 ≤ s ∧ y1 ∉ thinSlabExtrinsicBallComponent Y V y (8 * s))) := by
  have hs : 0 < s := pair.s_pos
  have hC₁ : 1 ≤ c.C₁ := c.hC₁
  have hC₂ : 8 ≤ c.C₂ := c.hC₂
  have hR₁ : 8 ≤ c.R₁ := c.hR₁
  have hC₄ : 32 ≤ c.C₄ := c.hC₄
  have hN1 : 1 ≤ part3N := le_trans (by norm_num) part3N_ge_30
  have hκ_cont : Continuous (surfaceCurvatureScale Y) :=
    surfaceCurvatureScale_continuous d.regular d.minimal
  have hC₂s_pos : 0 < c.C₂ * s := by nlinarith only [hC₂, hs]
  have hC₄s_pos : 0 < c.C₄ * s := by nlinarith only [hC₄, hs]
  have h4C₂s : 4 * c.C₂ * s < R_loc := by
    have h1 : 4 * (c.C₂ * s) ≤ 4 * c.C₄ * (c.C₂ * s) := by nlinarith only [hC₄, hC₂s_pos]
    linarith only [h1, hscale]
  have h4C₄C₂s_eq : 4 * c.C₄ * c.C₂ * s = 4 * c.C₂ * (c.C₄ * s) := by ring
  have hC₄s_lt_R4C₂ : c.C₄ * s < R_loc / (4 * c.C₂) := by
    rw [lt_div_iff₀ (by linarith only [hC₂])]; linarith only [hscale, h4C₄C₂s_eq]
  have hpstar := c.pStar_C₄ M Y V r β d y s R_loc pair hR hinside hscale g oh
  rcases hpstar with ⟨z, hz_sm, hz_comp, hz_far, hz_curv⟩ |
      ⟨z, hz_sm, hz_comp, hz_near, hz_not8, hz_ball, hz_curv⟩
  · -- Alt (1): `8 * s < dist (X z) (X y)`.
    have hzV : z ∈ V := (connectedComponentIn_subset _ _ hz_comp).1
    have hz_dist_lt : dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) <
        c.C₄ * s / 2 := mem_ball.mp (connectedComponentIn_subset _ _ hz_comp).2
    have hR_lt_8C₂ : dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) <
        R_loc / (8 * c.C₂) := by
      have h1 : R_loc / (4 * c.C₂) / 2 = R_loc / (8 * c.C₂) := by ring
      linarith only [hz_dist_lt, hC₄s_lt_R4C₂, h1]
    have hR_lt_5C₂ : dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) <
        R_loc / (5 * c.C₂) := by
      have h1 : R_loc / (8 * c.C₂) ≤ R_loc / (5 * c.C₂) :=
        div_le_div_of_nonneg_left hR.le (by linarith only [hC₂]) (by linarith only [hC₂])
      linarith only [hR_lt_8C₂, h1]
    have hR_lt_4C₂ : dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) <
        R_loc / (4 * c.C₂) := by linarith only [hz_dist_lt, hC₄s_lt_R4C₂, hC₄s_pos]
    have hz_not_Ehat : z ∉ oh.Ehat := by
      intro hEhat
      have hbd := thin_slab_Ehat_curvature_bound g oh hN1 hs (by linarith only [hC₂]) h4C₂s
        c.hε_pos.le c.hε_le_1000 (c.hε_height_budget.trans (by norm_num)) hEhat
        (by linarith only [hz_far, hs]) hR_lt_5C₂
      have h25 : (25 : ℝ) / 1000 < 32 * c.R₁ * c.C₁ := by nlinarith only [hR₁, hC₁]
      linarith only [hz_curv, hbd, h25]
    have hball_sm : thinSlabIntrinsicClosedBall d z
        (dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) / 2) ⊆ oh.SigmaMinus :=
      oh.intrinsic_ball_in_SigmaMinus z hz_sm hz_not_Ehat (by linarith only [hz_far, hs])
        (by
          have hpos : 0 < R_loc / c.C₂ := div_pos hR (by linarith only [hC₂])
          have ha : R_loc / (8 * c.C₂) * 3 / 2 = (3 / 16) * (R_loc / c.C₂) := by ring
          have hb : R_loc / (5 * c.C₂) = (1 / 5) * (R_loc / c.C₂) := by ring
          linarith only [hR_lt_8C₂, hpos, ha, hb])
    set R_pick : ℝ := dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) / 4 with hR_pick_def
    have hR_pick_pos : 0 < R_pick := by rw [hR_pick_def]; linarith only [hz_far, hs]
    have h2R_eq : 2 * R_pick = dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) / 2 := by
      rw [hR_pick_def]; ring
    have hz_in : dist (coordinateToEuclidean (Y z)) 0 + 2 * R_pick < 2 * r := by
      have htri := dist_triangle (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) 0
      rw [h2R_eq]
      have h2 : R_loc / (4 * c.C₂) ≤ R_loc / 32 :=
        div_le_div_of_nonneg_left hR.le (by norm_num) (by linarith only [hC₂])
      linarith only [htri, hinside, hR_lt_4C₂, h2, hR]
    have hκz_pos : 0 < surfaceCurvatureScale Y z := by
      have hpos : 0 < 32 * c.R₁ * c.C₁ := by nlinarith only [hR₁, hC₁]
      have hd_pos : 0 < dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) := by
        linarith only [hz_far, hs]
      nlinarith only [hz_curv, hpos, hd_pos]
    obtain ⟨y1, ρ, hy1V, hρ_pos, hρ_le, hsub_open, hscale_pick, hκy_pos, hbound⟩ :=
      thin_slab_intrinsic_point_selection d hzV hR_pick_pos hz_in hκ_cont hκz_pos
    set s1 : ℝ := c.C₁ / surfaceCurvatureScale Y y1
    have hs1_pos : 0 < s1 := div_pos (by linarith only [hC₁]) hκy_pos
    have hκy_eq : surfaceCurvatureScale Y y1 = c.C₁ / s1 := by dsimp [s1]; field_simp [hκy_pos.ne']
    have h8R₁s_le_ρ : 8 * c.R₁ * s1 ≤ ρ := by
      have h1 : 8 * c.R₁ * c.C₁ ≤ ρ * (c.C₁ / s1) := by
        rw [← hκy_eq]
        have h4R : dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) = 4 * R_pick := by
          rw [hR_pick_def]; ring
        rw [h4R] at hz_curv; linarith only [hz_curv, hscale_pick]
      have h2 : (8 * c.R₁ * s1) * c.C₁ ≤ ρ * c.C₁ := by
        have hm := mul_le_mul_of_nonneg_right h1 hs1_pos.le
        have heq : ρ * (c.C₁ / s1) * s1 = ρ * c.C₁ := by field_simp [hs1_pos.ne']
        have heq2 : 8 * c.R₁ * c.C₁ * s1 = (8 * c.R₁ * s1) * c.C₁ := by ring
        linarith only [hm, heq, heq2]
      exact le_of_mul_le_mul_right h2 (by linarith only [hC₁])
    have hR₁s_le_ρ : c.R₁ * s1 ≤ ρ := by nlinarith only [h8R₁s_le_ρ, hR₁, hs1_pos]
    have hpair1 : ThinSlabPairIII11 d c.C₁ c.R₁ y1 s1 :=
      ⟨hy1V, hs1_pos, hκy_eq, fun q hq => hbound q (hq.trans (ENNReal.ofReal_le_ofReal hR₁s_le_ρ))⟩
    have hball_sub_open : thinSlabIntrinsicClosedBall d y1 (c.R₁ * s1) ⊆
        thinSlabIntrinsicOpenBall d z (2 * R_pick) :=
      fun q hq => hsub_open (hq.trans (ENNReal.ofReal_le_ofReal hR₁s_le_ρ))
    have hy1_open : y1 ∈ thinSlabIntrinsicOpenBall d z (2 * R_pick) :=
      hball_sub_open (by show thinSlabIntrinsicEDist d y1 y1 ≤ _; rw [thinSlabIntrinsicEDist_self]; exact zero_le)
    have hball_sub_all : thinSlabIntrinsicClosedBall d y1 (c.R₁ * s1) ⊆
        oh.SigmaMinus \ (oh.E ∪ thinSlabExtrinsicBallComponent Y V y (4 * s)) := by
      intro q hq
      have hq_open : thinSlabIntrinsicEDist d z q < ENNReal.ofReal (2 * R_pick) := hball_sub_open hq
      have hq_sm : q ∈ oh.SigmaMinus := hball_sm (by rw [← h2R_eq]; exact hq_open.le)
      refine ⟨hq_sm, ?_⟩
      rintro (hqE | hq4)
      · exact oh.disjoint_E_SigmaMinus.le_bot ⟨hqE, hq_sm⟩
      · have hq_d4 : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < 4 * s :=
          mem_ball.mp (connectedComponentIn_subset _ _ hq4).2
        have hq_dz : dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y q)) ≤ 2 * R_pick :=
          dist_le_of_thinSlabIntrinsicEDist_le d (by positivity) hq_open.le
        have htri := dist_triangle (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y q))
          (coordinateToEuclidean (Y y))
        rw [h2R_eq] at hq_dz; linarith only [htri, hq_d4, hq_dz, hz_far]
    have hy1_sm : y1 ∈ oh.SigmaMinus :=
      (hball_sub_all (by show thinSlabIntrinsicEDist d y1 y1 ≤ _; rw [thinSlabIntrinsicEDist_self]; exact zero_le)).1
    have hy1_comp_z : y1 ∈ thinSlabExtrinsicBallComponent Y V z (2 * R_pick) :=
      mem_extrinsicBallComponent_of_intrinsicEDist_lt d hzV (by positivity) hz_in hy1_open
    have hy1_comp_y : y1 ∈ thinSlabExtrinsicBallComponent Y V y (c.C₄ * s) := by
      have hsub_ball : V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y z)) (2 * R_pick) ⊆
          V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (c.C₄ * s) := by
        intro q ⟨hqV, hqb⟩
        refine ⟨hqV, mem_ball.mpr ?_⟩
        change dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < c.C₄ * s
        have htri := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y z))
          (coordinateToEuclidean (Y y))
        have hqb' : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y z)) < 2 * R_pick :=
          mem_ball.mp hqb
        rw [h2R_eq] at hqb'; linarith only [htri, hqb', hz_dist_lt, hC₄s_pos]
      have hsub2 : V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (c.C₄ * s / 2) ⊆
          V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (c.C₄ * s) :=
        fun q ⟨hqV, hqb⟩ => ⟨hqV, ball_subset_ball (by linarith only [hC₄s_pos]) hqb⟩
      have hz_in_comp : z ∈ thinSlabExtrinsicBallComponent Y V y (c.C₄ * s) :=
        connectedComponentIn_mono y hsub2 hz_comp
      have hz_self : z ∈ thinSlabExtrinsicBallComponent Y V z (2 * R_pick) :=
        mem_connectedComponentIn ⟨hzV, mem_ball_self (by positivity)⟩
      change y1 ∈ connectedComponentIn
        (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (c.C₄ * s)) y
      rw [connectedComponentIn_eq hz_in_comp]
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hz_self
        ((connectedComponentIn_subset _ _).trans hsub_ball) hy1_comp_z
    have hy1_dist : dist (coordinateToEuclidean (Y y1)) (coordinateToEuclidean (Y y)) < c.C₄ * s :=
      mem_ball.mp (connectedComponentIn_subset _ _ hy1_comp_y).2
    have hy1_ge_2R : 2 * R_pick ≤ dist (coordinateToEuclidean (Y y1)) (coordinateToEuclidean (Y y)) := by
      have hdz : dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y1)) ≤ 2 * R_pick :=
        dist_le_of_thinSlabIntrinsicEDist_le d (by positivity) hy1_open.le
      have htri := dist_triangle (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y1))
        (coordinateToEuclidean (Y y))
      rw [h2R_eq] at hdz ⊢; linarith only [htri, hdz]
    have hy1_far : 4 * s < dist (coordinateToEuclidean (Y y1)) (coordinateToEuclidean (Y y)) := by
      rw [h2R_eq] at hy1_ge_2R; linarith only [hy1_ge_2R, hz_far]
    have h128s1 : 128 * s1 ≤ dist (coordinateToEuclidean (Y y1)) (coordinateToEuclidean (Y y)) := by
      have h1 : 64 * s1 ≤ 8 * c.R₁ * s1 := by nlinarith only [hR₁, hs1_pos]
      linarith only [h1, h8R₁s_le_ρ, hρ_le, hy1_ge_2R]
    have hs1_lt : s1 < c.C₄ * s := by
      have h1 : c.R₁ * s1 ≤ R_pick := hR₁s_le_ρ.trans hρ_le
      have h2 : R_pick < c.C₄ * s / 8 := by rw [hR_pick_def]; linarith only [hz_dist_lt]
      have h3 : s1 < c.R₁ * s1 := by nlinarith only [hR₁, hs1_pos]
      linarith only [h1, h2, h3, hC₄s_pos]
    exact ⟨y1, s1, hpair1, hy1_sm, hy1_comp_y, hball_sub_all, hy1_dist, hs1_lt, Or.inl ⟨hy1_far, h128s1⟩⟩
  · -- Alt (2): `dist (X z) (X y) ≤ 8 * s`, `z ∉ Σ_{y, 8 * s}`.
    have hzV : z ∈ V := (connectedComponentIn_subset _ _ hz_comp).1
    have hz_in : dist (coordinateToEuclidean (Y z)) 0 + 2 * s < 2 * r := by
      have htri := dist_triangle (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) 0
      have h2 : 10 * s ≤ 4 * c.C₂ * s := by nlinarith only [hC₂, hs]
      linarith only [htri, hz_near, hinside, h2, h4C₂s]
    have hκz_pos : 0 < surfaceCurvatureScale Y z := by
      have hpos : 0 < 32 * c.R₁ * c.C₁ := by nlinarith only [hR₁, hC₁]
      nlinarith only [hz_curv, hpos, hs]
    obtain ⟨y1, ρ, hy1V, hρ_pos, hρ_le, hsub_open, hscale_pick, hκy_pos, hbound⟩ :=
      thin_slab_intrinsic_point_selection d hzV hs hz_in hκ_cont hκz_pos
    set s1 : ℝ := c.C₁ / surfaceCurvatureScale Y y1
    have hs1_pos : 0 < s1 := div_pos (by linarith only [hC₁]) hκy_pos
    have hκy_eq : surfaceCurvatureScale Y y1 = c.C₁ / s1 := by dsimp [s1]; field_simp [hκy_pos.ne']
    have h4R₁s_le_ρ : 4 * c.R₁ * s1 ≤ ρ := by
      have h1 : 4 * c.R₁ * c.C₁ ≤ ρ * (c.C₁ / s1) := by
        rw [← hκy_eq]; linarith only [hz_curv, hscale_pick]
      have h2 : (4 * c.R₁ * s1) * c.C₁ ≤ ρ * c.C₁ := by
        have hm := mul_le_mul_of_nonneg_right h1 hs1_pos.le
        have heq : ρ * (c.C₁ / s1) * s1 = ρ * c.C₁ := by field_simp [hs1_pos.ne']
        have heq2 : 4 * c.R₁ * c.C₁ * s1 = (4 * c.R₁ * s1) * c.C₁ := by ring
        linarith only [hm, heq, heq2]
      exact le_of_mul_le_mul_right h2 (by linarith only [hC₁])
    have hR₁s_le_ρ : c.R₁ * s1 ≤ ρ := by nlinarith only [h4R₁s_le_ρ, hR₁, hs1_pos]
    have hpair1 : ThinSlabPairIII11 d c.C₁ c.R₁ y1 s1 :=
      ⟨hy1V, hs1_pos, hκy_eq, fun q hq => hbound q (hq.trans (ENNReal.ofReal_le_ofReal hR₁s_le_ρ))⟩
    have hball_sub_open : thinSlabIntrinsicClosedBall d y1 (c.R₁ * s1) ⊆
        thinSlabIntrinsicOpenBall d z (2 * s) :=
      fun q hq => hsub_open (hq.trans (ENNReal.ofReal_le_ofReal hR₁s_le_ρ))
    have hball_sub_all : thinSlabIntrinsicClosedBall d y1 (c.R₁ * s1) ⊆
        oh.SigmaMinus \ (oh.E ∪ thinSlabExtrinsicBallComponent Y V y (4 * s)) :=
      fun q hq => hz_ball (le_of_lt (show thinSlabIntrinsicEDist d z q < ENNReal.ofReal (2 * s) from
        hball_sub_open hq))
    have hy1_open : y1 ∈ thinSlabIntrinsicOpenBall d z (2 * s) :=
      hball_sub_open (by show thinSlabIntrinsicEDist d y1 y1 ≤ _; rw [thinSlabIntrinsicEDist_self]; exact zero_le)
    have hy1_sm : y1 ∈ oh.SigmaMinus :=
      (hball_sub_all (by show thinSlabIntrinsicEDist d y1 y1 ≤ _; rw [thinSlabIntrinsicEDist_self]; exact zero_le)).1
    have hy1_comp_z : y1 ∈ thinSlabExtrinsicBallComponent Y V z (2 * s) :=
      mem_extrinsicBallComponent_of_intrinsicEDist_lt d hzV (by positivity) hz_in hy1_open
    have hy1_comp_y : y1 ∈ thinSlabExtrinsicBallComponent Y V y (c.C₄ * s) := by
      have hsub_ball : V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y z)) (2 * s) ⊆
          V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (c.C₄ * s) := by
        intro q ⟨hqV, hqb⟩
        refine ⟨hqV, mem_ball.mpr ?_⟩
        change dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < c.C₄ * s
        have htri := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y z))
          (coordinateToEuclidean (Y y))
        have hqb' : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y z)) < 2 * s :=
          mem_ball.mp hqb
        nlinarith only [htri, hqb', hz_near, hC₄, hs]
      have hsub2 : V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (c.C₄ * s / 2) ⊆
          V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (c.C₄ * s) :=
        fun q ⟨hqV, hqb⟩ => ⟨hqV, ball_subset_ball (by linarith only [hC₄s_pos]) hqb⟩
      have hz_in_comp : z ∈ thinSlabExtrinsicBallComponent Y V y (c.C₄ * s) :=
        connectedComponentIn_mono y hsub2 hz_comp
      have hz_self : z ∈ thinSlabExtrinsicBallComponent Y V z (2 * s) :=
        mem_connectedComponentIn ⟨hzV, mem_ball_self (by positivity)⟩
      change y1 ∈ connectedComponentIn
        (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (c.C₄ * s)) y
      rw [connectedComponentIn_eq hz_in_comp]
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hz_self
        ((connectedComponentIn_subset _ _).trans hsub_ball) hy1_comp_z
    have hy1_dist : dist (coordinateToEuclidean (Y y1)) (coordinateToEuclidean (Y y)) < c.C₄ * s :=
      mem_ball.mp (connectedComponentIn_subset _ _ hy1_comp_y).2
    have h32s1 : 32 * s1 ≤ s := by
      have h1 : 32 * s1 ≤ 4 * c.R₁ * s1 := by nlinarith only [hR₁, hs1_pos]
      linarith only [h1, h4R₁s_le_ρ, hρ_le]
    have hs1_lt : s1 < c.C₄ * s := by nlinarith only [h32s1, hC₄, hs, hs1_pos]
    refine ⟨y1, s1, hpair1, hy1_sm, hy1_comp_y, hball_sub_all, hy1_dist, hs1_lt, ?_⟩
    by_cases hfar : 4 * s < dist (coordinateToEuclidean (Y y1)) (coordinateToEuclidean (Y y))
    · exact Or.inl ⟨hfar, by linarith only [h32s1, hfar]⟩
    · push Not at hfar
      refine Or.inr ⟨hfar, h32s1, ?_⟩
      intro hy1_in8
      have hdz : dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y1)) ≤ 2 * s :=
        dist_le_of_thinSlabIntrinsicEDist_le d (by positivity) hy1_open.le
      have hsub8 : V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y z)) (2 * s) ⊆
          V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (8 * s) := by
        intro q ⟨hqV, hqb⟩
        refine ⟨hqV, mem_ball.mpr ?_⟩
        change dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < 8 * s
        have hqb' : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y z)) < 2 * s :=
          mem_ball.mp hqb
        have ht1 := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y z))
          (coordinateToEuclidean (Y y))
        have ht2 := dist_triangle (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y1))
          (coordinateToEuclidean (Y y))
        linarith only [ht1, ht2, hqb', hdz, hfar]
      have hz_self : z ∈ thinSlabExtrinsicBallComponent Y V z (2 * s) :=
        mem_connectedComponentIn ⟨hzV, mem_ball_self (by positivity)⟩
      have hcomp_eq : thinSlabExtrinsicBallComponent Y V y (8 * s) =
          connectedComponentIn (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (8 * s)) y1 :=
        connectedComponentIn_eq hy1_in8
      apply hz_not8
      rw [hcomp_eq]
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hy1_comp_z
        ((connectedComponentIn_subset _ _).trans hsub8) hz_self

/-! ## Unconditional single-step ordering `g₂ < g₁` (both Alt (1) and Alt (2)) -/

/-- Helper: every point of `g.Ψ` on `s / 4 < exp w.re ≤ R_in` stays close to `g.Ψ w₀` in height:
`|g.u w| ≤ (7 / 4) * s + (1 / 50) * R_in`. -/
theorem ThinSlabPairGraph.height_near_center_bound {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β} {y : M} {s R_loc ε C₂ C₃ : ℝ}
    (g : ThinSlabPairGraph d y s R_loc part3N ε C₂ C₃)
    (hs : 0 < s) (hC₂ : 0 < C₂) (hscale : 4 * C₂ * s < R_loc)
    (hε0 : 0 < ε) (hε_le : ε ≤ part3Eps)
    {w : ℂ} (hw : w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α part3N)
    {R_in : ℝ} (hRin_ge : s ≤ R_in) (hw_re : Real.exp w.re ≤ R_in) :
    |g.u w| ≤ (7 / 4) * s + (1 / 50) * R_in := by
  have hε : ε ≤ 1 / 1000 := hε_le.trans part3Eps_le_1000
  have hε_hb : 2 * Real.pi * (part3N : ℝ) * ε ≤ 1 / 100 :=
    (mul_le_mul_of_nonneg_left hε_le (by positivity)).trans part3Eps_height_budget
  obtain ⟨θ₀, hθ₁, hθ₂, hdist⟩ := g.near_center
  set w₀ : ℂ := (Real.log s : ℂ) + (θ₀ : ℂ) * I
  have hw₀ : w₀ ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α part3N := by
    refine ⟨by simp [w₀]; exact Real.log_lt_log (by positivity) (by linarith only [hs]),
      by simp [w₀]; apply Real.log_lt_log hs; rw [lt_div_iff₀ (by positivity)]; nlinarith only [hscale, hC₂, hs],
      by simpa [w₀] using hθ₁, by simpa [w₀] using hθ₂⟩
  have hdist_ext : dist (coordinateToEuclidean (Y (g.Ψ w₀))) (coordinateToEuclidean (Y y)) ≤ 2 * s := by
    rw [dist_comm]; exact dist_le_of_thinSlabIntrinsicEDist_le d (by positivity) hdist
  have hu0 : |g.u w₀| ≤ (7 / 4) * s := by
    have hnorm_eq : ‖coordinateToEuclidean (g.T (Y (g.Ψ w₀) - Y y))‖ =
        dist (coordinateToEuclidean (Y (g.Ψ w₀))) (coordinateToEuclidean (Y y)) := by
      rw [orthogonal_coord_norm_eq g.mg.orthogonal, dist_eq_norm, ← map_sub]
    have hexp_sq : (exp w₀).re ^ 2 + (exp w₀).im ^ 2 = s ^ 2 := by
      have hnorm : ‖exp w₀‖ = s := by rw [Complex.norm_exp]; simp [w₀, Real.exp_log hs]
      have hnsq : ‖exp w₀‖ ^ 2 = (exp w₀).re ^ 2 + (exp w₀).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [← hnsq, hnorm]
    have hinner : ‖coordinateToEuclidean (g.T (Y (g.Ψ w₀) - Y y))‖ ^ 2 =
        (exp w₀).re ^ 2 + (exp w₀).im ^ 2 + |g.u w₀| ^ 2 := by
      rw [g.mg.graph w₀ hw₀, ← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply,
        EuclideanSpace.inner_toLp_toLp, star_trivial, sq_abs]
      simp only [dotProduct, Fin.sum_univ_three, logarithmicGraph, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    have hdn : ‖coordinateToEuclidean (g.T (Y (g.Ψ w₀) - Y y))‖ ^ 2 ≤ (2 * s) ^ 2 := by
      rw [hnorm_eq]
      nlinarith only [hdist_ext, dist_nonneg (x := coordinateToEuclidean (Y (g.Ψ w₀)))
        (y := coordinateToEuclidean (Y y))]
    have hsq : |g.u w₀| ^ 2 ≤ ((7 / 4) * s) ^ 2 := by nlinarith only [hinner, hexp_sq, hdn, hs]
    exact le_of_sq_le_sq hsq (by positivity)
  set w_m : ℂ := (Real.log s : ℂ) + (w.im : ℂ) * I
  have hwm : w_m ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α part3N :=
    ⟨by simpa [w_m, w₀] using hw₀.1, by simpa [w_m, w₀] using hw₀.2.1,
      by simpa [w_m] using hw.2.2.1, by simpa [w_m] using hw.2.2.2⟩
  -- Angular step from `w₀` to `w_m` at `Re = log s`.
  have hang : |g.u w_m - g.u w₀| ≤ (1 / 100) * s := by
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
        (Real.log s : ℂ) + ((θ₀ + t * (w.im - θ₀) : ℝ) : ℂ) * I ∈
          almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α part3N := by
      intro t ht
      refine ⟨by simpa [w₀] using hw₀.1, by simpa [w₀] using hw₀.2.1, ?_, ?_⟩
      · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, mul_zero, zero_add, add_zero]
        by_cases hle : θ₀ ≤ w.im <;> nlinarith only [hθ₁, hw.2.2.1, ht.1, ht.2, hle]
      · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, mul_zero, zero_add, add_zero]
        by_cases hle : θ₀ ≤ w.im <;> nlinarith only [hθ₂, hw.2.2.2, ht.1, ht.2, hle]
    have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun τ : ℝ => g.u ((Real.log s : ℂ) + ((θ₀ + τ * (w.im - θ₀) : ℝ) : ℂ) * I))
          (fderiv ℝ g.u ((Real.log s : ℂ) + ((θ₀ + t * (w.im - θ₀) : ℝ) : ℂ) * I)
            (((w.im - θ₀ : ℝ) : ℂ) * I)) (Icc (0 : ℝ) 1) t := by
      intro t ht
      have hdu := (g.mg.smooth _ (hseg t ht)).differentiableAt (by simp)
      have hline : HasDerivAt (fun τ : ℝ => (Real.log s : ℂ) + ((θ₀ + τ * (w.im - θ₀) : ℝ) : ℂ) * I)
          (((w.im - θ₀ : ℝ) : ℂ) * I) t := by
        have h1 : HasDerivAt (fun τ : ℝ => θ₀ + τ * (w.im - θ₀)) (w.im - θ₀) t := by
          simpa using ((hasDerivAt_id t).mul_const (w.im - θ₀)).const_add θ₀
        simpa using (h1.ofReal_comp.mul_const I).const_add (Real.log s : ℂ)
      exact (hdu.hasFDerivAt.comp_hasDerivAt t hline).hasDerivWithinAt
    have hspeed : ∀ t ∈ Ico (0 : ℝ) 1,
        ‖fderiv ℝ g.u ((Real.log s : ℂ) + ((θ₀ + t * (w.im - θ₀) : ℝ) : ℂ) * I)
          (((w.im - θ₀ : ℝ) : ℂ) * I)‖ ≤ (1 / 100) * s := by
      intro t ht
      set zt := (Real.log s : ℂ) + ((θ₀ + t * (w.im - θ₀) : ℝ) : ℂ) * I
      have hg := g.mg.gradient zt (hseg t (Ico_subset_Icc_self ht))
      have hre : zt.re = Real.log s := by simp [zt]
      have hesq : Real.exp (2 * zt.re) = s ^ 2 := by
        rw [hre, show 2 * Real.log s = Real.log s + Real.log s by ring, Real.exp_add, Real.exp_log hs]
        ring
      rw [hesq] at hg
      have hsq : fderiv ℝ g.u zt I ^ 2 ≤ (ε * s) ^ 2 := by
        nlinarith only [hg, sq_nonneg (fderiv ℝ g.u zt 1)]
      have hI : |fderiv ℝ g.u zt I| ≤ ε * s :=
        abs_le_of_sq_le_sq hsq (mul_nonneg hε0.le hs.le)
      have hsm : fderiv ℝ g.u zt (((w.im - θ₀ : ℝ) : ℂ) * I) = (w.im - θ₀) * fderiv ℝ g.u zt I := by
        rw [show ((w.im - θ₀ : ℝ) : ℂ) * I = (w.im - θ₀) • I by simp [Complex.real_smul], map_smul, smul_eq_mul]
      rw [hsm, Real.norm_eq_abs, abs_mul]
      have hdiff : |w.im - θ₀| ≤ 2 * Real.pi * (part3N : ℝ) := by
        rw [abs_le]; constructor <;> linarith only [hθ₁, hθ₂, hw.2.2.1, hw.2.2.2]
      calc |w.im - θ₀| * |fderiv ℝ g.u zt I|
          ≤ (2 * Real.pi * (part3N : ℝ)) * (ε * s) :=
            mul_le_mul hdiff hI (abs_nonneg _) (by positivity)
        _ = (2 * Real.pi * (part3N : ℝ) * ε) * s := by ring
        _ ≤ (1 / 100) * s := mul_le_mul_of_nonneg_right hε_hb hs.le
    have hlip := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hspeed 1 ⟨zero_le_one, le_rfl⟩
    simpa [w_m, w₀, Real.norm_eq_abs] using hlip
  -- Radial step from `w_m` (`Re = log s`) to `w` (`Re ≤ log R_in`).
  have hrad : |g.u w - g.u w_m| ≤ (1 / 100) * R_in := by
    have hRin_pos : 0 < R_in := lt_of_lt_of_le hs hRin_ge
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
        ((Real.log s + t * (w.re - Real.log s) : ℝ) : ℂ) + (w.im : ℂ) * I ∈
          almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α part3N := by
      intro t ht
      refine ⟨?_, ?_, by simpa using hw.2.2.1, by simpa using hw.2.2.2⟩
      · simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero, add_zero]
        have h1 : Real.log (s / 4) < Real.log s := Real.log_lt_log (by positivity) (by linarith only [hs])
        by_cases hle : Real.log s ≤ w.re <;> nlinarith only [h1, hw.1, ht.1, ht.2, hle]
      · simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero, add_zero]
        have h1 : Real.log s < Real.log (R_loc / (2 * C₂)) := by simpa [w₀] using hw₀.2.1
        by_cases hle : Real.log s ≤ w.re <;> nlinarith only [h1, hw.2.1, ht.1, ht.2, hle]
    have hdu_at : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun τ : ℝ => g.u (((Real.log s + τ * (w.re - Real.log s) : ℝ) : ℂ) + (w.im : ℂ) * I))
          (fderiv ℝ g.u (((Real.log s + t * (w.re - Real.log s) : ℝ) : ℂ) + (w.im : ℂ) * I)
            ((w.re - Real.log s : ℝ) : ℂ)) t := by
      intro t ht
      have hdu := (g.mg.smooth _ (hseg t ht)).differentiableAt (by simp)
      have hline : HasDerivAt (fun τ : ℝ => ((Real.log s + τ * (w.re - Real.log s) : ℝ) : ℂ) + (w.im : ℂ) * I)
          ((w.re - Real.log s : ℝ) : ℂ) t := by
        have h1 : HasDerivAt (fun τ : ℝ => Real.log s + τ * (w.re - Real.log s)) (w.re - Real.log s) t := by
          simpa using ((hasDerivAt_id t).mul_const (w.re - Real.log s)).const_add (Real.log s)
        simpa using h1.ofReal_comp.add_const ((w.im : ℂ) * I)
      exact hdu.hasFDerivAt.comp_hasDerivAt t hline
    have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun τ : ℝ => g.u (((Real.log s + τ * (w.re - Real.log s) : ℝ) : ℂ) + (w.im : ℂ) * I))
          (fderiv ℝ g.u (((Real.log s + t * (w.re - Real.log s) : ℝ) : ℂ) + (w.im : ℂ) * I)
            ((w.re - Real.log s : ℝ) : ℂ)) (Icc (0 : ℝ) 1) t :=
      fun t ht => (hdu_at t ht).hasDerivWithinAt
    -- Directly bound `|g.u w - g.u w_m| ≤ (1 / 100) * R_in` in both radial directions.
    let G : ℝ → ℝ := fun τ => ε * Real.exp (Real.log s + τ * (w.re - Real.log s))
    have hG_at : ∀ t : ℝ,
        HasDerivAt G (ε * (w.re - Real.log s) * Real.exp (Real.log s + t * (w.re - Real.log s))) t := by
      intro t
      have hl : HasDerivAt (fun τ => Real.log s + τ * (w.re - Real.log s)) (w.re - Real.log s) t := by
        simpa using ((hasDerivAt_id t).mul_const (w.re - Real.log s)).const_add (Real.log s)
      convert (hl.exp.const_mul ε) using 1; ring
    by_cases hcase : Real.log s ≤ w.re
    · have hmono_p : MonotoneOn (fun τ => G τ + g.u (((Real.log s + τ * (w.re - Real.log s) : ℝ) : ℂ) + (w.im : ℂ) * I)) (Icc 0 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        · exact (Continuous.continuousOn (by fun_prop)).add (fun t ht => (hderiv t ht).continuousWithinAt)
        · intro t ht
          exact ((hG_at t).add (hdu_at t (interior_subset ht))).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' := interior_subset ht
          have hder : deriv (fun τ => G τ + g.u (((Real.log s + τ * (w.re - Real.log s) : ℝ) : ℂ) + (w.im : ℂ) * I)) t =
              ε * (w.re - Real.log s) * Real.exp (Real.log s + t * (w.re - Real.log s)) +
                fderiv ℝ g.u (((Real.log s + t * (w.re - Real.log s) : ℝ) : ℂ) + (w.im : ℂ) * I)
                  ((w.re - Real.log s : ℝ) : ℂ) := ((hG_at t).add (hdu_at t ht')).deriv
          rw [hder]
          set zt := ((Real.log s + t * (w.re - Real.log s) : ℝ) : ℂ) + (w.im : ℂ) * I
          have hg := g.mg.gradient zt (hseg t ht')
          have hre : zt.re = Real.log s + t * (w.re - Real.log s) := by simp [zt]
          have hesq : Real.exp (2 * zt.re) =
              Real.exp (Real.log s + t * (w.re - Real.log s)) ^ 2 := by
            rw [hre, sq, ← Real.exp_add]; congr 1; ring
          rw [hesq] at hg
          have hsq : fderiv ℝ g.u zt 1 ^ 2 ≤ (ε * Real.exp (Real.log s + t * (w.re - Real.log s))) ^ 2 := by
            nlinarith only [hg, sq_nonneg (fderiv ℝ g.u zt I)]
          have h1b := abs_le.mp (abs_le_of_sq_le_sq hsq (by positivity))
          have hsm : fderiv ℝ g.u zt ((w.re - Real.log s : ℝ) : ℂ) = (w.re - Real.log s) * fderiv ℝ g.u zt 1 := by
            rw [show ((w.re - Real.log s : ℝ) : ℂ) = (w.re - Real.log s) • (1 : ℂ) by simp [Complex.real_smul],
              map_smul, smul_eq_mul]
          rw [hsm]; nlinarith only [h1b.1, hcase]
      have hmono_m : MonotoneOn (fun τ => G τ - g.u (((Real.log s + τ * (w.re - Real.log s) : ℝ) : ℂ) + (w.im : ℂ) * I)) (Icc 0 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        · exact (Continuous.continuousOn (by fun_prop)).sub (fun t ht => (hderiv t ht).continuousWithinAt)
        · intro t ht
          exact ((hG_at t).sub (hdu_at t (interior_subset ht))).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' := interior_subset ht
          have hder : deriv (fun τ => G τ - g.u (((Real.log s + τ * (w.re - Real.log s) : ℝ) : ℂ) + (w.im : ℂ) * I)) t =
              ε * (w.re - Real.log s) * Real.exp (Real.log s + t * (w.re - Real.log s)) -
                fderiv ℝ g.u (((Real.log s + t * (w.re - Real.log s) : ℝ) : ℂ) + (w.im : ℂ) * I)
                  ((w.re - Real.log s : ℝ) : ℂ) := ((hG_at t).sub (hdu_at t ht')).deriv
          rw [hder]
          set zt := ((Real.log s + t * (w.re - Real.log s) : ℝ) : ℂ) + (w.im : ℂ) * I
          have hg := g.mg.gradient zt (hseg t ht')
          have hre : zt.re = Real.log s + t * (w.re - Real.log s) := by simp [zt]
          have hesq : Real.exp (2 * zt.re) =
              Real.exp (Real.log s + t * (w.re - Real.log s)) ^ 2 := by
            rw [hre, sq, ← Real.exp_add]; congr 1; ring
          rw [hesq] at hg
          have hsq : fderiv ℝ g.u zt 1 ^ 2 ≤ (ε * Real.exp (Real.log s + t * (w.re - Real.log s))) ^ 2 := by
            nlinarith only [hg, sq_nonneg (fderiv ℝ g.u zt I)]
          have h1b := abs_le.mp (abs_le_of_sq_le_sq hsq (by positivity))
          have hsm : fderiv ℝ g.u zt ((w.re - Real.log s : ℝ) : ℂ) = (w.re - Real.log s) * fderiv ℝ g.u zt 1 := by
            rw [show ((w.re - Real.log s : ℝ) : ℂ) = (w.re - Real.log s) • (1 : ℂ) by simp [Complex.real_smul],
              map_smul, smul_eq_mul]
          rw [hsm]; nlinarith only [h1b.2, hcase]
      have hm1 := hmono_p ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
      have hm2 := hmono_m ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
      have hweq : (w.re : ℂ) + (w.im : ℂ) * I = w := Complex.re_add_im w
      simp only [G, zero_mul, add_zero, one_mul, add_sub_cancel, Real.exp_log hs, hweq] at hm1 hm2
      have hdiff_le : |g.u w - g.u w_m| ≤ ε * (Real.exp w.re - s) := by
        rw [abs_le]; constructor <;> linarith only [hm1, hm2]
      exact hdiff_le.trans (by nlinarith only [hw_re, hRin_ge, hs, hε, hε0])
    · push Not at hcase
      have hspeed : ∀ t ∈ Ico (0 : ℝ) 1,
          ‖fderiv ℝ g.u (((Real.log s + t * (w.re - Real.log s) : ℝ) : ℂ) + (w.im : ℂ) * I)
            ((w.re - Real.log s : ℝ) : ℂ)‖ ≤ ε * s * (Real.log s - w.re) := by
        intro t ht
        set zt := ((Real.log s + t * (w.re - Real.log s) : ℝ) : ℂ) + (w.im : ℂ) * I
        have hg := g.mg.gradient zt (hseg t (Ico_subset_Icc_self ht))
        have hre : zt.re = Real.log s + t * (w.re - Real.log s) := by simp [zt]
        have hesq : Real.exp (2 * zt.re) =
            Real.exp (Real.log s + t * (w.re - Real.log s)) ^ 2 := by
          rw [hre, sq, ← Real.exp_add]; congr 1; ring
        rw [hesq] at hg
        have hsq : fderiv ℝ g.u zt 1 ^ 2 ≤ (ε * Real.exp (Real.log s + t * (w.re - Real.log s))) ^ 2 := by
          nlinarith only [hg, sq_nonneg (fderiv ℝ g.u zt I)]
        have h1b := abs_le_of_sq_le_sq hsq (by positivity)
        have hexp_s : Real.exp (Real.log s + t * (w.re - Real.log s)) ≤ s := by
          calc Real.exp (Real.log s + t * (w.re - Real.log s)) ≤ Real.exp (Real.log s) :=
                Real.exp_le_exp.mpr (by nlinarith only [ht.1, hcase])
            _ = s := Real.exp_log hs
        have h1b' : |fderiv ℝ g.u zt 1| ≤ ε * s :=
          h1b.trans (mul_le_mul_of_nonneg_left hexp_s hε0.le)
        have hsm : fderiv ℝ g.u zt ((w.re - Real.log s : ℝ) : ℂ) = (w.re - Real.log s) * fderiv ℝ g.u zt 1 := by
          rw [show ((w.re - Real.log s : ℝ) : ℂ) = (w.re - Real.log s) • (1 : ℂ) by simp [Complex.real_smul],
            map_smul, smul_eq_mul]
        rw [hsm, Real.norm_eq_abs, abs_mul, abs_of_neg (sub_neg.mpr hcase)]
        have hpos_d : 0 < Real.log s - w.re := sub_pos.mpr hcase
        have hmul := mul_le_mul_of_nonneg_left h1b' hpos_d.le
        linarith only [hmul, show (Real.log s - w.re) * (ε * s) = ε * s * (Real.log s - w.re) by ring]
      have hlip := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hspeed 1 ⟨zero_le_one, le_rfl⟩
      have hweq : (w.re : ℂ) + (w.im : ℂ) * I = w := Complex.re_add_im w
      simp only [zero_mul, add_zero, one_mul, add_sub_cancel, sub_zero, hweq, Real.norm_eq_abs] at hlip
      have hlog4 : Real.log s - w.re ≤ 2 := by
        have h1 : Real.log (s / 4) < w.re := hw.1
        have h4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
        rw [Real.log_div hs.ne' (by norm_num), h4] at h1; linarith only [h1, Real.log_two_lt_d9]
      have hεs : 0 < ε * s := mul_pos hε0 hs
      have h1 : ε * s * (Real.log s - w.re) ≤ 2 * (ε * s) := by nlinarith only [hlog4, hεs]
      exact hlip.trans (by nlinarith only [h1, hε, hε0, hRin_ge, hs])
  have htri1 := abs_sub_le (g.u w) (g.u w_m) 0
  have htri2 := abs_sub_le (g.u w_m) (g.u w₀) 0
  simp only [sub_zero] at htri1 htri2
  linarith only [htri1, htri2, hu0, hang, hrad, hRin_ge]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thin_slab_exists_angle_in_band
#print axioms TwoAxisHelicoid.thin_slab_halfLog_eq_of_angle_close
#print axioms TwoAxisHelicoid.ThinSlabHorizontalPairGraph.canonical_sheets
#print axioms TwoAxisHelicoid.thin_slab_propagate_sheet_lt
#print axioms TwoAxisHelicoid.thin_slab_lemma_III12_refined
#print axioms TwoAxisHelicoid.ThinSlabPairGraph.height_near_center_bound
