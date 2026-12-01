import TwoAxisHelicoid.ThinSlabPropII13ArcOrder

/-!
# Universal 2-step ray-to-point sheet ordering for CM IV Prop II.1.3 nesting
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

/-! ## 4. Universal 2-step ray-to-point propagation (`w_out → y₂' + r_p * e_out → p`) -/

private theorem mem_slitPlane_neg_I_mul_of_im_nonneg {z : ℂ} (hz : z ≠ 0) (him : 0 ≤ z.im) :
    -I * z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  simp only [neg_mul, neg_re, neg_im, mul_re, mul_im, I_re, I_im, zero_mul, one_mul, zero_sub, zero_add, neg_neg]
  rcases eq_or_lt_of_le him with h0 | hpos
  · right; intro hre0
    exact hz (Complex.ext (by simp only [zero_re]; linarith only [hre0]) h0.symm)
  · left; exact hpos

private theorem mem_slitPlane_I_mul_of_im_nonpos {z : ℂ} (hz : z ≠ 0) (him : z.im ≤ 0) :
    I * z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  simp only [mul_re, mul_im, I_re, I_im, zero_mul, one_mul, zero_sub, zero_add]
  rcases eq_or_lt_of_le him with h0 | hneg
  · right; intro hre0
    exact hz (Complex.ext hre0 h0)
  · left; linarith only [hneg]

private theorem abs_arg_le_pi_div_two_of_re_nonneg {w : ℂ} (hw : w ≠ 0) (hre : 0 ≤ w.re) :
    |Complex.arg w| ≤ Real.pi / 2 := by
  by_contra hgt; push Not at hgt
  have hcos : Real.cos (Complex.arg w) = w.re / ‖w‖ := Complex.cos_arg hw
  have hcos_nn : 0 ≤ Real.cos (Complex.arg w) := by rw [hcos]; exact div_nonneg hre (norm_nonneg w)
  have h1 : Complex.arg w ∈ Icc (-Real.pi) Real.pi := ⟨(Complex.neg_pi_lt_arg w).le, Complex.arg_le_pi w⟩
  have hcos_neg : Real.cos (Complex.arg w) < 0 := by
    rcases lt_or_ge (Complex.arg w) 0 with hneg | hnn
    · rw [abs_of_neg hneg] at hgt
      have h2 : Real.cos (Complex.arg w) = -Real.cos (Complex.arg w + Real.pi) := by rw [Real.cos_add_pi, neg_neg]
      rw [h2]
      linarith [Real.cos_pos_of_mem_Ioo (⟨by linarith only [h1.1, Real.pi_pos], by linarith only [hgt]⟩ :
        Complex.arg w + Real.pi ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))]
    · rw [abs_of_nonneg hnn] at hgt
      have h2 : Real.cos (Complex.arg w) = -Real.cos (Complex.arg w - Real.pi) := by rw [Real.cos_sub_pi, neg_neg]
      rw [h2]
      linarith [Real.cos_pos_of_mem_Ioo (⟨by linarith only [hgt], by linarith only [h1.2, Real.pi_pos]⟩ :
        Complex.arg w - Real.pi ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))]
  linarith only [hcos_nn, hcos_neg]

/-- **Universal 2-step ray-to-point propagation**: given strict sheet ordering `g₂ < g₁` at
`w_out = y₂' + r_out * e_out` along the outward axis `e_out` (with `y₂' - y₁' = d₀ * e_out`) for
all angles `α₁ ∈ Ioo th₁.α_lo th₁.α_hi` and `α₂ ∈ Icc β₂_lo β₂_hi` pointing along `e_out`,
propagates `g₂ < g₁` to ANY point `p` in the overlapping annulus (with `d₀ + ‖p - y₂'‖ < (24/25) ρ₁_out`)
for ANY angles `φ₁ ∈ Ioo (th₁.α_lo + π) (th₁.α_hi - π)` and `φ₂ ∈ Icc (β₂_lo + π) (β₂_hi - π)`
pointing to `p`! -/
theorem thinSlab_tight_sheet_lt_from_ray_to_point
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {κ₁ κ₂ : M → ℝ} {y₁ y₂ : M} {T₁ T₂ : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ₁ Ψ₂ : ℂ → M} {u₁ u₂ : ℂ → ℝ} {ρ₁_in ρ₁_out α₁ ε₁ ρ₂_in ρ₂_out α₂ ε₂ : ℝ} {N₁ N₂ : ℕ}
    {mg₁ : AlmostFlatMultigraph (fun q => Y q - Y y₁) κ₁ T₁ Ψ₁ u₁ ρ₁_in ρ₁_out α₁ N₁ ε₁}
    {mg₂ : AlmostFlatMultigraph (fun q => Y q - Y y₂) κ₂ T₂ Ψ₂ u₂ ρ₂_in ρ₂_out α₂ N₂ ε₂}
    (th₁ : ThinSlabTightHorizData mg₁) (th₂ : ThinSlabTightHorizData mg₂)
    (hρ₁_pos : 0 < ρ₁_in) (hρ₂_pos : 0 < ρ₂_in)
    {e_out : ℂ} {r_out β₂_lo β₂_hi : ℝ}
    (he_norm : ‖e_out‖ = 1)
    (hy_e : spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁) =
      (‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ : ℂ) * e_out)
    (hr_out_lo2 : (25 / 24 : ℝ) * ρ₂_in < r_out) (hr_out_hi2 : r_out < (24 / 25 : ℝ) * ρ₂_out)
    (hr_out_lo1 : (25 / 24 : ℝ) * ρ₁_in <
      ‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ + r_out)
    (hr_out_hi1 : ‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ + r_out <
      (24 / 25 : ℝ) * ρ₁_out)
    (hβ₂_lo : th₂.α_lo < β₂_lo) (hβ₂_hi : β₂_hi < th₂.α_hi)
    (hw_out_lt : ∀ (α₁_r α₂_r : ℝ),
      α₁_r ∈ Ioo th₁.α_lo th₁.α_hi → α₂_r ∈ Icc β₂_lo β₂_hi →
      exp ((α₁_r : ℂ) * I) = e_out → exp ((α₂_r : ℂ) * I) = e_out →
      Y y₂ 2 + th₂.u_h ((Real.log r_out : ℂ) + (α₂_r : ℂ) * I) <
      Y y₁ 2 + th₁.u_h ((Real.log (‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ + r_out) : ℂ) +
        (α₁_r : ℂ) * I))
    {p : ℂ} {φ₁_p φ₂_p : ℝ}
    (hp1_lo : (25 / 24 : ℝ) * ρ₁_in < ‖p - spatialGraphProjection 0 1 (Y y₁)‖)
    (hp2_lo : (25 / 24 : ℝ) * ρ₂_in < ‖p - spatialGraphProjection 0 1 (Y y₂)‖)
    (hp2_hi : ‖p - spatialGraphProjection 0 1 (Y y₂)‖ < (24 / 25 : ℝ) * ρ₂_out)
    (hp1_sum_hi : ‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ +
      ‖p - spatialGraphProjection 0 1 (Y y₂)‖ < (24 / 25 : ℝ) * ρ₁_out)
    (hp1_pol : p - spatialGraphProjection 0 1 (Y y₁) =
      (‖p - spatialGraphProjection 0 1 (Y y₁)‖ : ℂ) * exp ((φ₁_p : ℂ) * I))
    (hp2_pol : p - spatialGraphProjection 0 1 (Y y₂) =
      (‖p - spatialGraphProjection 0 1 (Y y₂)‖ : ℂ) * exp ((φ₂_p : ℂ) * I))
    (hφ₁_p : φ₁_p ∈ Ioo (th₁.α_lo + Real.pi) (th₁.α_hi - Real.pi))
    (hφ₂_p : φ₂_p ∈ Icc (β₂_lo + Real.pi) (β₂_hi - Real.pi)) :
    Y y₂ 2 + th₂.u_h ((Real.log ‖p - spatialGraphProjection 0 1 (Y y₂)‖ : ℂ) + (φ₂_p : ℂ) * I) <
    Y y₁ 2 + th₁.u_h ((Real.log ‖p - spatialGraphProjection 0 1 (Y y₁)‖ : ℂ) + (φ₁_p : ℂ) * I) := by
  set y₁' : ℂ := spatialGraphProjection 0 1 (Y y₁)
  set y₂' : ℂ := spatialGraphProjection 0 1 (Y y₂)
  set d₀ : ℝ := ‖y₂' - y₁'‖
  set r_p : ℝ := ‖p - y₂'‖
  have he_ne : e_out ≠ 0 := by intro h0; rw [h0, norm_zero] at he_norm; norm_num at he_norm
  have hr_p_pos : 0 < r_p := (by positivity : (0 : ℝ) < (25 / 24 : ℝ) * ρ₂_in).trans hp2_lo
  have hr_out_pos : 0 < r_out := (by positivity : (0 : ℝ) < (25 / 24 : ℝ) * ρ₂_in).trans hr_out_lo2
  have hd₀_nn : 0 ≤ d₀ := norm_nonneg _
  set ζ_p : ℂ := (p - y₂') * e_out⁻¹
  have hζ_norm : ‖ζ_p‖ = r_p := by dsimp only [ζ_p, r_p]; rw [norm_mul, norm_inv, he_norm, inv_one, mul_one]
  set ψ : ℝ := Complex.arg ζ_p
  have hψ_lo : -Real.pi < ψ := Complex.neg_pi_lt_arg ζ_p
  have hψ_hi : ψ ≤ Real.pi := Complex.arg_le_pi ζ_p
  have hp_eq_ψ : p - y₂' = (r_p : ℂ) * exp ((ψ : ℂ) * I) * e_out := by
    have h1 := Complex.norm_mul_exp_arg_mul_I ζ_p; rw [hζ_norm] at h1
    have h2 : p - y₂' = ζ_p * e_out := by dsimp only [ζ_p]; rw [mul_assoc, inv_mul_cancel₀ he_ne, mul_one]
    rw [h2, ← h1]
  -- Define `α₂_r := φ₂_p - ψ` so `exp(α₂_r I) = e_out`, `α₂_r ∈ Icc β₂_lo β₂_hi`.
  set α₂_r : ℝ := φ₂_p - ψ
  have hα₂_exp : exp ((α₂_r : ℂ) * I) = e_out := by
    have h1 : (r_p : ℂ) * exp ((φ₂_p : ℂ) * I) = (r_p : ℂ) * (exp ((ψ : ℂ) * I) * e_out) := by
      rw [← mul_assoc, ← hp_eq_ψ]; exact hp2_pol.symm
    have h2 : exp ((φ₂_p : ℂ) * I) = exp ((ψ : ℂ) * I) * e_out :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr_p_pos.ne') h1
    rw [show (α₂_r : ℂ) * I = (φ₂_p : ℂ) * I + -((ψ : ℂ) * I) by dsimp only [α₂_r]; push_cast; ring,
      exp_add, h2, mul_comm (exp ((ψ : ℂ) * I)) e_out, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  have hα₂_mem : α₂_r ∈ Icc β₂_lo β₂_hi :=
    ⟨by dsimp only [α₂_r]; linarith only [hφ₂_p.1, hψ_hi], by dsimp only [α₂_r]; linarith only [hφ₂_p.2, hψ_lo]⟩
  -- Define the arc `γ_arc t = y₂' + r_p * exp((t * ψ) I) * e_out` from `z_opp = y₂' + r_p * e_out` to `p`.
  let z_rel : ℝ → ℂ := fun t => (d₀ : ℂ) + (r_p : ℂ) * exp (((t * ψ : ℝ) : ℂ) * I)
  let γ_arc : ℝ → ℂ := fun t => y₂' + (r_p : ℂ) * exp (((t * ψ : ℝ) : ℂ) * I) * e_out
  have hγ_sub1 : ∀ t : ℝ, γ_arc t - y₁' = z_rel t * e_out := fun t => by
    dsimp only [γ_arc, z_rel]
    rw [show y₂' + (r_p : ℂ) * exp (((t * ψ : ℝ) : ℂ) * I) * e_out - y₁' =
      (y₂' - y₁') + (r_p : ℂ) * exp (((t * ψ : ℝ) : ℂ) * I) * e_out by ring, hy_e]; ring
  have hnorm_arc1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖p - y₁'‖ ≤ ‖γ_arc t - y₁'‖ ∧ ‖γ_arc t - y₁'‖ ≤ d₀ + r_p := by
    intro t ht
    have hsq_eq : ∀ u : ℝ, ‖(d₀ : ℂ) + (r_p : ℂ) * exp ((u : ℂ) * I)‖ ^ 2 =
        d₀ ^ 2 + r_p ^ 2 + 2 * d₀ * r_p * Real.cos u := fun u => by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero, zero_add]
      have hcs := Real.cos_sq_add_sin_sq u
      nlinarith only [hcs]
    have h1 : ‖γ_arc t - y₁'‖ = ‖z_rel t‖ := by rw [hγ_sub1 t, norm_mul, he_norm, mul_one]
    have hp_z1 : ‖p - y₁'‖ = ‖z_rel 1‖ := by
      have : γ_arc 1 = p := by dsimp only [γ_arc]; simp only [one_mul]; rw [← hp_eq_ψ]; ring
      rw [← this, hγ_sub1 1, norm_mul, he_norm, mul_one]
    have hcos_ge : Real.cos ψ ≤ Real.cos (t * ψ) := by
      have habs_le : |t * ψ| ≤ |ψ| := by
        rw [abs_mul, abs_of_nonneg ht.1]; nlinarith only [ht.2, abs_nonneg ψ]
      have hle_pi : |ψ| ≤ Real.pi := abs_le.mpr ⟨hψ_lo.le, hψ_hi⟩
      rw [← Real.cos_abs ψ, ← Real.cos_abs (t * ψ)]
      exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, habs_le.trans hle_pi⟩ ⟨abs_nonneg _, hle_pi⟩ habs_le
    constructor
    · rw [h1, hp_z1]
      apply le_of_sq_le_sq _ (norm_nonneg _)
      have hsq_t := hsq_eq (t * ψ)
      have hsq_1 : ‖z_rel 1‖ ^ 2 = d₀ ^ 2 + r_p ^ 2 + 2 * d₀ * r_p * Real.cos ψ := by
        simpa [z_rel] using hsq_eq ψ
      have h2 : 2 * d₀ * r_p * Real.cos ψ ≤ 2 * d₀ * r_p * Real.cos (t * ψ) :=
        mul_le_mul_of_nonneg_left hcos_ge (by positivity)
      linarith only [hsq_t, hsq_1, h2]
    · rw [h1]; dsimp only [z_rel]
      have htri := norm_add_le (d₀ : ℂ) ((r_p : ℂ) * exp (((t * ψ : ℝ) : ℂ) * I))
      rw [Complex.norm_real, Real.norm_of_nonneg hd₀_nn, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr_p_pos.le, Complex.norm_exp] at htri
      simpa using htri
  -- Construct continuous angle offset `δ₁ : ℝ → ℝ` with `δ₁ 0 = 0`, `|δ₁ t| ≤ π`, `|δ₁ t - δ₁ 1| ≤ π`,
  -- and `z_rel t = ‖z_rel t‖ * exp (δ₁ t * I)`.
  have hδ₁_ex : ∃ δ₁ : ℝ → ℝ, ContinuousOn δ₁ (Icc 0 1) ∧ δ₁ 0 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, |δ₁ t| ≤ Real.pi ∧ |δ₁ t - δ₁ 1| ≤ Real.pi ∧
        z_rel t = (‖z_rel t‖ : ℂ) * exp ((δ₁ t : ℂ) * I)) := by
    have hz_ne : ∀ t ∈ Icc (0 : ℝ) 1, z_rel t ≠ 0 := fun t ht h0 => by
      have h1 : ‖γ_arc t - y₁'‖ = ‖z_rel t‖ := by rw [hγ_sub1 t, norm_mul, he_norm, mul_one]
      have h2 := (hnorm_arc1 t ht).1
      rw [h1, h0, norm_zero] at h2
      linarith only [h2, hp1_lo, hρ₁_pos]
    have hz_cont : Continuous z_rel :=
      continuous_const.add (continuous_const.mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const)))
    rcases le_or_gt 0 ψ with hψ_nn | hψ_neg
    · let δ₁ : ℝ → ℝ := fun t => Complex.arg (-I * z_rel t) + Real.pi / 2
      have him_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (z_rel t).im := fun t ht => by
        simp only [z_rel, add_im, ofReal_im, mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          zero_mul, add_zero, zero_add]
        exact mul_nonneg hr_p_pos.le (Real.sin_nonneg_of_mem_Icc ⟨mul_nonneg ht.1 hψ_nn, by nlinarith only [ht.2, hψ_nn, hψ_hi]⟩)
      have hδ_in : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ δ₁ t ∧ δ₁ t ≤ Real.pi := fun t ht => by
        have hne' : -I * z_rel t ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (hz_ne t ht)
        have hre_nn : 0 ≤ (-I * z_rel t).re := by
          simp only [neg_mul, neg_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, neg_neg]; exact him_nn t ht
        have harg_le := abs_le.mp (abs_arg_le_pi_div_two_of_re_nonneg hne' hre_nn)
        exact ⟨by dsimp only [δ₁]; linarith only [harg_le.1], by dsimp only [δ₁]; linarith only [harg_le.2]⟩
      refine ⟨δ₁, fun t ht => ?_, ?_, fun t ht => ?_⟩
      · have hslit := mem_slitPlane_neg_I_mul_of_im_nonneg (hz_ne t ht) (him_nn t ht)
        exact (((Complex.continuousAt_arg hslit).comp (f := fun τ => -I * z_rel τ)
          (continuous_const.mul hz_cont).continuousAt).add continuousAt_const).continuousWithinAt
      · dsimp only [δ₁, z_rel]; simp only [zero_mul, ofReal_zero, exp_zero, mul_one]
        have hpos : 0 < d₀ + r_p := by linarith only [hd₀_nn, hr_p_pos]
        have heq : -I * ((d₀ : ℂ) + (r_p : ℂ)) = (((d₀ + r_p : ℝ) : ℂ) * (-I)) := by push_cast; ring
        rw [heq, Complex.arg_real_mul _ hpos, Complex.arg_neg_I]; ring
      · have hdt := hδ_in t ht
        have hd1 := hδ_in 1 (right_mem_Icc.mpr zero_le_one)
        refine ⟨abs_le.mpr ⟨by linarith only [hdt.1, Real.pi_pos], hdt.2⟩,
          abs_le.mpr ⟨by linarith only [hdt.1, hd1.2], by linarith only [hdt.2, hd1.1]⟩, ?_⟩
        have h1 := Complex.norm_mul_exp_arg_mul_I (-I * z_rel t)
        rw [norm_mul, norm_neg, norm_I, one_mul] at h1
        have h2 : exp ((δ₁ t : ℂ) * I) = exp ((Complex.arg (-I * z_rel t) : ℂ) * I) * I := by
          dsimp only [δ₁]; rw [show ((Complex.arg (-I * z_rel t) + Real.pi / 2 : ℝ) : ℂ) * I =
            (Complex.arg (-I * z_rel t) : ℂ) * I + (Real.pi / 2 : ℂ) * I by push_cast; ring,
            exp_add, Complex.exp_pi_div_two_mul_I]
        rw [h2, ← mul_assoc, h1]; ring_nf; simp
    · let δ₁ : ℝ → ℝ := fun t => Complex.arg (I * z_rel t) - Real.pi / 2
      have him_np : ∀ t ∈ Icc (0 : ℝ) 1, (z_rel t).im ≤ 0 := fun t ht => by
        simp only [z_rel, add_im, ofReal_im, mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          zero_mul, add_zero, zero_add]
        have hsin : Real.sin (t * ψ) ≤ 0 := by
          have h1 : 0 ≤ Real.sin (-(t * ψ)) :=
            Real.sin_nonneg_of_mem_Icc ⟨by nlinarith only [ht.1, hψ_neg], by nlinarith only [ht.2, hψ_neg, hψ_lo]⟩
          rw [Real.sin_neg] at h1; linarith only [h1]
        exact mul_nonpos_of_nonneg_of_nonpos hr_p_pos.le hsin
      have hδ_in : ∀ t ∈ Icc (0 : ℝ) 1, -Real.pi ≤ δ₁ t ∧ δ₁ t ≤ 0 := fun t ht => by
        have hne' : I * z_rel t ≠ 0 := mul_ne_zero I_ne_zero (hz_ne t ht)
        have hre_nn : 0 ≤ (I * z_rel t).re := by
          simp only [mul_re, I_re, I_im, zero_mul, one_mul, zero_sub]; linarith only [him_np t ht]
        have harg_le := abs_le.mp (abs_arg_le_pi_div_two_of_re_nonneg hne' hre_nn)
        exact ⟨by dsimp only [δ₁]; linarith only [harg_le.1], by dsimp only [δ₁]; linarith only [harg_le.2]⟩
      refine ⟨δ₁, fun t ht => ?_, ?_, fun t ht => ?_⟩
      · have hslit := mem_slitPlane_I_mul_of_im_nonpos (hz_ne t ht) (him_np t ht)
        exact (((Complex.continuousAt_arg hslit).comp (f := fun τ => I * z_rel τ)
          (continuous_const.mul hz_cont).continuousAt).sub continuousAt_const).continuousWithinAt
      · dsimp only [δ₁, z_rel]; simp only [zero_mul, ofReal_zero, exp_zero, mul_one]
        have hpos : 0 < d₀ + r_p := by linarith only [hd₀_nn, hr_p_pos]
        have heq : I * ((d₀ : ℂ) + (r_p : ℂ)) = (((d₀ + r_p : ℝ) : ℂ) * I) := by push_cast; ring
        rw [heq, Complex.arg_real_mul _ hpos, Complex.arg_I]; ring
      · have hdt := hδ_in t ht
        have hd1 := hδ_in 1 (right_mem_Icc.mpr zero_le_one)
        refine ⟨abs_le.mpr ⟨hdt.1, by linarith only [hdt.2, Real.pi_pos]⟩,
          abs_le.mpr ⟨by linarith only [hdt.1, hd1.2], by linarith only [hdt.2, hd1.1]⟩, ?_⟩
        have h1 := Complex.norm_mul_exp_arg_mul_I (I * z_rel t)
        rw [norm_mul, norm_I, one_mul] at h1
        have h2 : exp ((δ₁ t : ℂ) * I) = exp ((Complex.arg (I * z_rel t) : ℂ) * I) * (-I) := by
          dsimp only [δ₁]; rw [show ((Complex.arg (I * z_rel t) - Real.pi / 2 : ℝ) : ℂ) * I =
            (Complex.arg (I * z_rel t) : ℂ) * I + -((Real.pi / 2 : ℂ) * I) by push_cast; ring,
            exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
        rw [h2, ← mul_assoc, h1]; ring_nf; simp
  obtain ⟨δ₁, hδ₁_cont, hδ₁_0, hδ₁_spec⟩ := hδ₁_ex
  set α₁_r : ℝ := φ₁_p - δ₁ 1
  have hα₁_exp : exp ((α₁_r : ℂ) * I) = e_out := by
    have hp_eq1 : p - y₁' = z_rel 1 * e_out := by
      have : γ_arc 1 = p := by dsimp only [γ_arc]; simp only [one_mul]; rw [← hp_eq_ψ]; ring
      rw [← this, hγ_sub1 1]
    have hnorm_p1 : ‖p - y₁'‖ = ‖z_rel 1‖ := by rw [hp_eq1, norm_mul, he_norm, mul_one]
    have h1 : (‖p - y₁'‖ : ℂ) * exp ((φ₁_p : ℂ) * I) =
        (‖p - y₁'‖ : ℂ) * (exp ((δ₁ 1 : ℂ) * I) * e_out) := by
      calc (‖p - y₁'‖ : ℂ) * exp ((φ₁_p : ℂ) * I) = p - y₁' := hp1_pol.symm
        _ = z_rel 1 * e_out := hp_eq1
        _ = ((‖z_rel 1‖ : ℂ) * exp ((δ₁ 1 : ℂ) * I)) * e_out := by
              rw [← (hδ₁_spec 1 (right_mem_Icc.mpr zero_le_one)).2.2]
        _ = (‖p - y₁'‖ : ℂ) * (exp ((δ₁ 1 : ℂ) * I) * e_out) := by rw [← hnorm_p1, mul_assoc]
    have hnp1 : 0 < ‖p - y₁'‖ := (by positivity : (0 : ℝ) < (25 / 24 : ℝ) * ρ₁_in).trans hp1_lo
    have h2 : exp ((φ₁_p : ℂ) * I) = exp ((δ₁ 1 : ℂ) * I) * e_out :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hnp1.ne') h1
    rw [show (α₁_r : ℂ) * I = (φ₁_p : ℂ) * I + -((δ₁ 1 : ℂ) * I) by dsimp only [α₁_r]; push_cast; ring,
      exp_add, h2, mul_comm (exp ((δ₁ 1 : ℂ) * I)) e_out, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  have hα₁_mem : α₁_r ∈ Ioo th₁.α_lo th₁.α_hi := by
    have h1 := abs_le.mp (hδ₁_spec 1 (right_mem_Icc.mpr zero_le_one)).1
    exact ⟨by dsimp only [α₁_r]; linarith only [hφ₁_p.1, h1.2], by dsimp only [α₁_r]; linarith only [hφ₁_p.2, h1.1]⟩
  -- Step 1: Radial propagation along `e_out` from `r_out` to `r_p`.
  have hstep1 : Y y₂ 2 + th₂.u_h ((Real.log r_p : ℂ) + (α₂_r : ℂ) * I) <
      Y y₁ 2 + th₁.u_h ((Real.log (d₀ + r_p) : ℂ) + (α₁_r : ℂ) * I) := by
    let r_rad : ℝ → ℝ := fun t => (1 - t) * r_out + t * r_p
    let γ_rad : ℝ → ℂ := fun t => y₂' + (r_rad t : ℂ) * e_out
    have hrad_pos : ∀ t ∈ Icc (0 : ℝ) 1, (25 / 24 : ℝ) * ρ₂_in < r_rad t ∧ r_rad t < (24 / 25 : ℝ) * ρ₂_out :=
      fun t ht => ⟨by
          dsimp only [r_rad]
          rcases eq_or_lt_of_le ht.1 with rfl | htp
          · linarith only [hr_out_lo2]
          · nlinarith only [htp, ht.2, hr_out_lo2, hp2_lo],
        by
          dsimp only [r_rad]
          rcases eq_or_lt_of_le ht.1 with rfl | htp
          · linarith only [hr_out_hi2]
          · nlinarith only [htp, ht.2, hr_out_hi2, hp2_hi]⟩
    have hrad_d_lo : ∀ t ∈ Icc (0 : ℝ) 1, (25 / 24 : ℝ) * ρ₁_in < d₀ + r_rad t := fun t ht => by
      have hp1_le : ‖p - y₁'‖ ≤ d₀ + r_p := by
        have htri := norm_add_le (p - y₂') (y₂' - y₁')
        rw [sub_add_sub_cancel] at htri; dsimp only [d₀, r_p]; linarith only [htri]
      dsimp only [r_rad]
      rcases eq_or_lt_of_le ht.1 with rfl | htp
      · linarith only [hr_out_lo1]
      · nlinarith only [htp, ht.2, hr_out_lo1, hp1_lo, hp1_le]
    have hrad_d_hi : ∀ t ∈ Icc (0 : ℝ) 1, d₀ + r_rad t < (24 / 25 : ℝ) * ρ₁_out := fun t ht => by
      dsimp only [r_rad]
      rcases eq_or_lt_of_le ht.1 with rfl | htp
      · linarith only [hr_out_hi1]
      · nlinarith only [htp, ht.2, hr_out_hi1, hp1_sum_hi]
    have hprop1 := thinSlab_tight_sheet_lt_propagate_arc d th₁ th₂ hρ₁_pos hρ₂_pos
      (γ := γ_rad) (φ₁ := fun _ => α₁_r) (φ₂ := fun _ => α₂_r)
      (by
        have hcr : Continuous r_rad := by fun_prop
        exact (continuous_const.add ((Complex.continuous_ofReal.comp hcr).mul continuous_const)).continuousOn)
      continuousOn_const continuousOn_const
      (fun t ht => by
        have hsub : γ_rad t - y₁' = ((d₀ + r_rad t : ℝ) : ℂ) * e_out := by
          dsimp only [γ_rad]
          rw [show y₂' + (r_rad t : ℂ) * e_out - y₁' = (y₂' - y₁') + (r_rad t : ℂ) * e_out by ring, hy_e]
          push_cast; ring
        have hpos : 0 < d₀ + r_rad t := (by positivity : (0 : ℝ) < (25 / 24 : ℝ) * ρ₁_in).trans (hrad_d_lo t ht)
        have hn : ‖γ_rad t - y₁'‖ = d₀ + r_rad t := by
          rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le, he_norm, mul_one]
        exact ⟨by rw [hn]; exact hrad_d_lo t ht, by rw [hn]; exact hrad_d_hi t ht,
          by rw [hn, hα₁_exp]; exact hsub, hα₁_mem⟩)
      (fun t ht => by
        have hsub : γ_rad t - y₂' = (r_rad t : ℂ) * e_out := by dsimp only [γ_rad]; rw [add_sub_cancel_left]
        have hpos : 0 < r_rad t := (by positivity : (0 : ℝ) < (25 / 24 : ℝ) * ρ₂_in).trans (hrad_pos t ht).1
        have hn : ‖γ_rad t - y₂'‖ = r_rad t := by
          rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le, he_norm, mul_one]
        exact ⟨by rw [hn]; exact (hrad_pos t ht).1, by rw [hn]; exact (hrad_pos t ht).2,
          by rw [hn, hα₂_exp]; exact hsub, ⟨hβ₂_lo.trans_le hα₂_mem.1, hα₂_mem.2.trans_lt hβ₂_hi⟩⟩)
      (by
        have h0_1 : ‖γ_rad 0 - y₁'‖ = d₀ + r_out := by
          have hsub : γ_rad 0 - y₁' = ((d₀ + r_out : ℝ) : ℂ) * e_out := by
            dsimp only [γ_rad, r_rad]; simp only [sub_zero, one_mul, zero_mul, add_zero]
            rw [show y₂' + (r_out : ℂ) * e_out - y₁' = (y₂' - y₁') + (r_out : ℂ) * e_out by ring, hy_e]
            push_cast; ring
          rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hd₀_nn, hr_out_pos]), he_norm, mul_one]
        have h0_2 : ‖γ_rad 0 - y₂'‖ = r_out := by
          dsimp only [γ_rad, r_rad]; simp only [sub_zero, one_mul, zero_mul, add_zero, add_sub_cancel_left]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_out_pos.le, he_norm, mul_one]
        rw [h0_1, h0_2]; exact hw_out_lt α₁_r α₂_r hα₁_mem hα₂_mem hα₁_exp hα₂_exp)
    have h1 := hprop1 1 (right_mem_Icc.mpr zero_le_one)
    have h1_1 : ‖γ_rad 1 - y₁'‖ = d₀ + r_p := by
      have hsub : γ_rad 1 - y₁' = ((d₀ + r_p : ℝ) : ℂ) * e_out := by
        dsimp only [γ_rad, r_rad]; simp only [sub_self, zero_mul, one_mul, zero_add]
        rw [show y₂' + (r_p : ℂ) * e_out - y₁' = (y₂' - y₁') + (r_p : ℂ) * e_out by ring, hy_e]
        push_cast; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hd₀_nn, hr_p_pos]), he_norm, mul_one]
    have h1_2 : ‖γ_rad 1 - y₂'‖ = r_p := by
      dsimp only [γ_rad, r_rad]; simp only [sub_self, zero_mul, one_mul, zero_add, add_sub_cancel_left]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_p_pos.le, he_norm, mul_one]
    rwa [h1_1, h1_2] at h1
  -- Step 2: Circular arc around `y₂'` from `z_opp` to `p`.
  have hprop2 := thinSlab_tight_sheet_lt_propagate_arc d th₁ th₂ hρ₁_pos hρ₂_pos
    (γ := γ_arc) (φ₁ := fun t => α₁_r + δ₁ t) (φ₂ := fun t => α₂_r + t * ψ)
    (by
      exact (continuous_const.add ((continuous_const.mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const))).mul
        continuous_const)).continuousOn)
    (continuousOn_const.add hδ₁_cont)
    (by fun_prop)
    (fun t ht => by
      have hn : ‖γ_arc t - y₁'‖ = ‖z_rel t‖ := by rw [hγ_sub1 t, norm_mul, he_norm, mul_one]
      have hbd := hnorm_arc1 t ht
      have hdiff := abs_le.mp (hδ₁_spec t ht).2.1
      have hpol : γ_arc t - y₁' = (‖γ_arc t - y₁'‖ : ℂ) * exp (((α₁_r + δ₁ t : ℝ) : ℂ) * I) := by
        calc γ_arc t - y₁' = z_rel t * e_out := hγ_sub1 t
          _ = ((‖z_rel t‖ : ℂ) * exp ((δ₁ t : ℂ) * I)) * exp ((α₁_r : ℂ) * I) := by
                rw [← (hδ₁_spec t ht).2.2, hα₁_exp]
          _ = (‖γ_arc t - y₁'‖ : ℂ) * exp (((α₁_r + δ₁ t : ℝ) : ℂ) * I) := by
                rw [← hn, mul_assoc, ← exp_add]; congr 1; apply congrArg Complex.exp; push_cast; ring
      exact ⟨hp1_lo.trans_le hbd.1, hbd.2.trans_lt hp1_sum_hi, hpol,
        ⟨by dsimp only [α₁_r]; linarith only [hφ₁_p.1, hdiff.1],
         by dsimp only [α₁_r]; linarith only [hφ₁_p.2, hdiff.2]⟩⟩)
    (fun t ht => by
      have hsub : γ_arc t - y₂' = (r_p : ℂ) * exp (((α₂_r + t * ψ : ℝ) : ℂ) * I) := by
        dsimp only [γ_arc]; rw [add_sub_cancel_left, ← hα₂_exp]
        rw [show ((α₂_r + t * ψ : ℝ) : ℂ) * I = ((t * ψ : ℝ) : ℂ) * I + (α₂_r : ℂ) * I by push_cast; ring,
          exp_add, mul_assoc]
      have hn : ‖γ_arc t - y₂'‖ = r_p := by
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_p_pos.le, Complex.norm_exp]; simp
      exact ⟨by rw [hn]; exact hp2_lo, by rw [hn]; exact hp2_hi, by rw [hn]; exact hsub,
        ⟨by
          have hlo : min α₂_r φ₂_p ≤ α₂_r + t * ψ := by
            rcases le_or_gt 0 ψ with hnn | hneg
            · exact (min_le_left _ _).trans (by nlinarith only [ht.1, hnn])
            · exact (min_le_right _ _).trans (by dsimp only [α₂_r]; nlinarith only [ht.2, hneg])
          have hm : th₂.α_lo < min α₂_r φ₂_p := lt_min (hβ₂_lo.trans_le hα₂_mem.1) (by linarith only [hβ₂_lo, hφ₂_p.1, Real.pi_pos])
          linarith only [hm, hlo],
         by
          have hhi : α₂_r + t * ψ ≤ max α₂_r φ₂_p := by
            rcases le_or_gt 0 ψ with hnn | hneg
            · exact (by dsimp only [α₂_r]; nlinarith only [ht.2, hnn] : α₂_r + t * ψ ≤ φ₂_p).trans (le_max_right _ _)
            · exact (by nlinarith only [ht.1, hneg] : α₂_r + t * ψ ≤ α₂_r).trans (le_max_left _ _)
          have hm : max α₂_r φ₂_p < th₂.α_hi := max_lt (hα₂_mem.2.trans_lt hβ₂_hi) (by linarith only [hβ₂_hi, hφ₂_p.2, Real.pi_pos])
          linarith only [hm, hhi]⟩⟩)
    (by
      have h0_1 : ‖γ_arc 0 - y₁'‖ = d₀ + r_p := by
        have : γ_arc 0 - y₁' = ((d₀ + r_p : ℝ) : ℂ) * e_out := by
          rw [hγ_sub1 0]; dsimp only [z_rel]; simp only [zero_mul, ofReal_zero, exp_zero, mul_one]; push_cast; ring
        rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hd₀_nn, hr_p_pos]), he_norm, mul_one]
      have h0_2 : ‖γ_arc 0 - y₂'‖ = r_p := by
        dsimp only [γ_arc]; simp only [zero_mul, ofReal_zero, exp_zero, mul_one, add_sub_cancel_left]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_p_pos.le, he_norm, mul_one]
      rw [h0_1, h0_2, hδ₁_0, add_zero, zero_mul, add_zero]; exact hstep1)
  have hres := hprop2 1 (right_mem_Icc.mpr zero_le_one)
  have hγ1 : γ_arc 1 = p := by dsimp only [γ_arc]; simp only [one_mul]; rw [← hp_eq_ψ]; ring
  rw [hγ1, show α₁_r + δ₁ 1 = φ₁_p by dsimp only [α₁_r]; ring,
    show α₂_r + 1 * ψ = φ₂_p by dsimp only [α₂_r]; ring] at hres
  exact hres


end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_tight_sheet_lt_from_ray_to_point
