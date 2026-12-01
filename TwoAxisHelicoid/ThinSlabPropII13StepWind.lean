import TwoAxisHelicoid.ThinSlabPropII13ArcOrder

/-!
# Thin-slab CM IV Prop II.1.3 circle-winding upgrades (`StepWind`)

Exports two clean, N-polymorphic circle-winding theorems used by `ThinSlabPropII13StepOrder`
to upgrade a single-pair ordering `g₂(w_out, α₂₀) < g₁(w_out, α₁₀)` into full-band ordering
for `thinSlab_tight_sheet_lt_from_ray_to_point`:
1. `thinSlab_tight_sheet_lt_wind_both_small_circles`: when `d₀ > ρ₁ + ρ₂` with both circles
   `|z - y₁'| = ρ₁` and `|z - y₂'| = ρ₂` inside the overlap annulus, upgrades a single pair
   `(α₁₀, α₂₀)` at `w_out = y₂' + r_out * e_out` to ALL `α₁ ∈ Ioo th₁.α_lo th₁.α_hi` and
   ALL `α₂ ∈ Icc (th₂.α_lo + 2π) (th₂.α_hi - 2π)`.
2. `thinSlab_tight_sheet_lt_wind_big_circle_shifts`: when `ρ_loop = d₀ + r_out > d₀ + (25/24) ρ₂_in`
   and `ρ_loop + d₀ < (24/25) ρ₂_out`, upgrades ordering on `α₁ ∈ [th₁.α_lo + 4π, th₁.α_hi - 4π]`
   × `α₂ ∈ Ioo th₂.α_lo th₂.α_hi` via `±4π` big-circle shifts to ALL `α₁ ∈ Ioo th₁.α_lo th₁.α_hi`
   and ALL `α₂ ∈ Icc (th₂.α_lo + 5π) (th₂.α_hi - 5π)`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

/-! ## 1. Small-circle winding of `th₂` around `y₂'` -/

/-- Winds `th₂` around the small circle `|z - y₂'| = ρ_loop` (staying strictly inside the
open half-plane `θ_dir` of `y₁'`) from `θ_start` to `θ_end`. -/
theorem thinSlab_tight_sheet_lt_wind_small_circle₂
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {κ₁ κ₂ : M → ℝ} {y₁ y₂ : M} {T₁ T₂ : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ₁ Ψ₂ : ℂ → M} {u₁ u₂ : ℂ → ℝ} {ρ₁_in ρ₁_out α₁ ε₁ ρ₂_in ρ₂_out α₂ ε₂ : ℝ} {N₁ N₂ : ℕ}
    {mg₁ : AlmostFlatMultigraph (fun q => Y q - Y y₁) κ₁ T₁ Ψ₁ u₁ ρ₁_in ρ₁_out α₁ N₁ ε₁}
    {mg₂ : AlmostFlatMultigraph (fun q => Y q - Y y₂) κ₂ T₂ Ψ₂ u₂ ρ₂_in ρ₂_out α₂ N₂ ε₂}
    (th₁ : ThinSlabTightHorizData mg₁) (th₂ : ThinSlabTightHorizData mg₂)
    (hρ₁_pos : 0 < ρ₁_in) (hρ₂_pos : 0 < ρ₂_in)
    {ρ_loop θ_start θ_end θ_dir : ℝ}
    (hρ_lo : (25 / 24 : ℝ) * ρ₂_in < ρ_loop) (hρ_hi : ρ_loop < (24 / 25 : ℝ) * ρ₂_out)
    (hsmall : ρ_loop < ‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖)
    (h1_lo : (25 / 24 : ℝ) * ρ₁_in <
      ‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ - ρ_loop)
    (h1_hi : ‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ + ρ_loop <
      (24 / 25 : ℝ) * ρ₁_out)
    (hdir_eq : spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁) =
      (‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ : ℂ) * exp ((θ_dir : ℂ) * I))
    (hθd_lo : th₁.α_lo + Real.pi / 2 ≤ θ_dir) (hθd_hi : θ_dir ≤ th₁.α_hi - Real.pi / 2)
    (hθs : θ_start ∈ Ioo th₂.α_lo th₂.α_hi) (hθe : θ_end ∈ Ioo th₂.α_lo th₂.α_hi)
    (hstart :
      Y y₂ 2 + th₂.u_h ((Real.log ρ_loop : ℂ) + (θ_start : ℂ) * I) <
      Y y₁ 2 + th₁.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y₁)) θ_dir
        (spatialGraphProjection 0 1 (Y y₂) + (ρ_loop : ℂ) * exp ((θ_start : ℂ) * I)))) :
    Y y₂ 2 + th₂.u_h ((Real.log ρ_loop : ℂ) + (θ_end : ℂ) * I) <
    Y y₁ 2 + th₁.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y₁)) θ_dir
      (spatialGraphProjection 0 1 (Y y₂) + (ρ_loop : ℂ) * exp ((θ_end : ℂ) * I))) := by
  set y₁' : ℂ := spatialGraphProjection 0 1 (Y y₁)
  set y₂' : ℂ := spatialGraphProjection 0 1 (Y y₂)
  set d₀ : ℝ := ‖y₂' - y₁'‖
  have hρ_pos : 0 < ρ_loop := (by positivity : (0 : ℝ) < (25 / 24 : ℝ) * ρ₂_in).trans hρ_lo
  let φ₂ : ℝ → ℝ := fun t => (1 - t) * θ_start + t * θ_end
  let γ : ℝ → ℂ := fun t => y₂' + (ρ_loop : ℂ) * exp ((φ₂ t : ℂ) * I)
  let φ₁ : ℝ → ℝ := fun t => Complex.arg ((γ t - y₁') * exp (-((θ_dir : ℂ) * I))) + θ_dir
  have hγ_cont : ContinuousOn γ (Icc 0 1) :=
    (continuous_const.add (continuous_const.mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (by fun_prop : Continuous φ₂)).mul continuous_const)))).continuousOn
  have hφ₂_cont : ContinuousOn φ₂ (Icc 0 1) := by fun_prop
  have hnorm2 : ∀ t : ℝ, ‖γ t - y₂'‖ = ρ_loop := fun t => by
    dsimp only [γ]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, Complex.norm_exp]; simp
  have hrot_re : ∀ t : ℝ, d₀ - ρ_loop ≤ ((γ t - y₁') * exp (-((θ_dir : ℂ) * I))).re := fun t => by
    have hsplit : γ t - y₁' = (y₂' - y₁') + (ρ_loop : ℂ) * exp ((φ₂ t : ℂ) * I) := by dsimp only [γ]; ring
    rw [hsplit, add_mul, hdir_eq, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one,
      add_re, ofReal_re, mul_assoc, ← exp_add]
    have h1 : ‖(ρ_loop : ℂ) * exp ((φ₂ t : ℂ) * I + -((θ_dir : ℂ) * I))‖ = ρ_loop := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, Complex.norm_exp]; simp
    have h2 := abs_le.mp ((Complex.abs_re_le_norm _).trans h1.le)
    linarith only [h2.1]
  have hnorm1_lo : ∀ t : ℝ, d₀ - ρ_loop ≤ ‖γ t - y₁'‖ := fun t => by
    have hne : ‖exp (-((θ_dir : ℂ) * I))‖ = 1 := by rw [Complex.norm_exp]; simp
    have h1 : ‖γ t - y₁'‖ = ‖(γ t - y₁') * exp (-((θ_dir : ℂ) * I))‖ := by rw [norm_mul, hne, mul_one]
    rw [h1]; exact (hrot_re t).trans (Complex.re_le_norm _)
  have hnorm1_hi : ∀ t : ℝ, ‖γ t - y₁'‖ ≤ d₀ + ρ_loop := fun t => by
    have htri := norm_add_le (y₂' - y₁') (γ t - y₂')
    rw [show (y₂' - y₁') + (γ t - y₂') = γ t - y₁' by ring, hnorm2 t] at htri
    exact htri
  have hφ₁_cont : ContinuousOn φ₁ (Icc 0 1) := fun t _ => by
    have hc : Continuous (fun τ : ℝ => (γ τ - y₁') * exp (-((θ_dir : ℂ) * I))) :=
      (((continuous_const.add (continuous_const.mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (by fun_prop : Continuous φ₂)).mul continuous_const)))).sub
        continuous_const).mul continuous_const)
    have hslit : (γ t - y₁') * exp (-((θ_dir : ℂ) * I)) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (lt_of_lt_of_le (sub_pos.mpr hsmall) (hrot_re t)))
    exact (((Complex.continuousAt_arg hslit).comp (f := fun τ => (γ τ - y₁') * exp (-((θ_dir : ℂ) * I)))
      hc.continuousAt).add continuousAt_const).continuousWithinAt
  have hpolar1 : ∀ t : ℝ, γ t - y₁' = (‖γ t - y₁'‖ : ℂ) * exp ((φ₁ t : ℂ) * I) := fun t => by
    set ζ := (γ t - y₁') * exp (-((θ_dir : ℂ) * I))
    have hne_e : ‖exp (-((θ_dir : ℂ) * I))‖ = 1 := by rw [Complex.norm_exp]; simp
    have hnz : ‖ζ‖ = ‖γ t - y₁'‖ := by dsimp only [ζ]; rw [norm_mul, hne_e, mul_one]
    have h1 := Complex.norm_mul_exp_arg_mul_I ζ; rw [hnz] at h1
    have h2 : γ t - y₁' = ζ * exp ((θ_dir : ℂ) * I) := by
      dsimp only [ζ]; rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    calc γ t - y₁' = ζ * exp ((θ_dir : ℂ) * I) := h2
      _ = ((‖γ t - y₁'‖ : ℂ) * exp ((Complex.arg ζ : ℂ) * I)) * exp ((θ_dir : ℂ) * I) := by rw [h1]
      _ = (‖γ t - y₁'‖ : ℂ) * exp ((φ₁ t : ℂ) * I) := by
            rw [mul_assoc, ← exp_add]; congr 1; apply congrArg Complex.exp; dsimp only [φ₁]; push_cast; ring
  have hlog_eq : ∀ t : ℝ, thinSlabHalfLog y₁' θ_dir (γ t) =
      (Real.log ‖γ t - y₁'‖ : ℂ) + (φ₁ t : ℂ) * I := fun t => by
    have hne_e : ‖exp (-((θ_dir : ℂ) * I))‖ = 1 := by rw [Complex.norm_exp]; simp
    apply Complex.ext
    · simp [thinSlabHalfLog, Complex.log_re, hne_e]
    · simp [thinSlabHalfLog, φ₁, Complex.log_im]
  have hprop := thinSlab_tight_sheet_lt_propagate_arc d th₁ th₂ hρ₁_pos hρ₂_pos hγ_cont hφ₁_cont hφ₂_cont
    (fun t _ => by
      have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
        (Or.inl (lt_of_lt_of_le (sub_pos.mpr hsmall) (hrot_re t))))
      exact ⟨h1_lo.trans_le (hnorm1_lo t), (hnorm1_hi t).trans_lt h1_hi, hpolar1 t,
        ⟨by dsimp only [φ₁]; linarith only [harg.1, hθd_lo], by dsimp only [φ₁]; linarith only [harg.2, hθd_hi]⟩⟩)
    (fun t ht => ⟨by rw [hnorm2 t]; exact hρ_lo, by rw [hnorm2 t]; exact hρ_hi,
      by rw [hnorm2 t]; dsimp only [γ]; rw [add_sub_cancel_left],
      ⟨by
         dsimp only [φ₂]
         rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
         · linarith only [hθs.1]
         · nlinarith only [ht_pos, ht.2, hθs.1, hθe.1],
       by
         dsimp only [φ₂]
         rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
         · linarith only [hθs.2]
         · nlinarith only [ht_pos, ht.2, hθs.2, hθe.2]⟩⟩)
    (by
      have h0 := hlog_eq 0
      have hφ0 : φ₂ 0 = θ_start := by simp [φ₂]
      have hγ0 : γ 0 = y₂' + (ρ_loop : ℂ) * exp ((θ_start : ℂ) * I) := by simp [γ, hφ0]
      rw [hnorm2 0, hφ0, ← h0, hγ0]; exact hstart)
  have hres := hprop 1 (right_mem_Icc.mpr zero_le_one)
  have h1 := hlog_eq 1
  have hφ1 : φ₂ 1 = θ_end := by simp [φ₂]
  have hγ1 : γ 1 = y₂' + (ρ_loop : ℂ) * exp ((θ_end : ℂ) * I) := by simp [γ, hφ1]
  rw [hnorm2 1, hφ1, ← h1, hγ1] at hres
  exact hres

/-! ## 2. Two-small-circle full-band upgrade -/

/-- Helper: straight radial step along `e_out` (both angles constant) on `y₂' + r * e_out`. -/
private theorem thinSlab_tight_radial_outer_step
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {κ₁ κ₂ : M → ℝ} {y₁ y₂ : M} {T₁ T₂ : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ₁ Ψ₂ : ℂ → M} {u₁ u₂ : ℂ → ℝ} {ρ₁_in ρ₁_out α₁ ε₁ ρ₂_in ρ₂_out α₂ ε₂ : ℝ} {N₁ N₂ : ℕ}
    {mg₁ : AlmostFlatMultigraph (fun q => Y q - Y y₁) κ₁ T₁ Ψ₁ u₁ ρ₁_in ρ₁_out α₁ N₁ ε₁}
    {mg₂ : AlmostFlatMultigraph (fun q => Y q - Y y₂) κ₂ T₂ Ψ₂ u₂ ρ₂_in ρ₂_out α₂ N₂ ε₂}
    (th₁ : ThinSlabTightHorizData mg₁) (th₂ : ThinSlabTightHorizData mg₂)
    (hρ₁_pos : 0 < ρ₁_in) (hρ₂_pos : 0 < ρ₂_in)
    {e_out : ℂ} (he_norm : ‖e_out‖ = 1)
    (hy_e : spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁) =
      (‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ : ℂ) * e_out)
    {r_a r_b α₁_r α₂_r : ℝ}
    (ha2_lo : (25 / 24 : ℝ) * ρ₂_in < r_a) (ha2_hi : r_a < (24 / 25 : ℝ) * ρ₂_out)
    (hb2_lo : (25 / 24 : ℝ) * ρ₂_in < r_b) (hb2_hi : r_b < (24 / 25 : ℝ) * ρ₂_out)
    (ha1_lo : (25 / 24 : ℝ) * ρ₁_in < ‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ + r_a)
    (ha1_hi : ‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ + r_a < (24 / 25 : ℝ) * ρ₁_out)
    (hb1_lo : (25 / 24 : ℝ) * ρ₁_in < ‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ + r_b)
    (hb1_hi : ‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ + r_b < (24 / 25 : ℝ) * ρ₁_out)
    (hα₁ : α₁_r ∈ Ioo th₁.α_lo th₁.α_hi) (hα₂ : α₂_r ∈ Ioo th₂.α_lo th₂.α_hi)
    (hα₁_exp : exp ((α₁_r : ℂ) * I) = e_out) (hα₂_exp : exp ((α₂_r : ℂ) * I) = e_out)
    (hstart :
      Y y₂ 2 + th₂.u_h ((Real.log r_a : ℂ) + (α₂_r : ℂ) * I) <
      Y y₁ 2 + th₁.u_h ((Real.log (‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ + r_a) : ℂ) +
        (α₁_r : ℂ) * I)) :
    Y y₂ 2 + th₂.u_h ((Real.log r_b : ℂ) + (α₂_r : ℂ) * I) <
    Y y₁ 2 + th₁.u_h ((Real.log (‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ + r_b) : ℂ) +
      (α₁_r : ℂ) * I) := by
  set y₁' : ℂ := spatialGraphProjection 0 1 (Y y₁)
  set y₂' : ℂ := spatialGraphProjection 0 1 (Y y₂)
  set d₀ : ℝ := ‖y₂' - y₁'‖
  have hd₀_nn : 0 ≤ d₀ := norm_nonneg _
  let r_t : ℝ → ℝ := fun t => (1 - t) * r_a + t * r_b
  let γ : ℝ → ℂ := fun t => y₂' + (r_t t : ℂ) * e_out
  have hprop := thinSlab_tight_sheet_lt_propagate_arc d th₁ th₂ hρ₁_pos hρ₂_pos
    (γ := γ) (φ₁ := fun _ => α₁_r) (φ₂ := fun _ => α₂_r)
    ((continuous_const.add ((Complex.continuous_ofReal.comp (by fun_prop : Continuous r_t)).mul continuous_const)).continuousOn)
    continuousOn_const continuousOn_const
    (fun t ht => by
      have hlo : (25 / 24 : ℝ) * ρ₁_in < d₀ + r_t t := by
        dsimp only [r_t]; rcases eq_or_lt_of_le ht.1 with rfl | htp
        · linarith only [ha1_lo]
        · nlinarith only [htp, ht.2, ha1_lo, hb1_lo]
      have hhi : d₀ + r_t t < (24 / 25 : ℝ) * ρ₁_out := by
        dsimp only [r_t]; rcases eq_or_lt_of_le ht.1 with rfl | htp
        · linarith only [ha1_hi]
        · nlinarith only [htp, ht.2, ha1_hi, hb1_hi]
      have hpos : 0 < d₀ + r_t t := (by positivity : (0 : ℝ) < (25 / 24 : ℝ) * ρ₁_in).trans hlo
      have hsub : γ t - y₁' = ((d₀ + r_t t : ℝ) : ℂ) * e_out := by
        dsimp only [γ]; rw [show y₂' + (r_t t : ℂ) * e_out - y₁' = (y₂' - y₁') + (r_t t : ℂ) * e_out by ring, hy_e]
        push_cast; ring
      have hn : ‖γ t - y₁'‖ = d₀ + r_t t := by
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le, he_norm, mul_one]
      exact ⟨by rw [hn]; exact hlo, by rw [hn]; exact hhi, by rw [hn, hα₁_exp]; exact hsub, hα₁⟩)
    (fun t ht => by
      have hlo : (25 / 24 : ℝ) * ρ₂_in < r_t t := by
        dsimp only [r_t]; rcases eq_or_lt_of_le ht.1 with rfl | htp
        · linarith only [ha2_lo]
        · nlinarith only [htp, ht.2, ha2_lo, hb2_lo]
      have hhi : r_t t < (24 / 25 : ℝ) * ρ₂_out := by
        dsimp only [r_t]; rcases eq_or_lt_of_le ht.1 with rfl | htp
        · linarith only [ha2_hi]
        · nlinarith only [htp, ht.2, ha2_hi, hb2_hi]
      have hpos : 0 < r_t t := (by positivity : (0 : ℝ) < (25 / 24 : ℝ) * ρ₂_in).trans hlo
      have hsub : γ t - y₂' = (r_t t : ℂ) * e_out := by dsimp only [γ]; rw [add_sub_cancel_left]
      have hn : ‖γ t - y₂'‖ = r_t t := by
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le, he_norm, mul_one]
      exact ⟨by rw [hn]; exact hlo, by rw [hn]; exact hhi, by rw [hn, hα₂_exp]; exact hsub, hα₂⟩)
    (by
      have hr0 : r_t 0 = r_a := by simp [r_t]
      have hpos2 : 0 < r_a := (by positivity : (0 : ℝ) < (25 / 24 : ℝ) * ρ₂_in).trans ha2_lo
      have h0_1 : ‖γ 0 - y₁'‖ = d₀ + r_a := by
        have hsub : γ 0 - y₁' = ((d₀ + r_a : ℝ) : ℂ) * e_out := by
          dsimp only [γ]; rw [hr0, show y₂' + (r_a : ℂ) * e_out - y₁' = (y₂' - y₁') + (r_a : ℂ) * e_out by ring, hy_e]
          push_cast; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hd₀_nn, hpos2]), he_norm, mul_one]
      have h0_2 : ‖γ 0 - y₂'‖ = r_a := by
        dsimp only [γ]; rw [hr0, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos2.le, he_norm, mul_one]
      rw [h0_1, h0_2]; exact hstart)
  have hres := hprop 1 (right_mem_Icc.mpr zero_le_one)
  have hr1 : r_t 1 = r_b := by simp [r_t]
  have hpos2 : 0 < r_b := (by positivity : (0 : ℝ) < (25 / 24 : ℝ) * ρ₂_in).trans hb2_lo
  have h1_1 : ‖γ 1 - y₁'‖ = d₀ + r_b := by
    have hsub : γ 1 - y₁' = ((d₀ + r_b : ℝ) : ℂ) * e_out := by
      dsimp only [γ]; rw [hr1, show y₂' + (r_b : ℂ) * e_out - y₁' = (y₂' - y₁') + (r_b : ℂ) * e_out by ring, hy_e]
      push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hd₀_nn, hpos2]), he_norm, mul_one]
  have h1_2 : ‖γ 1 - y₂'‖ = r_b := by
    dsimp only [γ]; rw [hr1, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos2.le, he_norm, mul_one]
  rwa [h1_1, h1_2] at hres

/-- Helper: straight segment between `y₁' + ρ₁ * e_out` and `y₂' - ρ₂ * e_out` (both angles constant). -/
private theorem thinSlab_tight_inner_segment_step
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {κ₁ κ₂ : M → ℝ} {y₁ y₂ : M} {T₁ T₂ : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ₁ Ψ₂ : ℂ → M} {u₁ u₂ : ℂ → ℝ} {ρ₁_in ρ₁_out α₁ ε₁ ρ₂_in ρ₂_out α₂ ε₂ : ℝ} {N₁ N₂ : ℕ}
    {mg₁ : AlmostFlatMultigraph (fun q => Y q - Y y₁) κ₁ T₁ Ψ₁ u₁ ρ₁_in ρ₁_out α₁ N₁ ε₁}
    {mg₂ : AlmostFlatMultigraph (fun q => Y q - Y y₂) κ₂ T₂ Ψ₂ u₂ ρ₂_in ρ₂_out α₂ N₂ ε₂}
    (th₁ : ThinSlabTightHorizData mg₁) (th₂ : ThinSlabTightHorizData mg₂)
    (hρ₁_pos : 0 < ρ₁_in) (hρ₂_pos : 0 < ρ₂_in)
    {e_out : ℂ} (he_norm : ‖e_out‖ = 1)
    (hy_e : spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁) =
      (‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ : ℂ) * e_out)
    {r_a r_b α₁_r α₂_opp : ℝ}
    (ha1_lo : (25 / 24 : ℝ) * ρ₁_in < r_a) (ha1_hi : r_a < (24 / 25 : ℝ) * ρ₁_out)
    (hb1_lo : (25 / 24 : ℝ) * ρ₁_in < r_b) (hb1_hi : r_b < (24 / 25 : ℝ) * ρ₁_out)
    (ha2_lo : (25 / 24 : ℝ) * ρ₂_in < ‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ - r_a)
    (ha2_hi : ‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ - r_a < (24 / 25 : ℝ) * ρ₂_out)
    (hb2_lo : (25 / 24 : ℝ) * ρ₂_in < ‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ - r_b)
    (hb2_hi : ‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ - r_b < (24 / 25 : ℝ) * ρ₂_out)
    (hα₁ : α₁_r ∈ Ioo th₁.α_lo th₁.α_hi) (hα₂ : α₂_opp ∈ Ioo th₂.α_lo th₂.α_hi)
    (hα₁_exp : exp ((α₁_r : ℂ) * I) = e_out) (hα₂_exp : exp ((α₂_opp : ℂ) * I) = -e_out)
    (hstart :
      Y y₂ 2 + th₂.u_h ((Real.log (‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ - r_a) : ℂ) +
        (α₂_opp : ℂ) * I) <
      Y y₁ 2 + th₁.u_h ((Real.log r_a : ℂ) + (α₁_r : ℂ) * I)) :
    Y y₂ 2 + th₂.u_h ((Real.log (‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ - r_b) : ℂ) +
      (α₂_opp : ℂ) * I) <
    Y y₁ 2 + th₁.u_h ((Real.log r_b : ℂ) + (α₁_r : ℂ) * I) := by
  set y₁' : ℂ := spatialGraphProjection 0 1 (Y y₁)
  set y₂' : ℂ := spatialGraphProjection 0 1 (Y y₂)
  set d₀ : ℝ := ‖y₂' - y₁'‖
  let r_t : ℝ → ℝ := fun t => (1 - t) * r_a + t * r_b
  let γ : ℝ → ℂ := fun t => y₁' + (r_t t : ℂ) * e_out
  have hprop := thinSlab_tight_sheet_lt_propagate_arc d th₁ th₂ hρ₁_pos hρ₂_pos
    (γ := γ) (φ₁ := fun _ => α₁_r) (φ₂ := fun _ => α₂_opp)
    ((continuous_const.add ((Complex.continuous_ofReal.comp (by fun_prop : Continuous r_t)).mul continuous_const)).continuousOn)
    continuousOn_const continuousOn_const
    (fun t ht => by
      have hlo : (25 / 24 : ℝ) * ρ₁_in < r_t t := by
        dsimp only [r_t]; rcases eq_or_lt_of_le ht.1 with rfl | htp
        · linarith only [ha1_lo]
        · nlinarith only [htp, ht.2, ha1_lo, hb1_lo]
      have hhi : r_t t < (24 / 25 : ℝ) * ρ₁_out := by
        dsimp only [r_t]; rcases eq_or_lt_of_le ht.1 with rfl | htp
        · linarith only [ha1_hi]
        · nlinarith only [htp, ht.2, ha1_hi, hb1_hi]
      have hpos : 0 < r_t t := (by positivity : (0 : ℝ) < (25 / 24 : ℝ) * ρ₁_in).trans hlo
      have hsub : γ t - y₁' = (r_t t : ℂ) * e_out := by dsimp only [γ]; rw [add_sub_cancel_left]
      have hn : ‖γ t - y₁'‖ = r_t t := by
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le, he_norm, mul_one]
      exact ⟨by rw [hn]; exact hlo, by rw [hn]; exact hhi, by rw [hn, hα₁_exp]; exact hsub, hα₁⟩)
    (fun t ht => by
      have hlo : (25 / 24 : ℝ) * ρ₂_in < d₀ - r_t t := by
        dsimp only [r_t]; rcases eq_or_lt_of_le ht.1 with rfl | htp
        · linarith only [ha2_lo]
        · nlinarith only [htp, ht.2, ha2_lo, hb2_lo]
      have hhi : d₀ - r_t t < (24 / 25 : ℝ) * ρ₂_out := by
        dsimp only [r_t]; rcases eq_or_lt_of_le ht.1 with rfl | htp
        · linarith only [ha2_hi]
        · nlinarith only [htp, ht.2, ha2_hi, hb2_hi]
      have hpos : 0 < d₀ - r_t t := (by positivity : (0 : ℝ) < (25 / 24 : ℝ) * ρ₂_in).trans hlo
      have hsub : γ t - y₂' = ((d₀ - r_t t : ℝ) : ℂ) * (-e_out) := by
        dsimp only [γ]; rw [show y₁' + (r_t t : ℂ) * e_out - y₂' = (r_t t : ℂ) * e_out - (y₂' - y₁') by ring, hy_e]
        push_cast; ring
      have hn : ‖γ t - y₂'‖ = d₀ - r_t t := by
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le, norm_neg, he_norm, mul_one]
      exact ⟨by rw [hn]; exact hlo, by rw [hn]; exact hhi, by rw [hn, hα₂_exp]; exact hsub, hα₂⟩)
    (by
      have hr0 : r_t 0 = r_a := by simp [r_t]
      have hp1 : 0 < r_a := (by positivity : (0 : ℝ) < (25 / 24 : ℝ) * ρ₁_in).trans ha1_lo
      have hp2 : 0 < d₀ - r_a := (by positivity : (0 : ℝ) < (25 / 24 : ℝ) * ρ₂_in).trans ha2_lo
      have h0_1 : ‖γ 0 - y₁'‖ = r_a := by
        dsimp only [γ]; rw [hr0, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp1.le, he_norm, mul_one]
      have h0_2 : ‖γ 0 - y₂'‖ = d₀ - r_a := by
        have hsub : γ 0 - y₂' = ((d₀ - r_a : ℝ) : ℂ) * (-e_out) := by
          dsimp only [γ]; rw [hr0, show y₁' + (r_a : ℂ) * e_out - y₂' = (r_a : ℂ) * e_out - (y₂' - y₁') by ring, hy_e]
          push_cast; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp2.le, norm_neg, he_norm, mul_one]
      rw [h0_1, h0_2]; exact hstart)
  have hres := hprop 1 (right_mem_Icc.mpr zero_le_one)
  have hr1 : r_t 1 = r_b := by simp [r_t]
  have hp1 : 0 < r_b := (by positivity : (0 : ℝ) < (25 / 24 : ℝ) * ρ₁_in).trans hb1_lo
  have hp2 : 0 < d₀ - r_b := (by positivity : (0 : ℝ) < (25 / 24 : ℝ) * ρ₂_in).trans hb2_lo
  have h1_1 : ‖γ 1 - y₁'‖ = r_b := by
    dsimp only [γ]; rw [hr1, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp1.le, he_norm, mul_one]
  have h1_2 : ‖γ 1 - y₂'‖ = d₀ - r_b := by
    have hsub : γ 1 - y₂' = ((d₀ - r_b : ℝ) : ℂ) * (-e_out) := by
      dsimp only [γ]; rw [hr1, show y₁' + (r_b : ℂ) * e_out - y₂' = (r_b : ℂ) * e_out - (y₂' - y₁') by ring, hy_e]
      push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp2.le, norm_neg, he_norm, mul_one]
  rwa [h1_1, h1_2] at hres

/-- **Two-small-circle full-band upgrade**: upgrades a single ordered pair `(α₁₀, α₂₀)` at
`w_out = y₂' + r_out * e_out` to EVERY `α₁_r ∈ Ioo th₁.α_lo th₁.α_hi` and EVERY
`α₂_r ∈ Icc (th₂.α_lo + 2π) (th₂.α_hi - 2π)` (zero margin lost on `th₁`, using the safe-sign
half-circle return around `|z - y₂'| = ρ₂`!). -/
theorem thinSlab_tight_sheet_lt_wind_both_small_circles
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {κ₁ κ₂ : M → ℝ} {y₁ y₂ : M} {T₁ T₂ : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ₁ Ψ₂ : ℂ → M} {u₁ u₂ : ℂ → ℝ} {ρ₁_in ρ₁_out α₁ ε₁ ρ₂_in ρ₂_out α₂ ε₂ : ℝ} {N₁ N₂ : ℕ}
    {mg₁ : AlmostFlatMultigraph (fun q => Y q - Y y₁) κ₁ T₁ Ψ₁ u₁ ρ₁_in ρ₁_out α₁ N₁ ε₁}
    {mg₂ : AlmostFlatMultigraph (fun q => Y q - Y y₂) κ₂ T₂ Ψ₂ u₂ ρ₂_in ρ₂_out α₂ N₂ ε₂}
    (th₁ : ThinSlabTightHorizData mg₁) (th₂ : ThinSlabTightHorizData mg₂)
    (hρ₁_pos : 0 < ρ₁_in) (hρ₂_pos : 0 < ρ₂_in)
    {e_out : ℂ} {r_out ρ₁ ρ₂ α₁₀ α₂₀ : ℝ}
    (he_norm : ‖e_out‖ = 1)
    (hy_e : spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁) =
      (‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ : ℂ) * e_out)
    (hr_out_lo2 : (25 / 24 : ℝ) * ρ₂_in < r_out) (hr_out_hi2 : r_out < (24 / 25 : ℝ) * ρ₂_out)
    (hr_out_lo1 : (25 / 24 : ℝ) * ρ₁_in <
      ‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ + r_out)
    (hr_out_hi1 : ‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ + r_out <
      (24 / 25 : ℝ) * ρ₁_out)
    (hρ₁_lo : (25 / 24 : ℝ) * ρ₁_in < ρ₁) (hρ₁_hi : ρ₁ < (24 / 25 : ℝ) * ρ₁_out)
    (hρ₂_lo : (25 / 24 : ℝ) * ρ₂_in < ρ₂) (hρ₂_hi : ρ₂ < (24 / 25 : ℝ) * ρ₂_out)
    (hsep_sum : ρ₁ + ρ₂ ≤ ‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖)
    (h1_d_lo : (25 / 24 : ℝ) * ρ₁_in <
      ‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ - ρ₂)
    (h1_d_hi : ‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ + ρ₂ <
      (24 / 25 : ℝ) * ρ₁_out)
    (h2_d_lo : (25 / 24 : ℝ) * ρ₂_in <
      ‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ - ρ₁)
    (h2_d_hi : ‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ + ρ₁ <
      (24 / 25 : ℝ) * ρ₂_out)
    (hspan₁ : 4 * Real.pi < th₁.α_hi - th₁.α_lo)
    (hα₁₀_lo : th₁.α_lo + Real.pi / 2 ≤ α₁₀) (hα₁₀_hi : α₁₀ ≤ th₁.α_hi - Real.pi / 2)
    (hα₂₀ : α₂₀ ∈ Ioo th₂.α_lo th₂.α_hi)
    (hα₁₀_exp : exp ((α₁₀ : ℂ) * I) = e_out) (hα₂₀_exp : exp ((α₂₀ : ℂ) * I) = e_out)
    (hstart :
      Y y₂ 2 + th₂.u_h ((Real.log r_out : ℂ) + (α₂₀ : ℂ) * I) <
      Y y₁ 2 + th₁.u_h ((Real.log (‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ + r_out) : ℂ) +
        (α₁₀ : ℂ) * I)) :
    ∀ (α₁_r α₂_r : ℝ),
      α₁_r ∈ Ioo th₁.α_lo th₁.α_hi →
      α₂_r ∈ Icc (th₂.α_lo + 2 * Real.pi) (th₂.α_hi - 2 * Real.pi) →
      exp ((α₁_r : ℂ) * I) = e_out → exp ((α₂_r : ℂ) * I) = e_out →
      Y y₂ 2 + th₂.u_h ((Real.log r_out : ℂ) + (α₂_r : ℂ) * I) <
      Y y₁ 2 + th₁.u_h ((Real.log (‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ + r_out) : ℂ) +
        (α₁_r : ℂ) * I) := by
  intro α₁_r α₂_r hα₁_r hα₂_r hα₁_exp hα₂_exp
  set y₁' : ℂ := spatialGraphProjection 0 1 (Y y₁)
  set y₂' : ℂ := spatialGraphProjection 0 1 (Y y₂)
  set d₀ : ℝ := ‖y₂' - y₁'‖
  have hρ₁_p : 0 < ρ₁ := (by positivity : (0 : ℝ) < (25 / 24 : ℝ) * ρ₁_in).trans hρ₁_lo
  have hρ₂_p : 0 < ρ₂ := (by positivity : (0 : ℝ) < (25 / 24 : ℝ) * ρ₂_in).trans hρ₂_lo
  have hsmall₁ : ρ₁ < d₀ := by linarith only [hsep_sum, hρ₂_p]
  have hsmall₂ : ρ₂ < d₀ := by linarith only [hsep_sum, hρ₁_p]
  have hd₀_pos : 0 < d₀ := by linarith only [hsmall₁, hρ₁_p]
  -- Pick sign `sgn ∈ {-1, +1}` for the return half-circle `y₂' - ρ₂ e_out → y₂' + ρ₂ e_out` so `φ₁` stays in `Ioo th₁.α_lo th₁.α_hi`.
  set sgn : ℝ := if α₁_r < th₁.α_lo + Real.pi then -1 else 1
  set α₂_opp : ℝ := α₂_r - sgn * Real.pi
  have hα₂_opp_lo : th₂.α_lo + Real.pi / 2 ≤ α₂_opp := by
    dsimp only [α₂_opp, sgn]; split_ifs <;> linarith only [hα₂_r.1, Real.pi_pos]
  have hα₂_opp_hi : α₂_opp ≤ th₂.α_hi - Real.pi / 2 := by
    dsimp only [α₂_opp, sgn]; split_ifs <;> linarith only [hα₂_r.2, Real.pi_pos]
  have hα₂_opp_mem : α₂_opp ∈ Ioo th₂.α_lo th₂.α_hi :=
    ⟨by linarith only [hα₂_opp_lo, Real.pi_pos], by linarith only [hα₂_opp_hi, Real.pi_pos]⟩
  have hα₂_opp_exp : exp ((α₂_opp : ℂ) * I) = -e_out := by
    dsimp only [α₂_opp, sgn]
    split_ifs
    · rw [show ((α₂_r - -1 * Real.pi : ℝ) : ℂ) * I = (α₂_r : ℂ) * I + (Real.pi : ℂ) * I by push_cast; ring,
        exp_add, hα₂_exp, Complex.exp_pi_mul_I, mul_neg, mul_one]
    · rw [one_mul, show ((α₂_r - Real.pi : ℝ) : ℂ) * I = (α₂_r : ℂ) * I + -((Real.pi : ℂ) * I) by push_cast; ring,
        exp_add, hα₂_exp, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg, mul_one]
  -- Step 1: Radial inward from `r_out` to `ρ₂` at `(α₁₀, α₂₀)`.
  have hstep1 := thinSlab_tight_radial_outer_step d th₁ th₂ hρ₁_pos hρ₂_pos he_norm hy_e
    hr_out_lo2 hr_out_hi2 hρ₂_lo hρ₂_hi hr_out_lo1 hr_out_hi1 (by linarith only [h1_d_lo, hρ₂_p]) h1_d_hi
    ⟨by linarith only [hα₁₀_lo, Real.pi_pos], by linarith only [hα₁₀_hi, Real.pi_pos]⟩ hα₂₀
    hα₁₀_exp hα₂₀_exp hstart
  -- Step 2: Wind `th₂` around `|z - y₂'| = ρ₂` from `α₂₀` to `α₂_opp`.
  have hhl_pos : ∀ (r : ℝ), 0 < r →
      thinSlabHalfLog y₁' α₁₀ (y₂' + (r : ℂ) * e_out) = (Real.log (d₀ + r) : ℂ) + (α₁₀ : ℂ) * I := fun r hr => by
    have hsub : y₂' + (r : ℂ) * e_out - y₁' = ((d₀ + r : ℝ) : ℂ) * exp ((α₁₀ : ℂ) * I) := by
      rw [show y₂' + (r : ℂ) * e_out - y₁' = (y₂' - y₁') + (r : ℂ) * e_out by ring, hy_e, hα₁₀_exp]; push_cast; ring
    have hrot : (y₂' + (r : ℂ) * e_out - y₁') * exp (-((α₁₀ : ℂ) * I)) = ((d₀ + r : ℝ) : ℂ) := by
      rw [hsub, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    unfold thinSlabHalfLog; rw [hrot, ← Complex.ofReal_log (by linarith only [hd₀_pos, hr])]
  have hhl_neg : thinSlabHalfLog y₁' α₁₀ (y₂' + (ρ₂ : ℂ) * exp ((α₂_opp : ℂ) * I)) =
      (Real.log (d₀ - ρ₂) : ℂ) + (α₁₀ : ℂ) * I := by
    have hsub : y₂' + (ρ₂ : ℂ) * exp ((α₂_opp : ℂ) * I) - y₁' = ((d₀ - ρ₂ : ℝ) : ℂ) * exp ((α₁₀ : ℂ) * I) := by
      rw [hα₂_opp_exp, show y₂' + (ρ₂ : ℂ) * (-e_out) - y₁' = (y₂' - y₁') - (ρ₂ : ℂ) * e_out by ring, hy_e, hα₁₀_exp]
      push_cast; ring
    have hrot : (y₂' + (ρ₂ : ℂ) * exp ((α₂_opp : ℂ) * I) - y₁') * exp (-((α₁₀ : ℂ) * I)) = ((d₀ - ρ₂ : ℝ) : ℂ) := by
      rw [hsub, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    unfold thinSlabHalfLog; rw [hrot, ← Complex.ofReal_log (by linarith only [hsmall₂])]
  have hstep2 := thinSlab_tight_sheet_lt_wind_small_circle₂ d th₁ th₂ hρ₁_pos hρ₂_pos
    hρ₂_lo hρ₂_hi hsmall₂ h1_d_lo h1_d_hi (by rw [hα₁₀_exp]; exact hy_e) hα₁₀_lo hα₁₀_hi hα₂₀ hα₂_opp_mem
    (by rw [hα₂₀_exp, hhl_pos ρ₂ hρ₂_p]; exact hstep1)
  rw [hhl_neg] at hstep2
  -- Step 3: Straight segment `y₂' - ρ₂ e_out → y₁' + ρ₁ e_out` at constant angles `(α₁₀, α₂_opp)`.
  have hstep3 := thinSlab_tight_inner_segment_step d th₁ th₂ hρ₁_pos hρ₂_pos he_norm hy_e
    h1_d_lo (by linarith only [h1_d_hi, hρ₂_p]) hρ₁_lo hρ₁_hi
    (by rw [show d₀ - (d₀ - ρ₂) = ρ₂ by ring]; exact hρ₂_lo)
    (by rw [show d₀ - (d₀ - ρ₂) = ρ₂ by ring]; exact hρ₂_hi)
    h2_d_lo (by linarith only [h2_d_hi, hρ₁_p])
    ⟨by linarith only [hα₁₀_lo, Real.pi_pos], by linarith only [hα₁₀_hi, Real.pi_pos]⟩ hα₂_opp_mem
    hα₁₀_exp hα₂_opp_exp (by rwa [show d₀ - (d₀ - ρ₂) = ρ₂ by ring])
  -- Step 4: Wind `th₁` around `|z - y₁'| = ρ₁` from `α₁₀` to `α₁_r` (with `th₂` in half-plane `α₂_opp`).
  have hhl2_eq : thinSlabHalfLog y₂' α₂_opp (y₁' + (ρ₁ : ℂ) * e_out) =
      (Real.log (d₀ - ρ₁) : ℂ) + (α₂_opp : ℂ) * I := by
    have hsub : y₁' + (ρ₁ : ℂ) * e_out - y₂' = ((d₀ - ρ₁ : ℝ) : ℂ) * exp ((α₂_opp : ℂ) * I) := by
      rw [hα₂_opp_exp, show y₁' + (ρ₁ : ℂ) * e_out - y₂' = (ρ₁ : ℂ) * e_out - (y₂' - y₁') by ring, hy_e]
      push_cast; ring
    have hrot : (y₁' + (ρ₁ : ℂ) * e_out - y₂') * exp (-((α₂_opp : ℂ) * I)) = ((d₀ - ρ₁ : ℝ) : ℂ) := by
      rw [hsub, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    unfold thinSlabHalfLog; rw [hrot, ← Complex.ofReal_log (by linarith only [hsmall₁])]
  have hdir2 : exp ((α₂_opp : ℂ) * I) = (y₁' - y₂') / (‖y₁' - y₂'‖ : ℂ) := by
    have hn : ‖y₁' - y₂'‖ = d₀ := norm_sub_rev y₁' y₂'
    have hd₀_ne : (d₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd₀_pos.ne'
    rw [hn, hα₂_opp_exp, show y₁' - y₂' = -(y₂' - y₁') by ring, hy_e]
    field_simp [hd₀_ne]
  have hstep4 := thinSlab_tight_sheet_lt_wind_small_circle d th₁ th₂ hρ₁_pos hρ₂_pos
    (θ_start := α₁₀) (θ_end := α₁_r) (θ_dir := α₂_opp)
    hρ₁_lo hρ₁_hi (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev])
    ⟨by linarith only [hα₁₀_lo, Real.pi_pos], by linarith only [hα₁₀_hi, Real.pi_pos]⟩ hα₁_r
    hα₂_opp_lo hα₂_opp_hi hdir2
    (by dsimp only; rw [hα₁₀_exp, hhl2_eq]; exact hstep3)
  dsimp only at hstep4
  rw [hα₁_exp, hhl2_eq] at hstep4
  -- Step 5: Straight segment back `y₁' + ρ₁ e_out → y₂' - ρ₂ e_out` at constant angles `(α₁_r, α₂_opp)`.
  have hstep5 := thinSlab_tight_inner_segment_step d th₁ th₂ hρ₁_pos hρ₂_pos he_norm hy_e
    hρ₁_lo hρ₁_hi h1_d_lo (by linarith only [h1_d_hi, hρ₂_p])
    h2_d_lo (by linarith only [h2_d_hi, hρ₁_p])
    (by rw [show d₀ - (d₀ - ρ₂) = ρ₂ by ring]; exact hρ₂_lo)
    (by rw [show d₀ - (d₀ - ρ₂) = ρ₂ by ring]; exact hρ₂_hi)
    hα₁_r hα₂_opp_mem hα₁_exp hα₂_opp_exp hstep4
  rw [show d₀ - (d₀ - ρ₂) = ρ₂ by ring] at hstep5
  -- Step 6: Safe-sign half-circle return `y₂' - ρ₂ e_out → y₂' + ρ₂ e_out` (`φ₂ : α₂_opp → α₂_r`).
  let φ₂_ret : ℝ → ℝ := fun t => α₂_opp + t * (sgn * Real.pi)
  let γ_ret : ℝ → ℂ := fun t => y₂' + (ρ₂ : ℂ) * exp ((φ₂_ret t : ℂ) * I)
  let z_ret : ℝ → ℂ := fun t => (d₀ : ℂ) - (ρ₂ : ℂ) * exp (((t * (sgn * Real.pi) : ℝ) : ℂ) * I)
  have hγ_sub1 : ∀ t : ℝ, γ_ret t - y₁' = z_ret t * e_out := fun t => by
    dsimp only [γ_ret, z_ret, φ₂_ret]
    rw [show y₂' + (ρ₂ : ℂ) * exp (((α₂_opp + t * (sgn * Real.pi) : ℝ) : ℂ) * I) - y₁' =
      (y₂' - y₁') + (ρ₂ : ℂ) * exp (((α₂_opp + t * (sgn * Real.pi) : ℝ) : ℂ) * I) by ring, hy_e]
    rw [show ((α₂_opp + t * (sgn * Real.pi) : ℝ) : ℂ) * I =
      (α₂_opp : ℂ) * I + ((t * (sgn * Real.pi) : ℝ) : ℂ) * I by push_cast; ring, exp_add, hα₂_opp_exp]
    ring
  have hz_re : ∀ t : ℝ, d₀ - ρ₂ ≤ (z_ret t).re := fun t => by
    dsimp only [z_ret]; simp only [sub_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
    nlinarith [Real.cos_le_one (t * (sgn * Real.pi)), hρ₂_p]
  have hnorm_ret1 : ∀ t : ℝ, d₀ - ρ₂ ≤ ‖γ_ret t - y₁'‖ ∧ ‖γ_ret t - y₁'‖ ≤ d₀ + ρ₂ := fun t => by
    have hn : ‖γ_ret t - y₁'‖ = ‖z_ret t‖ := by rw [hγ_sub1 t, norm_mul, he_norm, mul_one]
    rw [hn]; refine ⟨(hz_re t).trans (Complex.re_le_norm _), ?_⟩
    dsimp only [z_ret]
    have htri := norm_sub_le (d₀ : ℂ) ((ρ₂ : ℂ) * exp (((t * (sgn * Real.pi) : ℝ) : ℂ) * I))
    rw [Complex.norm_real, Real.norm_of_nonneg hd₀_pos.le, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ₂_p.le, Complex.norm_exp] at htri
    simpa using htri
  let φ₁_ret : ℝ → ℝ := fun t => α₁_r + Complex.arg (z_ret t)
  have hstep6 : Y y₂ 2 + th₂.u_h ((Real.log ρ₂ : ℂ) + (α₂_r : ℂ) * I) <
      Y y₁ 2 + th₁.u_h ((Real.log (d₀ + ρ₂) : ℂ) + (α₁_r : ℂ) * I) := by
    have hγc : Continuous γ_ret := continuous_const.add (continuous_const.mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (by fun_prop : Continuous φ₂_ret)).mul continuous_const)))
    have hzc : Continuous z_ret := continuous_const.sub (continuous_const.mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (by fun_prop : Continuous fun t => t * (sgn * Real.pi))).mul continuous_const)))
    have hφ₁c : ContinuousOn φ₁_ret (Icc 0 1) := fun t _ => by
      have hslit := Complex.mem_slitPlane_iff.mpr (Or.inl (lt_of_lt_of_le (sub_pos.mpr hsmall₂) (hz_re t)))
      exact (continuousAt_const.add ((Complex.continuousAt_arg hslit).comp (f := z_ret) hzc.continuousAt)).continuousWithinAt
    have hprop6 := thinSlab_tight_sheet_lt_propagate_arc d th₁ th₂ hρ₁_pos hρ₂_pos
      (γ := γ_ret) (φ₁ := φ₁_ret) (φ₂ := φ₂_ret) hγc.continuousOn hφ₁c (by fun_prop)
      (fun t ht => by
        have hbd := hnorm_ret1 t
        have hn : ‖γ_ret t - y₁'‖ = ‖z_ret t‖ := by rw [hγ_sub1 t, norm_mul, he_norm, mul_one]
        have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
          (Or.inl (lt_of_lt_of_le (sub_pos.mpr hsmall₂) (hz_re t))))
        have hpol : γ_ret t - y₁' = (‖γ_ret t - y₁'‖ : ℂ) * exp ((φ₁_ret t : ℂ) * I) := by
          rw [hn, hγ_sub1 t]; calc
            z_ret t * e_out = ((‖z_ret t‖ : ℂ) * exp ((Complex.arg (z_ret t) : ℂ) * I)) * exp ((α₁_r : ℂ) * I) := by
              rw [Complex.norm_mul_exp_arg_mul_I (z_ret t), hα₁_exp]
            _ = (‖z_ret t‖ : ℂ) * exp ((φ₁_ret t : ℂ) * I) := by
              rw [mul_assoc, ← exp_add]; congr 1; apply congrArg Complex.exp; dsimp only [φ₁_ret]; push_cast; ring
        have hφ₁_in : φ₁_ret t ∈ Ioo th₁.α_lo th₁.α_hi := by
          by_cases hlow : α₁_r < th₁.α_lo + Real.pi
          · have hs1 : sgn = -1 := by dsimp only [sgn]; rw [ite_eq_left_iff]; intro h; exact absurd hlow h
            have hsin : 0 ≤ Real.sin (t * Real.pi) :=
              Real.sin_nonneg_of_mem_Icc ⟨by nlinarith only [ht.1, Real.pi_pos], by nlinarith only [ht.2, Real.pi_pos]⟩
            have him_nn : 0 ≤ (z_ret t).im := by
              dsimp only [z_ret]
              rw [hs1, show t * (-1 * Real.pi) = -(t * Real.pi) by ring]
              simp only [sub_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_sub,
                Complex.exp_ofReal_mul_I_im, Real.sin_neg]
              nlinarith only [hsin, hρ₂_p]
            have harg_nn : 0 ≤ Complex.arg (z_ret t) := Complex.arg_nonneg_iff.mpr him_nn
            exact ⟨by dsimp only [φ₁_ret]; linarith only [hα₁_r.1, harg_nn],
              by dsimp only [φ₁_ret]; linarith only [hlow, harg.2, hspan₁, Real.pi_pos]⟩
          · push Not at hlow
            have hs1 : sgn = 1 := by dsimp only [sgn]; rw [ite_eq_right_iff]; intro h; exact absurd h (not_lt.mpr hlow)
            have hsin : 0 ≤ Real.sin (t * Real.pi) :=
              Real.sin_nonneg_of_mem_Icc ⟨by nlinarith only [ht.1, Real.pi_pos], by nlinarith only [ht.2, Real.pi_pos]⟩
            have him_np : (z_ret t).im ≤ 0 := by
              dsimp only [z_ret]
              rw [hs1, one_mul]
              simp only [sub_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_sub,
                Complex.exp_ofReal_mul_I_im]
              nlinarith only [hsin, hρ₂_p]
            have harg_np : Complex.arg (z_ret t) ≤ 0 := by
              rcases eq_or_lt_of_le him_np with h0 | hneg
              · rw [Complex.arg_eq_zero_iff.mpr ⟨(lt_of_lt_of_le (sub_pos.mpr hsmall₂) (hz_re t)).le, h0⟩]
              · exact (Complex.arg_neg_iff.mpr hneg).le
            exact ⟨by dsimp only [φ₁_ret]; linarith only [hlow, harg.1, Real.pi_pos],
              by dsimp only [φ₁_ret]; linarith only [hα₁_r.2, harg_np]⟩
        exact ⟨h1_d_lo.trans_le hbd.1, hbd.2.trans_lt h1_d_hi, hpol, hφ₁_in⟩)
      (fun t ht => by
        have hsub : γ_ret t - y₂' = (ρ₂ : ℂ) * exp ((φ₂_ret t : ℂ) * I) := by dsimp only [γ_ret]; rw [add_sub_cancel_left]
        have hn : ‖γ_ret t - y₂'‖ = ρ₂ := by rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ₂_p.le, Complex.norm_exp]; simp
        have hφ₂_in : φ₂_ret t ∈ Ioo th₂.α_lo th₂.α_hi := by
          dsimp only [φ₂_ret, α₂_opp, sgn]; split_ifs
          · exact ⟨by nlinarith only [ht.1, ht.2, hα₂_r.1, Real.pi_pos], by nlinarith only [ht.1, ht.2, hα₂_r.2, Real.pi_pos]⟩
          · exact ⟨by nlinarith only [ht.1, ht.2, hα₂_r.1, Real.pi_pos], by nlinarith only [ht.1, ht.2, hα₂_r.2, Real.pi_pos]⟩
        exact ⟨by rw [hn]; exact hρ₂_lo, by rw [hn]; exact hρ₂_hi, by rw [hn]; exact hsub, hφ₂_in⟩)
      (by
        have hz0 : z_ret 0 = ((d₀ - ρ₂ : ℝ) : ℂ) := by
          dsimp only [z_ret]; simp only [zero_mul, ofReal_zero, exp_zero, mul_one]; push_cast; ring
        have h0_1 : ‖γ_ret 0 - y₁'‖ = d₀ - ρ₂ := by
          rw [hγ_sub1 0, hz0, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hsmall₂]), he_norm, mul_one]
        have h0_2 : ‖γ_ret 0 - y₂'‖ = ρ₂ := by
          dsimp only [γ_ret]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ₂_p.le, Complex.norm_exp]; simp
        have ha0 : φ₁_ret 0 = α₁_r := by
          dsimp only [φ₁_ret]; rw [hz0, Complex.arg_ofReal_of_nonneg (by linarith only [hsmall₂]), add_zero]
        have hb0 : φ₂_ret 0 = α₂_opp := by simp [φ₂_ret]
        rw [h0_1, h0_2, ha0, hb0]; exact hstep5)
    have hres := hprop6 1 (right_mem_Icc.mpr zero_le_one)
    have hz1 : z_ret 1 = ((d₀ + ρ₂ : ℝ) : ℂ) := by
      dsimp only [z_ret]; simp only [one_mul]
      have hexp : exp (((sgn * Real.pi : ℝ) : ℂ) * I) = -1 := by
        dsimp only [sgn]; split_ifs
        · rw [show ((-1 * Real.pi : ℝ) : ℂ) * I = -((Real.pi : ℂ) * I) by push_cast; ring,
            Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
        · rw [one_mul, Complex.exp_pi_mul_I]
      rw [hexp]; push_cast; ring
    have h1_1 : ‖γ_ret 1 - y₁'‖ = d₀ + ρ₂ := by
      rw [hγ_sub1 1, hz1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hd₀_pos, hρ₂_p]), he_norm, mul_one]
    have h1_2 : ‖γ_ret 1 - y₂'‖ = ρ₂ := by
      dsimp only [γ_ret]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ₂_p.le, Complex.norm_exp]; simp
    have ha1 : φ₁_ret 1 = α₁_r := by
      dsimp only [φ₁_ret]; rw [hz1, Complex.arg_ofReal_of_nonneg (by linarith only [hd₀_pos, hρ₂_p]), add_zero]
    have hb1 : φ₂_ret 1 = α₂_r := by dsimp only [φ₂_ret, α₂_opp]; ring
    rwa [h1_1, h1_2, ha1, hb1] at hres
  -- Step 7: Radial outward back from `ρ₂` to `r_out` at `(α₁_r, α₂_r)`.
  exact thinSlab_tight_radial_outer_step d th₁ th₂ hρ₁_pos hρ₂_pos he_norm hy_e
    hρ₂_lo hρ₂_hi hr_out_lo2 hr_out_hi2 (by linarith only [h1_d_lo, hρ₂_p]) h1_d_hi hr_out_lo1 hr_out_hi1
    hα₁_r ⟨by linarith only [hα₂_r.1, Real.pi_pos], by linarith only [hα₂_r.2, Real.pi_pos]⟩
    hα₁_exp hα₂_exp hstep6

/-! ## 3. Big-circle `±4π` shift upgrade -/

/-- **Big-circle `±4π` shift upgrade**: when ordering holds at `w_out = y₂' + r_out * e_out`
for all `α₁_r ∈ Icc (th₁.α_lo + 4π) (th₁.α_hi - 4π)` and all `α₂_r ∈ Ioo th₂.α_lo th₂.α_hi`,
winds `(φ₁, φ₂)` together by `0` or `±4π` around the big circle `|z - y₁'| = d₀ + r_out` to get
ordering for ALL `α₁_r ∈ Ioo th₁.α_lo th₁.α_hi` and ALL `α₂_r ∈ Icc (th₂.α_lo + 5π) (th₂.α_hi - 5π)`. -/
theorem thinSlab_tight_sheet_lt_wind_big_circle_shifts
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {κ₁ κ₂ : M → ℝ} {y₁ y₂ : M} {T₁ T₂ : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ₁ Ψ₂ : ℂ → M} {u₁ u₂ : ℂ → ℝ} {ρ₁_in ρ₁_out α₁ ε₁ ρ₂_in ρ₂_out α₂ ε₂ : ℝ} {N₁ N₂ : ℕ}
    {mg₁ : AlmostFlatMultigraph (fun q => Y q - Y y₁) κ₁ T₁ Ψ₁ u₁ ρ₁_in ρ₁_out α₁ N₁ ε₁}
    {mg₂ : AlmostFlatMultigraph (fun q => Y q - Y y₂) κ₂ T₂ Ψ₂ u₂ ρ₂_in ρ₂_out α₂ N₂ ε₂}
    (th₁ : ThinSlabTightHorizData mg₁) (th₂ : ThinSlabTightHorizData mg₂)
    (hρ₁_pos : 0 < ρ₁_in) (hρ₂_pos : 0 < ρ₂_in)
    {e_out : ℂ} {r_out : ℝ}
    (he_norm : ‖e_out‖ = 1)
    (hy_e : spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁) =
      (‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ : ℂ) * e_out)
    (hr_out_lo2 : (25 / 24 : ℝ) * ρ₂_in < r_out)
    (hr_out_hi2 : 2 * ‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ + r_out <
      (24 / 25 : ℝ) * ρ₂_out)
    (hr_out_lo1 : (25 / 24 : ℝ) * ρ₁_in <
      ‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ + r_out)
    (hr_out_hi1 : ‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ + r_out <
      (24 / 25 : ℝ) * ρ₁_out)
    (hspan₁ : 12 * Real.pi < th₁.α_hi - th₁.α_lo)
    (hmid_lt : ∀ (α₁_r α₂_r : ℝ),
      α₁_r ∈ Icc (th₁.α_lo + 4 * Real.pi) (th₁.α_hi - 4 * Real.pi) →
      α₂_r ∈ Ioo th₂.α_lo th₂.α_hi →
      exp ((α₁_r : ℂ) * I) = e_out → exp ((α₂_r : ℂ) * I) = e_out →
      Y y₂ 2 + th₂.u_h ((Real.log r_out : ℂ) + (α₂_r : ℂ) * I) <
      Y y₁ 2 + th₁.u_h ((Real.log (‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ + r_out) : ℂ) +
        (α₁_r : ℂ) * I)) :
    ∀ (α₁_r α₂_r : ℝ),
      α₁_r ∈ Ioo th₁.α_lo th₁.α_hi →
      α₂_r ∈ Icc (th₂.α_lo + 5 * Real.pi) (th₂.α_hi - 5 * Real.pi) →
      exp ((α₁_r : ℂ) * I) = e_out → exp ((α₂_r : ℂ) * I) = e_out →
      Y y₂ 2 + th₂.u_h ((Real.log r_out : ℂ) + (α₂_r : ℂ) * I) <
      Y y₁ 2 + th₁.u_h ((Real.log (‖spatialGraphProjection 0 1 (Y y₂) - spatialGraphProjection 0 1 (Y y₁)‖ + r_out) : ℂ) +
        (α₁_r : ℂ) * I) := by
  intro α₁_r α₂_r hα₁_r hα₂_r hα₁_exp hα₂_exp
  set y₁' : ℂ := spatialGraphProjection 0 1 (Y y₁)
  set y₂' : ℂ := spatialGraphProjection 0 1 (Y y₂)
  set d₀ : ℝ := ‖y₂' - y₁'‖
  have hd₀_nn : 0 ≤ d₀ := norm_nonneg _
  have hr_pos : 0 < r_out := (by positivity : (0 : ℝ) < (25 / 24 : ℝ) * ρ₂_in).trans hr_out_lo2
  set ρ_loop : ℝ := d₀ + r_out
  have hbig : d₀ < ρ_loop := by dsimp only [ρ_loop]; linarith only [hr_pos]
  have hhl_at : ∀ (θ : ℝ), exp ((θ : ℂ) * I) = e_out →
      thinSlabHalfLog y₂' θ (y₁' + (ρ_loop : ℂ) * exp ((θ : ℂ) * I)) =
        (Real.log r_out : ℂ) + (θ : ℂ) * I := fun θ hθ => by
    have hsub : y₁' + (ρ_loop : ℂ) * exp ((θ : ℂ) * I) - y₂' = (r_out : ℂ) * exp ((θ : ℂ) * I) := by
      rw [hθ, show y₁' + (ρ_loop : ℂ) * e_out - y₂' = (ρ_loop : ℂ) * e_out - (y₂' - y₁') by ring, hy_e]
      dsimp only [ρ_loop]; push_cast; ring
    have hrot : (y₁' + (ρ_loop : ℂ) * exp ((θ : ℂ) * I) - y₂') * exp (-((θ : ℂ) * I)) = (r_out : ℂ) := by
      rw [hsub, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    unfold thinSlabHalfLog; rw [hrot, ← Complex.ofReal_log hr_pos.le]
  have hshift : ∀ (m : ℤ),
      α₁_r + 2 * Real.pi * (m : ℝ) ∈ Icc (th₁.α_lo + 4 * Real.pi) (th₁.α_hi - 4 * Real.pi) →
      α₂_r + 2 * Real.pi * (m : ℝ) ∈ Ioo (th₂.α_lo + Real.pi / 2) (th₂.α_hi - Real.pi / 2) →
      Y y₂ 2 + th₂.u_h ((Real.log r_out : ℂ) + (α₂_r : ℂ) * I) <
      Y y₁ 2 + th₁.u_h ((Real.log ρ_loop : ℂ) + (α₁_r : ℂ) * I) := by
    intro m hm1 hm2
    have h12_exp : exp (((α₁_r + 2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * I) = e_out := by
      rw [show ((α₁_r + 2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * I = (α₁_r : ℂ) * I + (m : ℂ) * (2 * Real.pi * I) by push_cast; ring,
        exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hα₁_exp]
    have h22_exp : exp (((α₂_r + 2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * I) = e_out := by
      rw [show ((α₂_r + 2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * I = (α₂_r : ℂ) * I + (m : ℂ) * (2 * Real.pi * I) by push_cast; ring,
        exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hα₂_exp]
    have hexp_diff : exp (((α₂_r - α₁_r : ℝ) : ℂ) * I) = 1 := by
      rw [show ((α₂_r - α₁_r : ℝ) : ℂ) * I = (α₂_r : ℂ) * I + -((α₁_r : ℂ) * I) by push_cast; ring,
        exp_add, hα₂_exp, Complex.exp_neg, hα₁_exp, mul_inv_cancel₀ (by intro h0; rw [h0, norm_zero] at he_norm; norm_num at he_norm)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_diff
    have hk_eq : α₂_r = α₁_r + 2 * Real.pi * (k : ℝ) := by
      have him := congrArg Complex.im hk
      simp only [mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, add_zero,
        intCast_re, intCast_im, re_ofNat, im_ofNat, zero_mul, sub_zero] at him
      linarith only [him]
    have hbase := hmid_lt (α₁_r + 2 * Real.pi * (m : ℝ)) (α₂_r + 2 * Real.pi * (m : ℝ)) hm1
      ⟨by linarith only [hm2.1, Real.pi_pos], by linarith only [hm2.2, Real.pi_pos]⟩ h12_exp h22_exp
    have hres := thinSlab_tight_sheet_lt_wind_big_circle d th₁ th₂ hρ₁_pos hρ₂_pos
      (θ_start := α₁_r + 2 * Real.pi * (m : ℝ)) (θ_end := α₁_r) (k := k)
      hr_out_lo1 hr_out_hi1 (by rwa [norm_sub_rev])
      (by rw [norm_sub_rev]; dsimp only [ρ_loop]; linarith only [hr_out_lo2])
      (by rw [norm_sub_rev]; dsimp only [ρ_loop]; linarith only [hr_out_hi2])
      ⟨by linarith only [hm1.1, Real.pi_pos], by linarith only [hm1.2, Real.pi_pos]⟩ hα₁_r
      (by linarith only [hk_eq, hm2.1]) (by linarith only [hk_eq, hm2.2])
      (by linarith only [hk_eq, hα₂_r.1, Real.pi_pos]) (by linarith only [hk_eq, hα₂_r.2, Real.pi_pos])
      (by
        dsimp only
        have hrew : α₁_r + 2 * Real.pi * (m : ℝ) + 2 * Real.pi * (k : ℝ) = α₂_r + 2 * Real.pi * (m : ℝ) := by linarith only [hk_eq]
        rw [hrew, h12_exp, ← h22_exp, hhl_at _ h22_exp]; exact hbase)
    dsimp only at hres
    rw [← hk_eq, hα₁_exp, ← hα₂_exp, hhl_at _ hα₂_exp] at hres
    exact hres
  by_cases hlo : α₁_r < th₁.α_lo + 4 * Real.pi
  · exact hshift 2
      ⟨by push_cast; linarith only [hα₁_r.1, Real.pi_pos], by push_cast; linarith only [hlo, hspan₁, Real.pi_pos]⟩
      ⟨by push_cast; linarith only [hα₂_r.1, Real.pi_pos], by push_cast; linarith only [hα₂_r.2, Real.pi_pos]⟩
  · push Not at hlo
    by_cases hhi : th₁.α_hi - 4 * Real.pi < α₁_r
    · exact hshift (-2)
        ⟨by push_cast; linarith only [hhi, hspan₁, Real.pi_pos], by push_cast; linarith only [hα₁_r.2, Real.pi_pos]⟩
        ⟨by push_cast; linarith only [hα₂_r.1, Real.pi_pos], by push_cast; linarith only [hα₂_r.2, Real.pi_pos]⟩
    · push Not at hhi
      exact hmid_lt α₁_r α₂_r ⟨hlo, hhi⟩
        ⟨by linarith only [hα₂_r.1, Real.pi_pos], by linarith only [hα₂_r.2, Real.pi_pos]⟩ hα₁_exp hα₂_exp

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_tight_sheet_lt_wind_small_circle₂
#print axioms TwoAxisHelicoid.thinSlab_tight_sheet_lt_wind_both_small_circles
#print axioms TwoAxisHelicoid.thinSlab_tight_sheet_lt_wind_big_circle_shifts
