import TwoAxisHelicoid.ThinSlabPropII13TightRegraph

/-!
# Arc propagation and circle-winding sheet ordering for CM IV Prop II.1.3 nesting

Provides the elementary horizontal-graph propagation primitives on `ThinSlabTightHorizData`:

1. `thinSlab_tight_sheet_lt_propagate_arc`: propagates strict vertical ordering `g₂ < g₁` along
   ANY continuous curve `γ : [0, 1] → ℂ` with continuous angle lifts `φ₁, φ₂ : [0, 1] → ℝ` inside
   the tight horizontal domains of `th₁` and `th₂`.
2. `thinSlab_tight_sheet_lt_wind_small_circle`: winds `φ₁` arbitrarily along a circle around `y₁'`
   of radius `ρ_loop < ‖y₂' - y₁'‖` with an explicit zero-winding `Complex.arg` lift for `φ₂`.
3. `thinSlab_tight_sheet_lt_wind_big_circle`: winds `φ₁` along a circle around `y₁'` of radius
   `ρ_loop > ‖y₂' - y₁'‖` with an explicit winding-1 `Complex.arg` lift for `φ₂`.
4. `thinSlab_tight_sheet_lt_halfAnnulus_segment`: propagates `g₂ < g₁` along a straight segment
   staying in both open half-annuli.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

/-! ## 1. General arc propagation of strict sheet ordering -/

/-- Helper: if `exp ((Real.log ‖z‖ : ℂ) + (φ : ℂ) * I) = z` and `(z * exp (-(φ₀ * I))).re > 0`
with `|φ - φ₀| < π / 2`, then `thinSlabHalfLog` at `φ₀` equals `(Real.log ‖z‖ : ℂ) + (φ : ℂ) * I`. -/
private theorem thinSlab_halfLog_eq_polar_of_close {z : ℂ} {φ φ₀ : ℝ}
    (hz_eq : z = (‖z‖ : ℂ) * exp ((φ : ℂ) * I))
    (hre : 0 < (z * exp (-((φ₀ : ℂ) * I))).re)
    (hclose : |φ - φ₀| < Real.pi / 2) :
    Complex.log (z * exp (-((φ₀ : ℂ) * I))) + (φ₀ : ℂ) * I =
      (Real.log ‖z‖ : ℂ) + (φ : ℂ) * I := by
  have hζ_ne : z * exp (-((φ₀ : ℂ) * I)) ≠ 0 := by
    intro h0; rw [h0, zero_re] at hre; exact lt_irrefl 0 hre
  have hz_ne : z ≠ 0 := fun h0 => hζ_ne (by simp [h0])
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hexp_eq : exp (Complex.log (z * exp (-((φ₀ : ℂ) * I))) + (φ₀ : ℂ) * I) =
      exp ((Real.log ‖z‖ : ℂ) + (φ : ℂ) * I) := by
    rw [exp_add, Complex.exp_log hζ_ne, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one,
      exp_add, ← Complex.ofReal_exp, Real.exp_log hnorm_pos, ← hz_eq]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
  have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))
  have hcl := abs_lt.mp hclose
  have him_eq : (Complex.arg (z * exp (-((φ₀ : ℂ) * I))) + φ₀) - φ = (k : ℝ) * (2 * Real.pi) := by
    have h1 := congrArg Complex.im hk
    simp only [add_im, Complex.log_im, mul_im, mul_re, intCast_re, intCast_im, ofReal_re, ofReal_im,
      re_ofNat, im_ofNat, I_re, I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add] at h1
    linarith only [h1]
  have hk_lt : |(k : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith only [him_eq, harg.1, harg.2, hcl.1, hcl.2, Real.pi_pos]
  have hk0 : k = 0 := by
    by_contra hne
    have hge : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    linarith only [hk_lt, hge]
  subst hk0; simpa using hk

/-- **General arc propagation of strict horizontal sheet ordering (`g₂ < g₁`)** along any
continuous curve `γ : [0, 1] → ℂ` with continuous angle lifts `φ₁, φ₂ : [0, 1] → ℝ` inside the
tight horizontal domains of `th₁` and `th₂`. -/
theorem thinSlab_tight_sheet_lt_propagate_arc
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {κ₁ κ₂ : M → ℝ} {y₁ y₂ : M} {T₁ T₂ : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ₁ Ψ₂ : ℂ → M} {u₁ u₂ : ℂ → ℝ} {ρ₁_in ρ₁_out α₁ ε₁ ρ₂_in ρ₂_out α₂ ε₂ : ℝ} {N₁ N₂ : ℕ}
    {mg₁ : AlmostFlatMultigraph (fun q => Y q - Y y₁) κ₁ T₁ Ψ₁ u₁ ρ₁_in ρ₁_out α₁ N₁ ε₁}
    {mg₂ : AlmostFlatMultigraph (fun q => Y q - Y y₂) κ₂ T₂ Ψ₂ u₂ ρ₂_in ρ₂_out α₂ N₂ ε₂}
    (th₁ : ThinSlabTightHorizData mg₁) (th₂ : ThinSlabTightHorizData mg₂)
    (hρ₁_pos : 0 < ρ₁_in) (hρ₂_pos : 0 < ρ₂_in)
    {γ : ℝ → ℂ} {φ₁ φ₂ : ℝ → ℝ}
    (hγ_cont : ContinuousOn γ (Icc 0 1))
    (hφ₁_cont : ContinuousOn φ₁ (Icc 0 1)) (hφ₂_cont : ContinuousOn φ₂ (Icc 0 1))
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1,
      (25 / 24 : ℝ) * ρ₁_in < ‖γ t - spatialGraphProjection 0 1 (Y y₁)‖ ∧
      ‖γ t - spatialGraphProjection 0 1 (Y y₁)‖ < (24 / 25 : ℝ) * ρ₁_out ∧
      γ t - spatialGraphProjection 0 1 (Y y₁) =
        (‖γ t - spatialGraphProjection 0 1 (Y y₁)‖ : ℂ) * exp ((φ₁ t : ℂ) * I) ∧
      φ₁ t ∈ Ioo th₁.α_lo th₁.α_hi)
    (h2 : ∀ t ∈ Icc (0 : ℝ) 1,
      (25 / 24 : ℝ) * ρ₂_in < ‖γ t - spatialGraphProjection 0 1 (Y y₂)‖ ∧
      ‖γ t - spatialGraphProjection 0 1 (Y y₂)‖ < (24 / 25 : ℝ) * ρ₂_out ∧
      γ t - spatialGraphProjection 0 1 (Y y₂) =
        (‖γ t - spatialGraphProjection 0 1 (Y y₂)‖ : ℂ) * exp ((φ₂ t : ℂ) * I) ∧
      φ₂ t ∈ Ioo th₂.α_lo th₂.α_hi)
    (hstart :
      Y y₂ 2 + th₂.u_h ((Real.log ‖γ 0 - spatialGraphProjection 0 1 (Y y₂)‖ : ℂ) + (φ₂ 0 : ℂ) * I) <
      Y y₁ 2 + th₁.u_h ((Real.log ‖γ 0 - spatialGraphProjection 0 1 (Y y₁)‖ : ℂ) + (φ₁ 0 : ℂ) * I)) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      Y y₂ 2 + th₂.u_h ((Real.log ‖γ t - spatialGraphProjection 0 1 (Y y₂)‖ : ℂ) + (φ₂ t : ℂ) * I) <
      Y y₁ 2 + th₁.u_h ((Real.log ‖γ t - spatialGraphProjection 0 1 (Y y₁)‖ : ℂ) + (φ₁ t : ℂ) * I) := by
  set y₁' : ℂ := spatialGraphProjection 0 1 (Y y₁)
  set y₂' : ℂ := spatialGraphProjection 0 1 (Y y₂)
  let ξ₁ : ℝ → ℂ := fun t => (Real.log ‖γ t - y₁'‖ : ℂ) + (φ₁ t : ℂ) * I
  let ξ₂ : ℝ → ℂ := fun t => (Real.log ‖γ t - y₂'‖ : ℂ) + (φ₂ t : ℂ) * I
  let Ω₁ : Set ℂ := {ξ : ℂ | Real.log ((25 / 24 : ℝ) * ρ₁_in) < ξ.re ∧ ξ.re < Real.log ((24 / 25 : ℝ) * ρ₁_out) ∧
    th₁.α_lo < ξ.im ∧ ξ.im < th₁.α_hi}
  let Ω₂ : Set ℂ := {ξ : ℂ | Real.log ((25 / 24 : ℝ) * ρ₂_in) < ξ.re ∧ ξ.re < Real.log ((24 / 25 : ℝ) * ρ₂_out) ∧
    th₂.α_lo < ξ.im ∧ ξ.im < th₂.α_hi}
  have hξ₁_mem : ∀ t ∈ Icc (0 : ℝ) 1, ξ₁ t ∈ Ω₁ := fun t ht => by
    have ht1 := h1 t ht
    refine ⟨?_, ?_, by simpa [ξ₁] using ht1.2.2.2.1, by simpa [ξ₁] using ht1.2.2.2.2⟩
    · simpa [ξ₁] using Real.log_lt_log (by positivity) ht1.1
    · simpa [ξ₁] using Real.log_lt_log ((by positivity : (0 : ℝ) < (25 / 24 : ℝ) * ρ₁_in).trans ht1.1) ht1.2.1
  have hξ₂_mem : ∀ t ∈ Icc (0 : ℝ) 1, ξ₂ t ∈ Ω₂ := fun t ht => by
    have ht2 := h2 t ht
    refine ⟨?_, ?_, by simpa [ξ₂] using ht2.2.2.2.1, by simpa [ξ₂] using ht2.2.2.2.2⟩
    · simpa [ξ₂] using Real.log_lt_log (by positivity) ht2.1
    · simpa [ξ₂] using Real.log_lt_log ((by positivity : (0 : ℝ) < (25 / 24 : ℝ) * ρ₂_in).trans ht2.1) ht2.2.1
  have hξ₁_cont : ContinuousOn ξ₁ (Icc 0 1) := fun t ht => by
    have hnp : 0 < ‖γ t - y₁'‖ := (by positivity : (0 : ℝ) < (25 / 24 : ℝ) * ρ₁_in).trans (h1 t ht).1
    have hc_n : ContinuousWithinAt (fun τ => ‖γ τ - y₁'‖) (Icc 0 1) t :=
      ((hγ_cont t ht).sub continuousWithinAt_const).norm
    have hc_re : ContinuousWithinAt (fun τ => (Real.log ‖γ τ - y₁'‖ : ℂ)) (Icc 0 1) t :=
      Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
        ((Real.continuousAt_log hnp.ne').comp_continuousWithinAt (f := fun τ => ‖γ τ - y₁'‖) hc_n)
    have hc_im : ContinuousWithinAt (fun τ => (φ₁ τ : ℂ) * I) (Icc 0 1) t :=
      (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hφ₁_cont t ht)).mul continuousWithinAt_const
    exact hc_re.add hc_im
  have hξ₂_cont : ContinuousOn ξ₂ (Icc 0 1) := fun t ht => by
    have hnp : 0 < ‖γ t - y₂'‖ := (by positivity : (0 : ℝ) < (25 / 24 : ℝ) * ρ₂_in).trans (h2 t ht).1
    have hc_n : ContinuousWithinAt (fun τ => ‖γ τ - y₂'‖) (Icc 0 1) t :=
      ((hγ_cont t ht).sub continuousWithinAt_const).norm
    have hc_re : ContinuousWithinAt (fun τ => (Real.log ‖γ τ - y₂'‖ : ℂ)) (Icc 0 1) t :=
      Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
        ((Real.continuousAt_log hnp.ne').comp_continuousWithinAt (f := fun τ => ‖γ τ - y₂'‖) hc_n)
    have hc_im : ContinuousWithinAt (fun τ => (φ₂ τ : ℂ) * I) (Icc 0 1) t :=
      (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hφ₂_cont t ht)).mul continuousWithinAt_const
    exact hc_re.add hc_im
  let h : ℝ → ℝ := fun t => (Y y₁ 2 + th₁.u_h (ξ₁ t)) - (Y y₂ 2 + th₂.u_h (ξ₂ t))
  have hh_cont : ContinuousOn h (Icc 0 1) := fun t ht =>
    (continuousWithinAt_const.add ((th₁.smooth_u _ (hξ₁_mem t ht)).continuousAt.comp_continuousWithinAt (hξ₁_cont t ht))).sub
      (continuousWithinAt_const.add ((th₂.smooth_u _ (hξ₂_mem t ht)).continuousAt.comp_continuousWithinAt (hξ₂_cont t ht)))
  -- Show `{t ∈ Icc 0 1 | h t = 0}` is relatively open in `Icc 0 1` by sheet openness (`T1`).
  have hzero_open : ∀ t₀ ∈ Icc (0 : ℝ) 1, h t₀ = 0 →
      ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] t₀, h t = 0 := by
    intro t₀ ht₀ h0
    set m₁ : ℝ := min (min (φ₁ t₀ - th₁.α_lo) (th₁.α_hi - φ₁ t₀)) (Real.pi / 2)
    set m₂ : ℝ := min (min (φ₂ t₀ - th₂.α_lo) (th₂.α_hi - φ₂ t₀)) (Real.pi / 2)
    have hm₁_pos : 0 < m₁ := lt_min (lt_min (sub_pos.mpr (h1 t₀ ht₀).2.2.2.1) (sub_pos.mpr (h1 t₀ ht₀).2.2.2.2)) (by positivity)
    have hm₂_pos : 0 < m₂ := lt_min (lt_min (sub_pos.mpr (h2 t₀ ht₀).2.2.2.1) (sub_pos.mpr (h2 t₀ ht₀).2.2.2.2)) (by positivity)
    let rot₁ : ℂ → ℂ := fun w => (w - y₁') * exp (-((φ₁ t₀ : ℂ) * I))
    let rot₂ : ℂ → ℂ := fun w => (w - y₂') * exp (-((φ₂ t₀ : ℂ) * I))
    have hrot₁_t₀ : rot₁ (γ t₀) = (‖γ t₀ - y₁'‖ : ℂ) := by
      dsimp only [rot₁]; conv_lhs => rw [(h1 t₀ ht₀).2.2.1]
      rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    have hrot₂_t₀ : rot₂ (γ t₀) = (‖γ t₀ - y₂'‖ : ℂ) := by
      dsimp only [rot₂]; conv_lhs => rw [(h2 t₀ ht₀).2.2.1]
      rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    have hnp₁ : 0 < ‖γ t₀ - y₁'‖ := (by positivity : (0 : ℝ) < (25 / 24 : ℝ) * ρ₁_in).trans (h1 t₀ ht₀).1
    have hnp₂ : 0 < ‖γ t₀ - y₂'‖ := (by positivity : (0 : ℝ) < (25 / 24 : ℝ) * ρ₂_in).trans (h2 t₀ ht₀).1
    -- Pick a tiny open ball `U = ball (γ t₀) δ` inside both half-planes with `|arg| < mᵢ`.
    have hev_w : ∀ᶠ w in 𝓝 (γ t₀),
        (25 / 24 : ℝ) * ρ₁_in < ‖w - y₁'‖ ∧ ‖w - y₁'‖ < (24 / 25 : ℝ) * ρ₁_out ∧
        0 < (rot₁ w).re ∧ |Complex.arg (rot₁ w)| < m₁ ∧
        (25 / 24 : ℝ) * ρ₂_in < ‖w - y₂'‖ ∧ ‖w - y₂'‖ < (24 / 25 : ℝ) * ρ₂_out ∧
        0 < (rot₂ w).re ∧ |Complex.arg (rot₂ w)| < m₂ := by
      have hc_r1 : Continuous rot₁ := (continuous_id.sub continuous_const).mul continuous_const
      have hc_r2 : Continuous rot₂ := (continuous_id.sub continuous_const).mul continuous_const
      have hre1_0 : 0 < (rot₁ (γ t₀)).re := by rw [hrot₁_t₀, ofReal_re]; exact hnp₁
      have hre2_0 : 0 < (rot₂ (γ t₀)).re := by rw [hrot₂_t₀, ofReal_re]; exact hnp₂
      have harg1_0 : |Complex.arg (rot₁ (γ t₀))| < m₁ := by
        rw [hrot₁_t₀, Complex.arg_ofReal_of_nonneg hnp₁.le, abs_zero]; exact hm₁_pos
      have harg2_0 : |Complex.arg (rot₂ (γ t₀))| < m₂ := by
        rw [hrot₂_t₀, Complex.arg_ofReal_of_nonneg hnp₂.le, abs_zero]; exact hm₂_pos
      have hca1 : ContinuousAt (fun w => |Complex.arg (rot₁ w)|) (γ t₀) :=
        continuous_abs.continuousAt.comp (f := fun w => Complex.arg (rot₁ w))
          ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl hre1_0))).comp (f := rot₁) hc_r1.continuousAt)
      have hca2 : ContinuousAt (fun w => |Complex.arg (rot₂ w)|) (γ t₀) :=
        continuous_abs.continuousAt.comp (f := fun w => Complex.arg (rot₂ w))
          ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl hre2_0))).comp (f := rot₂) hc_r2.continuousAt)
      have he1 : ∀ᶠ w in 𝓝 (γ t₀), (25 / 24 : ℝ) * ρ₁_in < ‖w - y₁'‖ :=
        (isOpen_lt continuous_const ((continuous_id.sub continuous_const).norm)).mem_nhds (h1 t₀ ht₀).1
      have he2 : ∀ᶠ w in 𝓝 (γ t₀), ‖w - y₁'‖ < (24 / 25 : ℝ) * ρ₁_out :=
        (isOpen_lt ((continuous_id.sub continuous_const).norm) continuous_const).mem_nhds (h1 t₀ ht₀).2.1
      have he3 : ∀ᶠ w in 𝓝 (γ t₀), 0 < (rot₁ w).re :=
        (isOpen_lt continuous_const (Complex.continuous_re.comp hc_r1)).mem_nhds hre1_0
      have he4 : ∀ᶠ w in 𝓝 (γ t₀), |Complex.arg (rot₁ w)| < m₁ := hca1.eventually (Iio_mem_nhds harg1_0)
      have he5 : ∀ᶠ w in 𝓝 (γ t₀), (25 / 24 : ℝ) * ρ₂_in < ‖w - y₂'‖ :=
        (isOpen_lt continuous_const ((continuous_id.sub continuous_const).norm)).mem_nhds (h2 t₀ ht₀).1
      have he6 : ∀ᶠ w in 𝓝 (γ t₀), ‖w - y₂'‖ < (24 / 25 : ℝ) * ρ₂_out :=
        (isOpen_lt ((continuous_id.sub continuous_const).norm) continuous_const).mem_nhds (h2 t₀ ht₀).2.1
      have he7 : ∀ᶠ w in 𝓝 (γ t₀), 0 < (rot₂ w).re :=
        (isOpen_lt continuous_const (Complex.continuous_re.comp hc_r2)).mem_nhds hre2_0
      have he8 : ∀ᶠ w in 𝓝 (γ t₀), |Complex.arg (rot₂ w)| < m₂ := hca2.eventually (Iio_mem_nhds harg2_0)
      filter_upwards [he1, he2, he3, he4, he5, he6, he7, he8] with w w1 w2 w3 w4 w5 w6 w7 w8
      exact ⟨w1, w2, w3, w4, w5, w6, w7, w8⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hev_w
    let U : Set ℂ := ball (γ t₀) δ
    let L₁ : ℂ → ℂ := thinSlabHalfLog y₁' (φ₁ t₀)
    let L₂ : ℂ → ℂ := thinSlabHalfLog y₂' (φ₂ t₀)
    have hL₁_mem : ∀ w ∈ U, L₁ w ∈ Ω₁ := fun w hw => by
      have h := hδ_sub (mem_ball.mp hw)
      have hne : ‖exp (-((φ₁ t₀ : ℂ) * I))‖ = 1 := by rw [Complex.norm_exp]; simp
      have hre : (L₁ w).re = Real.log ‖w - y₁'‖ := by simp [L₁, thinSlabHalfLog, Complex.log_re, hne]
      have him : (L₁ w).im = Complex.arg (rot₁ w) + φ₁ t₀ := by simp [L₁, thinSlabHalfLog, rot₁, Complex.log_im]
      have harg := abs_lt.mp h.2.2.2.1
      have hm1a : m₁ ≤ φ₁ t₀ - th₁.α_lo := (min_le_left _ _).trans (min_le_left _ _)
      have hm1b : m₁ ≤ th₁.α_hi - φ₁ t₀ := (min_le_left _ _).trans (min_le_right _ _)
      exact ⟨by rw [hre]; exact Real.log_lt_log (by positivity) h.1,
        by rw [hre]; exact Real.log_lt_log ((by positivity : (0 : ℝ) < (25 / 24 : ℝ) * ρ₁_in).trans h.1) h.2.1,
        by rw [him]; linarith only [harg.1, hm1a], by rw [him]; linarith only [harg.2, hm1b]⟩
    have hL₂_mem : ∀ w ∈ U, L₂ w ∈ Ω₂ := fun w hw => by
      have h := hδ_sub (mem_ball.mp hw)
      have hne : ‖exp (-((φ₂ t₀ : ℂ) * I))‖ = 1 := by rw [Complex.norm_exp]; simp
      have hre : (L₂ w).re = Real.log ‖w - y₂'‖ := by simp [L₂, thinSlabHalfLog, Complex.log_re, hne]
      have him : (L₂ w).im = Complex.arg (rot₂ w) + φ₂ t₀ := by simp [L₂, thinSlabHalfLog, rot₂, Complex.log_im]
      have harg := abs_lt.mp h.2.2.2.2.2.2.2
      have hm2a : m₂ ≤ φ₂ t₀ - th₂.α_lo := (min_le_left _ _).trans (min_le_left _ _)
      have hm2b : m₂ ≤ th₂.α_hi - φ₂ t₀ := (min_le_left _ _).trans (min_le_right _ _)
      exact ⟨by rw [hre]; exact Real.log_lt_log (by positivity) h.2.2.2.2.1,
        by rw [hre]; exact Real.log_lt_log ((by positivity : (0 : ℝ) < (25 / 24 : ℝ) * ρ₂_in).trans h.2.2.2.2.1) h.2.2.2.2.2.1,
        by rw [him]; linarith only [harg.1, hm2a], by rw [him]; linarith only [harg.2, hm2b]⟩
    have hL₁_sm : ∀ w ∈ U, ContDiffAt ℝ ∞ L₁ w := fun w hw => by
      have h := hδ_sub (mem_ball.mp hw)
      have hlin : ContDiffAt ℝ ∞ rot₁ w :=
        ((contDiffAt_id (𝕜 := ℂ)).sub contDiffAt_const |>.mul contDiffAt_const).restrict_scalars ℝ
      have hlog : ContDiffAt ℝ ∞ Complex.log (rot₁ w) :=
        ((analyticAt_id (𝕜 := ℂ)).clog (Complex.mem_slitPlane_iff.mpr (Or.inl h.2.2.1))).contDiffAt.restrict_scalars ℝ
      exact (ContDiffAt.comp w hlog hlin).add contDiffAt_const
    have hL₂_sm : ∀ w ∈ U, ContDiffAt ℝ ∞ L₂ w := fun w hw => by
      have h := hδ_sub (mem_ball.mp hw)
      have hlin : ContDiffAt ℝ ∞ rot₂ w :=
        ((contDiffAt_id (𝕜 := ℂ)).sub contDiffAt_const |>.mul contDiffAt_const).restrict_scalars ℝ
      have hlog : ContDiffAt ℝ ∞ Complex.log (rot₂ w) :=
        ((analyticAt_id (𝕜 := ℂ)).clog (Complex.mem_slitPlane_iff.mpr (Or.inl h.2.2.2.2.2.2.1))).contDiffAt.restrict_scalars ℝ
      exact (ContDiffAt.comp w hlog hlin).add contDiffAt_const
    let Φ₁ : ℂ → M := (Ψ₁ ∘ th₁.w_map) ∘ L₁
    let Φ₂ : ℂ → M := (Ψ₂ ∘ th₂.w_map) ∘ L₂
    let g₁ : ℂ → ℝ := fun w => Y y₁ 2 + th₁.u_h (L₁ w)
    let g₂ : ℂ → ℝ := fun w => Y y₂ 2 + th₂.u_h (L₂ w)
    have hgraph₁ : ∀ w ∈ U, Y (Φ₁ w) = euclideanGraph g₁ w := fun w hw => by
      have hre := (hδ_sub (mem_ball.mp hw)).2.2.1
      have hζ_ne : rot₁ w ≠ 0 := by intro h0; rw [h0, zero_re] at hre; exact lt_irrefl 0 hre
      have hexp_L : exp (L₁ w) = w - y₁' := by
        dsimp only [L₁, thinSlabHalfLog]; rw [exp_add, Complex.exp_log hζ_ne]
        dsimp only [rot₁]; rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
      have hgr := th₁.graph_h (L₁ w) (hL₁_mem w hw)
      ext j; fin_cases j
      · have hj := congrFun hgr 0; simp [logarithmicGraph, hexp_L, y₁', spatialGraphProjection] at hj
        change Y (Ψ₁ (th₁.w_map (L₁ w))) 0 = euclideanGraph g₁ w 0; simp [euclideanGraph]; linarith only [hj]
      · have hj := congrFun hgr 1; simp [logarithmicGraph, hexp_L, y₁', spatialGraphProjection] at hj
        change Y (Ψ₁ (th₁.w_map (L₁ w))) 1 = euclideanGraph g₁ w 1; simp [euclideanGraph]; linarith only [hj]
      · have hj := congrFun hgr 2; simp [logarithmicGraph, hexp_L] at hj
        change Y (Ψ₁ (th₁.w_map (L₁ w))) 2 = euclideanGraph g₁ w 2; simp [euclideanGraph, g₁]; linarith only [hj]
    have hgraph₂ : ∀ w ∈ U, Y (Φ₂ w) = euclideanGraph g₂ w := fun w hw => by
      have hre := (hδ_sub (mem_ball.mp hw)).2.2.2.2.2.2.1
      have hζ_ne : rot₂ w ≠ 0 := by intro h0; rw [h0, zero_re] at hre; exact lt_irrefl 0 hre
      have hexp_L : exp (L₂ w) = w - y₂' := by
        dsimp only [L₂, thinSlabHalfLog]; rw [exp_add, Complex.exp_log hζ_ne]
        dsimp only [rot₂]; rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
      have hgr := th₂.graph_h (L₂ w) (hL₂_mem w hw)
      ext j; fin_cases j
      · have hj := congrFun hgr 0; simp [logarithmicGraph, hexp_L, y₂', spatialGraphProjection] at hj
        change Y (Ψ₂ (th₂.w_map (L₂ w))) 0 = euclideanGraph g₂ w 0; simp [euclideanGraph]; linarith only [hj]
      · have hj := congrFun hgr 1; simp [logarithmicGraph, hexp_L, y₂', spatialGraphProjection] at hj
        change Y (Ψ₂ (th₂.w_map (L₂ w))) 1 = euclideanGraph g₂ w 1; simp [euclideanGraph]; linarith only [hj]
      · have hj := congrFun hgr 2; simp [logarithmicGraph, hexp_L] at hj
        change Y (Ψ₂ (th₂.w_map (L₂ w))) 2 = euclideanGraph g₂ w 2; simp [euclideanGraph, g₂]; linarith only [hj]
    have hopen₁ : IsOpen (Φ₁ '' U) := thin_slab_horizontal_sheet_isOpen d isOpen_ball
      (th₁.cont_Φ.comp (fun w hw => (hL₁_sm w hw).continuousAt.continuousWithinAt) hL₁_mem)
      (fun w hw => contDiffAt_const.add ((th₁.smooth_u _ (hL₁_mem w hw)).comp w (hL₁_sm w hw)))
      hgraph₁
    have hL₁_0 : L₁ (γ t₀) = ξ₁ t₀ := thinSlab_halfLog_eq_polar_of_close (h1 t₀ ht₀).2.2.1
      (by change 0 < (rot₁ (γ t₀)).re; rw [hrot₁_t₀, ofReal_re]; exact hnp₁) (by rw [sub_self, abs_zero]; positivity)
    have hL₂_0 : L₂ (γ t₀) = ξ₂ t₀ := thinSlab_halfLog_eq_polar_of_close (h2 t₀ ht₀).2.2.1
      (by change 0 < (rot₂ (γ t₀)).re; rw [hrot₂_t₀, ofReal_re]; exact hnp₂) (by rw [sub_self, abs_zero]; positivity)
    have hΦ_eq_0 : Φ₁ (γ t₀) = Φ₂ (γ t₀) := by
      apply d.closedEmbedding.injective
      rw [hgraph₁ (γ t₀) (mem_ball_self hδ_pos), hgraph₂ (γ t₀) (mem_ball_self hδ_pos)]
      have hg_eq : g₁ (γ t₀) = g₂ (γ t₀) := by
        dsimp only [g₁, g₂]; rw [hL₁_0, hL₂_0]; dsimp only [h] at h0; linarith only [h0]
      ext j; fin_cases j <;> simp [euclideanGraph, hg_eq]
    have hΦ₂_cont : ContinuousOn Φ₂ U :=
      th₂.cont_Φ.comp (fun w hw => (hL₂_sm w hw).continuousAt.continuousWithinAt) hL₂_mem
    have hΦ₂_mem : Φ₂ (γ t₀) ∈ Φ₁ '' U := hΦ_eq_0 ▸ ⟨γ t₀, mem_ball_self hδ_pos, rfl⟩
    have hev_t1 : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] t₀, γ t ∈ U :=
      (hγ_cont t₀ ht₀).eventually (isOpen_ball.mem_nhds (mem_ball_self hδ_pos))
    have hev_t2 : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] t₀, |φ₁ t - φ₁ t₀| < Real.pi / 2 :=
      ((hφ₁_cont t₀ ht₀).sub continuousWithinAt_const).abs.eventually
        (Iio_mem_nhds (by simp [Real.pi_pos]))
    have hev_t3 : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] t₀, |φ₂ t - φ₂ t₀| < Real.pi / 2 :=
      ((hφ₂_cont t₀ ht₀).sub continuousWithinAt_const).abs.eventually
        (Iio_mem_nhds (by simp [Real.pi_pos]))
    have hev_t4 : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] t₀, Φ₂ (γ t) ∈ Φ₁ '' U :=
      ((hΦ₂_cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ_pos))).comp_continuousWithinAt
        (hγ_cont t₀ ht₀)).eventually (hopen₁.mem_nhds hΦ₂_mem)
    filter_upwards [self_mem_nhdsWithin, hev_t1, hev_t2, hev_t3, hev_t4] with t ht hγU hcl1 hcl2 hhit
    obtain ⟨w', hw'U, hEq⟩ := hhit
    have hw'_eq : w' = γ t := by
      have hp := congrArg (spatialGraphProjection 0 1 ∘ Y) hEq
      simpa only [Function.comp_apply, hgraph₁ w' hw'U, hgraph₂ (γ t) hγU, thinSlabHorizProj_euclideanGraph] using hp
    subst hw'_eq
    have hg_eq : g₁ (γ t) = g₂ (γ t) := by
      have h2' := congrArg (fun p : M => Y p 2) hEq
      simpa only [hgraph₁ (γ t) hγU, hgraph₂ (γ t) hγU, euclideanGraph, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] using h2'
    have hL₁_t : L₁ (γ t) = ξ₁ t :=
      thinSlab_halfLog_eq_polar_of_close (h1 t ht).2.2.1 (hδ_sub (mem_ball.mp hγU)).2.2.1 hcl1
    have hL₂_t : L₂ (γ t) = ξ₂ t :=
      thinSlab_halfLog_eq_polar_of_close (h2 t ht).2.2.1 (hδ_sub (mem_ball.mp hγU)).2.2.2.2.2.2.1 hcl2
    dsimp only [h]; dsimp only [g₁, g₂] at hg_eq; rw [hL₁_t, hL₂_t] at hg_eq; linarith only [hg_eq]
  -- Conclude `h t ≠ 0` on `Icc 0 1`, hence `0 < h t` by IVT!
  let S₀ : Set (Icc (0 : ℝ) 1) := {x | h x.1 = 0}
  let S₁ : Set (Icc (0 : ℝ) 1) := {x | h x.1 ≠ 0}
  have hS₀_open : IsOpen S₀ := by
    rw [isOpen_iff_mem_nhds]; rintro ⟨t₀, ht₀⟩ h0
    have hev := hzero_open t₀ ht₀ h0
    rw [nhdsWithin_eq_map_subtype_coe] at hev
    exact hev
  have hS₁_open : IsOpen S₁ :=
    isOpen_ne.preimage (continuousOn_iff_continuous_domRestrict.mp hh_cont)
  have hne_all : ∀ t ∈ Icc (0 : ℝ) 1, h t ≠ 0 := by
    intro t ht h0
    let instPC : PreconnectedSpace (Icc (0 : ℝ) 1) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    have hpre_u : IsPreconnected (univ : Set (Icc (0 : ℝ) 1)) := @PreconnectedSpace.isPreconnected_univ _ _ instPC
    obtain ⟨x, -, hx0, hx1⟩ := hpre_u
      S₀ S₁ hS₀_open hS₁_open (fun x _ => by by_cases hx : h x.1 = 0; exact Or.inl hx; exact Or.inr hx)
      ⟨⟨t, ht⟩, trivial, h0⟩ ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, trivial, (sub_pos.mpr hstart).ne'⟩
    exact hx1 hx0
  intro t ht
  by_contra hnot; push Not at hnot
  have hneg : h t < 0 := lt_of_le_of_ne (sub_nonpos.mpr hnot) (hne_all t ht)
  obtain ⟨t', ht', ht'0⟩ := isPreconnected_Icc.intermediate_value ht (left_mem_Icc.mpr zero_le_one) hh_cont
    ⟨hneg.le, (sub_pos.mpr hstart).le⟩
  exact hne_all t' ht' ht'0

/-! ## 2. Small-circle and big-circle winding lemmas -/

/-- **Small-circle winding (`ρ_loop < ‖y₂' - y₁'‖`)**: winds `φ₁` from `θ_start` to `θ_end`
around `y₁'` at radius `ρ_loop` while keeping `φ₂` on the single explicit zero-winding branch
oriented along `e_dir = (y₁' - y₂') / ‖y₁' - y₂'‖`. -/
theorem thinSlab_tight_sheet_lt_wind_small_circle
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
    (hρ_lo : (25 / 24 : ℝ) * ρ₁_in < ρ_loop) (hρ_hi : ρ_loop < (24 / 25 : ℝ) * ρ₁_out)
    (hsmall : ρ_loop < ‖spatialGraphProjection 0 1 (Y y₁) - spatialGraphProjection 0 1 (Y y₂)‖)
    (h2_lo : (25 / 24 : ℝ) * ρ₂_in <
      ‖spatialGraphProjection 0 1 (Y y₁) - spatialGraphProjection 0 1 (Y y₂)‖ - ρ_loop)
    (h2_hi : ‖spatialGraphProjection 0 1 (Y y₁) - spatialGraphProjection 0 1 (Y y₂)‖ + ρ_loop <
      (24 / 25 : ℝ) * ρ₂_out)
    (hθs : θ_start ∈ Ioo th₁.α_lo th₁.α_hi) (hθe : θ_end ∈ Ioo th₁.α_lo th₁.α_hi)
    (hθd_lo : th₂.α_lo + Real.pi / 2 ≤ θ_dir) (hθd_hi : θ_dir ≤ th₂.α_hi - Real.pi / 2)
    (hθd_exp : exp ((θ_dir : ℂ) * I) =
      (spatialGraphProjection 0 1 (Y y₁) - spatialGraphProjection 0 1 (Y y₂)) /
      (‖spatialGraphProjection 0 1 (Y y₁) - spatialGraphProjection 0 1 (Y y₂)‖ : ℂ))
    (hstart :
      let z₀ := spatialGraphProjection 0 1 (Y y₁) + (ρ_loop : ℂ) * exp ((θ_start : ℂ) * I)
      Y y₂ 2 + th₂.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y₂)) θ_dir z₀) <
      Y y₁ 2 + th₁.u_h ((Real.log ρ_loop : ℂ) + (θ_start : ℂ) * I)) :
    let z₁ := spatialGraphProjection 0 1 (Y y₁) + (ρ_loop : ℂ) * exp ((θ_end : ℂ) * I)
    Y y₂ 2 + th₂.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y₂)) θ_dir z₁) <
    Y y₁ 2 + th₁.u_h ((Real.log ρ_loop : ℂ) + (θ_end : ℂ) * I) := by
  set y₁' : ℂ := spatialGraphProjection 0 1 (Y y₁)
  set y₂' : ℂ := spatialGraphProjection 0 1 (Y y₂)
  set d_h : ℝ := ‖y₁' - y₂'‖
  have hρ_pos : 0 < ρ_loop := (by positivity : (0 : ℝ) < (25 / 24 : ℝ) * ρ₁_in).trans hρ_lo
  have hd_pos : 0 < d_h := hρ_pos.trans hsmall
  have hne : y₁' - y₂' ≠ 0 := norm_pos_iff.mp hd_pos
  set e_dir : ℂ := (y₁' - y₂') / (d_h : ℂ)
  have he_norm : ‖e_dir‖ = 1 := by
    dsimp only [e_dir]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hd_pos.le, div_self hd_pos.ne']
  have hdiff_e : (y₁' - y₂') * exp (-((θ_dir : ℂ) * I)) = (d_h : ℂ) := by
    rw [Complex.exp_neg, hθd_exp]; dsimp only [e_dir]; field_simp [hne, hd_pos.ne']
  let φ₁ : ℝ → ℝ := fun t => (1 - t) * θ_start + t * θ_end
  let γ : ℝ → ℂ := fun t => y₁' + (ρ_loop : ℂ) * exp ((φ₁ t : ℂ) * I)
  let φ₂ : ℝ → ℝ := fun t => Complex.arg ((γ t - y₂') * exp (-((θ_dir : ℂ) * I))) + θ_dir
  have hrot_re : ∀ t : ℝ, d_h - ρ_loop ≤ ((γ t - y₂') * exp (-((θ_dir : ℂ) * I))).re := fun t => by
    have hsplit : (γ t - y₂') * exp (-((θ_dir : ℂ) * I)) =
        (d_h : ℂ) + (ρ_loop : ℂ) * exp ((φ₁ t : ℂ) * I) * exp (-((θ_dir : ℂ) * I)) := by
      dsimp only [γ]; rw [show y₁' + (ρ_loop : ℂ) * exp ((φ₁ t : ℂ) * I) - y₂' =
        (y₁' - y₂') + (ρ_loop : ℂ) * exp ((φ₁ t : ℂ) * I) by ring, add_mul, hdiff_e]
    rw [hsplit, add_re, ofReal_re]
    have hnorm : ‖(ρ_loop : ℂ) * exp ((φ₁ t : ℂ) * I) * exp (-((θ_dir : ℂ) * I))‖ = ρ_loop := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
        Complex.norm_exp, Complex.norm_exp]; simp
    have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm.le)).1
    linarith only [hre]
  have hnorm1 : ∀ t : ℝ, ‖γ t - y₁'‖ = ρ_loop := fun t => by
    dsimp only [γ]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
      Complex.norm_exp]; simp
  have hnorm2_lo : ∀ t : ℝ, d_h - ρ_loop ≤ ‖γ t - y₂'‖ := fun t => by
    have h1 : ‖γ t - y₂'‖ = ‖(γ t - y₂') * exp (-((θ_dir : ℂ) * I))‖ := by
      rw [norm_mul, Complex.norm_exp]; simp
    rw [h1]; exact (hrot_re t).trans (Complex.re_le_norm _)
  have hnorm2_hi : ∀ t : ℝ, ‖γ t - y₂'‖ ≤ d_h + ρ_loop := fun t => by
    have htri := norm_add_le (γ t - y₁') (y₁' - y₂')
    rw [sub_add_sub_cancel, hnorm1 t] at htri; linarith only [htri]
  have hγ_cont : ContinuousOn γ (Icc 0 1) := by
    have hc1 : Continuous φ₁ := by fun_prop
    exact (continuous_const.add (continuous_const.mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hc1).mul continuous_const)))).continuousOn
  have hφ₁_cont : ContinuousOn φ₁ (Icc 0 1) := by fun_prop
  have hφ₂_cont : ContinuousOn φ₂ (Icc 0 1) := fun t _ => by
    have hc_rot : Continuous (fun τ : ℝ => (γ τ - y₂') * exp (-((θ_dir : ℂ) * I))) :=
      (((continuous_const.add (continuous_const.mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (by fun_prop : Continuous φ₁)).mul continuous_const)))).sub
        continuous_const).mul continuous_const)
    have hslit : (γ t - y₂') * exp (-((θ_dir : ℂ) * I)) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (lt_of_lt_of_le (sub_pos.mpr hsmall) (hrot_re t)))
    exact (((Complex.continuousAt_arg hslit).comp (f := fun τ : ℝ => (γ τ - y₂') * exp (-((θ_dir : ℂ) * I)))
      hc_rot.continuousAt).add continuousAt_const).continuousWithinAt
  have hpolar2 : ∀ t : ℝ, γ t - y₂' = (‖γ t - y₂'‖ : ℂ) * exp ((φ₂ t : ℂ) * I) := fun t => by
    set ζ := (γ t - y₂') * exp (-((θ_dir : ℂ) * I))
    have hne_e : ‖exp (-((θ_dir : ℂ) * I))‖ = 1 := by rw [Complex.norm_exp]; simp
    have hnz : ‖ζ‖ = ‖γ t - y₂'‖ := by dsimp only [ζ]; rw [norm_mul, hne_e, mul_one]
    have h1 := Complex.norm_mul_exp_arg_mul_I ζ
    rw [hnz] at h1
    have h2 : γ t - y₂' = ζ * exp ((θ_dir : ℂ) * I) := by
      dsimp only [ζ]; rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    calc γ t - y₂' = ζ * exp ((θ_dir : ℂ) * I) := h2
      _ = ((‖γ t - y₂'‖ : ℂ) * exp ((Complex.arg ζ : ℂ) * I)) * exp ((θ_dir : ℂ) * I) := by rw [h1]
      _ = (‖γ t - y₂'‖ : ℂ) * exp ((φ₂ t : ℂ) * I) := by
            rw [mul_assoc, ← exp_add]; congr 1; apply congrArg Complex.exp; dsimp only [φ₂]; push_cast; ring
  have hlog_eq : ∀ t : ℝ, thinSlabHalfLog y₂' θ_dir (γ t) =
      (Real.log ‖γ t - y₂'‖ : ℂ) + (φ₂ t : ℂ) * I := fun t => by
    have hne_e : ‖exp (-((θ_dir : ℂ) * I))‖ = 1 := by rw [Complex.norm_exp]; simp
    apply Complex.ext
    · simp [thinSlabHalfLog, Complex.log_re, hne_e]
    · simp [thinSlabHalfLog, φ₂, Complex.log_im]
  have hprop := thinSlab_tight_sheet_lt_propagate_arc d th₁ th₂ hρ₁_pos hρ₂_pos hγ_cont hφ₁_cont hφ₂_cont
    (fun t ht => ⟨by rw [hnorm1 t]; exact hρ_lo, by rw [hnorm1 t]; exact hρ_hi,
      by rw [hnorm1 t]; dsimp only [γ]; rw [add_sub_cancel_left],
      ⟨by
         dsimp only [φ₁]
         rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
         · linarith only [hθs.1]
         · nlinarith only [ht_pos, ht.2, hθs.1, hθe.1],
       by
         dsimp only [φ₁]
         rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
         · linarith only [hθs.2]
         · nlinarith only [ht_pos, ht.2, hθs.2, hθe.2]⟩⟩)
    (fun t _ => by
      have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
        (Or.inl (lt_of_lt_of_le (sub_pos.mpr hsmall) (hrot_re t))))
      exact ⟨h2_lo.trans_le (hnorm2_lo t), (hnorm2_hi t).trans_lt h2_hi, hpolar2 t,
        ⟨by dsimp only [φ₂]; linarith only [harg.1, hθd_lo], by dsimp only [φ₂]; linarith only [harg.2, hθd_hi]⟩⟩)
    (by
      have h0 := hlog_eq 0
      have hφ0 : φ₁ 0 = θ_start := by simp [φ₁]
      have hγ0 : γ 0 = y₁' + (ρ_loop : ℂ) * exp ((θ_start : ℂ) * I) := by simp [γ, hφ0]
      rw [hnorm1 0, hφ0, ← h0, hγ0]; exact hstart)
  have hres := hprop 1 (right_mem_Icc.mpr zero_le_one)
  have h1 := hlog_eq 1
  have hφ1 : φ₁ 1 = θ_end := by simp [φ₁]
  have hγ1 : γ 1 = y₁' + (ρ_loop : ℂ) * exp ((θ_end : ℂ) * I) := by simp [γ, hφ1]
  rw [hnorm1 1, hφ1, ← h1, hγ1] at hres
  exact hres

/-- **Big-circle winding (`‖y₂' - y₁'‖ < ρ_loop`)**: winds `φ₁` from `θ_start` to `θ_end`
around `y₁'` at radius `ρ_loop`, with the explicit winding-1 lift
`φ₂(t) = φ₁(t) + arg(ρ_loop + (y₁' - y₂') * exp(-i φ₁(t))) + 2π k`. -/
theorem thinSlab_tight_sheet_lt_wind_big_circle
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {κ₁ κ₂ : M → ℝ} {y₁ y₂ : M} {T₁ T₂ : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ₁ Ψ₂ : ℂ → M} {u₁ u₂ : ℂ → ℝ} {ρ₁_in ρ₁_out α₁ ε₁ ρ₂_in ρ₂_out α₂ ε₂ : ℝ} {N₁ N₂ : ℕ}
    {mg₁ : AlmostFlatMultigraph (fun q => Y q - Y y₁) κ₁ T₁ Ψ₁ u₁ ρ₁_in ρ₁_out α₁ N₁ ε₁}
    {mg₂ : AlmostFlatMultigraph (fun q => Y q - Y y₂) κ₂ T₂ Ψ₂ u₂ ρ₂_in ρ₂_out α₂ N₂ ε₂}
    (th₁ : ThinSlabTightHorizData mg₁) (th₂ : ThinSlabTightHorizData mg₂)
    (hρ₁_pos : 0 < ρ₁_in) (hρ₂_pos : 0 < ρ₂_in)
    {ρ_loop θ_start θ_end : ℝ} {k : ℤ}
    (hρ_lo : (25 / 24 : ℝ) * ρ₁_in < ρ_loop) (hρ_hi : ρ_loop < (24 / 25 : ℝ) * ρ₁_out)
    (hbig : ‖spatialGraphProjection 0 1 (Y y₁) - spatialGraphProjection 0 1 (Y y₂)‖ < ρ_loop)
    (h2_lo : (25 / 24 : ℝ) * ρ₂_in <
      ρ_loop - ‖spatialGraphProjection 0 1 (Y y₁) - spatialGraphProjection 0 1 (Y y₂)‖)
    (h2_hi : ρ_loop + ‖spatialGraphProjection 0 1 (Y y₁) - spatialGraphProjection 0 1 (Y y₂)‖ <
      (24 / 25 : ℝ) * ρ₂_out)
    (hθs : θ_start ∈ Ioo th₁.α_lo th₁.α_hi) (hθe : θ_end ∈ Ioo th₁.α_lo th₁.α_hi)
    (hk_s_lo : th₂.α_lo + Real.pi / 2 ≤ θ_start + 2 * Real.pi * (k : ℝ))
    (hk_s_hi : θ_start + 2 * Real.pi * (k : ℝ) ≤ th₂.α_hi - Real.pi / 2)
    (hk_e_lo : th₂.α_lo + Real.pi / 2 ≤ θ_end + 2 * Real.pi * (k : ℝ))
    (hk_e_hi : θ_end + 2 * Real.pi * (k : ℝ) ≤ th₂.α_hi - Real.pi / 2)
    (hstart :
      let z₀ := spatialGraphProjection 0 1 (Y y₁) + (ρ_loop : ℂ) * exp ((θ_start : ℂ) * I)
      Y y₂ 2 + th₂.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y₂)) (θ_start + 2 * Real.pi * (k : ℝ)) z₀) <
      Y y₁ 2 + th₁.u_h ((Real.log ρ_loop : ℂ) + (θ_start : ℂ) * I)) :
    let z₁ := spatialGraphProjection 0 1 (Y y₁) + (ρ_loop : ℂ) * exp ((θ_end : ℂ) * I)
    Y y₂ 2 + th₂.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y₂)) (θ_end + 2 * Real.pi * (k : ℝ)) z₁) <
    Y y₁ 2 + th₁.u_h ((Real.log ρ_loop : ℂ) + (θ_end : ℂ) * I) := by
  set y₁' : ℂ := spatialGraphProjection 0 1 (Y y₁)
  set y₂' : ℂ := spatialGraphProjection 0 1 (Y y₂)
  set d_h : ℝ := ‖y₁' - y₂'‖
  have hρ_pos : 0 < ρ_loop := (by positivity : (0 : ℝ) < (25 / 24 : ℝ) * ρ₁_in).trans hρ_lo
  let φ₁ : ℝ → ℝ := fun t => (1 - t) * θ_start + t * θ_end
  let γ : ℝ → ℂ := fun t => y₁' + (ρ_loop : ℂ) * exp ((φ₁ t : ℂ) * I)
  let ζ : ℝ → ℂ := fun t => (ρ_loop : ℂ) + (y₁' - y₂') * exp (-((φ₁ t : ℂ) * I))
  let φ₂ : ℝ → ℝ := fun t => Complex.arg (ζ t) + φ₁ t + 2 * Real.pi * (k : ℝ)
  have hζ_eq : ∀ t : ℝ, (γ t - y₂') * exp (-(((φ₁ t + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * I)) = ζ t := fun t => by
    have hexp_k : exp (-(((φ₁ t + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * I)) = exp (-((φ₁ t : ℂ) * I)) := by
      rw [show -(((φ₁ t + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * I) =
        -((φ₁ t : ℂ) * I) + ((-k : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring,
        exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp_k]; dsimp only [γ, ζ]
    rw [show y₁' + (ρ_loop : ℂ) * exp ((φ₁ t : ℂ) * I) - y₂' =
      (ρ_loop : ℂ) * exp ((φ₁ t : ℂ) * I) + (y₁' - y₂') by ring,
      add_mul, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  have hζ_re : ∀ t : ℝ, ρ_loop - d_h ≤ (ζ t).re := fun t => by
    dsimp only [ζ]; rw [add_re, ofReal_re]
    have hnorm : ‖(y₁' - y₂') * exp (-((φ₁ t : ℂ) * I))‖ = d_h := by
      rw [norm_mul, Complex.norm_exp]; simp [d_h]
    have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm.le)).1
    linarith only [hre]
  have hnorm1 : ∀ t : ℝ, ‖γ t - y₁'‖ = ρ_loop := fun t => by
    dsimp only [γ]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
      Complex.norm_exp]; simp
  have hnorm2_eq : ∀ t : ℝ, ‖γ t - y₂'‖ = ‖ζ t‖ := fun t => by
    rw [← hζ_eq t, norm_mul, Complex.norm_exp]; simp
  have hnorm2_lo : ∀ t : ℝ, ρ_loop - d_h ≤ ‖γ t - y₂'‖ := fun t => by
    rw [hnorm2_eq t]; exact (hζ_re t).trans (Complex.re_le_norm _)
  have hnorm2_hi : ∀ t : ℝ, ‖γ t - y₂'‖ ≤ ρ_loop + d_h := fun t => by
    have htri := norm_add_le (γ t - y₁') (y₁' - y₂')
    rw [sub_add_sub_cancel, hnorm1 t] at htri; linarith only [htri]
  have hγ_cont : ContinuousOn γ (Icc 0 1) := by
    have hc1 : Continuous φ₁ := by fun_prop
    exact (continuous_const.add (continuous_const.mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hc1).mul continuous_const)))).continuousOn
  have hφ₁_cont : ContinuousOn φ₁ (Icc 0 1) := by fun_prop
  have hφ₂_cont : ContinuousOn φ₂ (Icc 0 1) := fun t _ => by
    have hc_ζ : Continuous ζ :=
      continuous_const.add (continuous_const.mul
        (Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp (by fun_prop : Continuous φ₁)).mul continuous_const).neg)))
    have hslit : ζ t ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (lt_of_lt_of_le (sub_pos.mpr hbig) (hζ_re t)))
    exact ((((Complex.continuousAt_arg hslit).comp (f := ζ) hc_ζ.continuousAt).add
      (by fun_prop : Continuous φ₁).continuousAt).add continuousAt_const).continuousWithinAt
  have hpolar2 : ∀ t : ℝ, γ t - y₂' = (‖γ t - y₂'‖ : ℂ) * exp ((φ₂ t : ℂ) * I) := fun t => by
    have h1 := Complex.norm_mul_exp_arg_mul_I (ζ t)
    rw [← hnorm2_eq t] at h1
    have h2 : γ t - y₂' = ζ t * exp (((φ₁ t + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * I) := by
      rw [← hζ_eq t, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    calc γ t - y₂' = ζ t * exp (((φ₁ t + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * I) := h2
      _ = ((‖γ t - y₂'‖ : ℂ) * exp ((Complex.arg (ζ t) : ℂ) * I)) * exp (((φ₁ t + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * I) := by rw [h1]
      _ = (‖γ t - y₂'‖ : ℂ) * exp ((φ₂ t : ℂ) * I) := by
            rw [mul_assoc, ← exp_add]; congr 1; apply congrArg Complex.exp; dsimp only [φ₂]; push_cast; ring
  have hlog_eq : ∀ t : ℝ, thinSlabHalfLog y₂' (φ₁ t + 2 * Real.pi * (k : ℝ)) (γ t) =
      (Real.log ‖γ t - y₂'‖ : ℂ) + (φ₂ t : ℂ) * I := fun t => by
    apply Complex.ext
    · simp only [thinSlabHalfLog, hζ_eq t, add_re, Complex.log_re, mul_re, ofReal_re, ofReal_im,
        I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, hnorm2_eq t]
    · simp only [thinSlabHalfLog, hζ_eq t, φ₂, add_im, Complex.log_im, mul_im, ofReal_re, ofReal_im,
        I_re, I_im, mul_zero, mul_one, add_zero]; ring
  have hprop := thinSlab_tight_sheet_lt_propagate_arc d th₁ th₂ hρ₁_pos hρ₂_pos hγ_cont hφ₁_cont hφ₂_cont
    (fun t ht => ⟨by rw [hnorm1 t]; exact hρ_lo, by rw [hnorm1 t]; exact hρ_hi,
      by rw [hnorm1 t]; dsimp only [γ]; rw [add_sub_cancel_left],
      ⟨by
         dsimp only [φ₁]
         rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
         · linarith only [hθs.1]
         · nlinarith only [ht_pos, ht.2, hθs.1, hθe.1],
       by
         dsimp only [φ₁]
         rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
         · linarith only [hθs.2]
         · nlinarith only [ht_pos, ht.2, hθs.2, hθe.2]⟩⟩)
    (fun t ht => by
      have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
        (Or.inl (lt_of_lt_of_le (sub_pos.mpr hbig) (hζ_re t))))
      have hlo : th₂.α_lo + Real.pi / 2 ≤ φ₁ t + 2 * Real.pi * (k : ℝ) := by
        dsimp only [φ₁]; nlinarith only [ht.1, ht.2, hk_s_lo, hk_e_lo]
      have hhi : φ₁ t + 2 * Real.pi * (k : ℝ) ≤ th₂.α_hi - Real.pi / 2 := by
        dsimp only [φ₁]; nlinarith only [ht.1, ht.2, hk_s_hi, hk_e_hi]
      exact ⟨h2_lo.trans_le (hnorm2_lo t), (hnorm2_hi t).trans_lt h2_hi, hpolar2 t,
        ⟨by dsimp only [φ₂]; linarith only [harg.1, hlo], by dsimp only [φ₂]; linarith only [harg.2, hhi]⟩⟩)
    (by
      have h0 := hlog_eq 0
      have hφ0 : φ₁ 0 = θ_start := by simp [φ₁]
      have hγ0 : γ 0 = y₁' + (ρ_loop : ℂ) * exp ((θ_start : ℂ) * I) := by simp [γ, hφ0]
      rw [hnorm1 0, hφ0, ← h0, hφ0, hγ0]; exact hstart)
  have hres := hprop 1 (right_mem_Icc.mpr zero_le_one)
  have h1 := hlog_eq 1
  have hφ1 : φ₁ 1 = θ_end := by simp [φ₁]
  have hγ1 : γ 1 = y₁' + (ρ_loop : ℂ) * exp ((θ_end : ℂ) * I) := by simp [γ, hφ1]
  rw [hnorm1 1, hφ1, ← h1, hφ1, hγ1] at hres
  exact hres

/-! ## 3. Straight-segment propagation inside two open half-annuli -/

/-- Propagates strict ordering `g₂ < g₁` along a straight line segment `[z₀, z₁]` whose points
stay inside both open half-annuli `thinSlabHalfAnnulus` of `th₁` (axis `θ₁`) and `th₂` (axis `θ₂`). -/
theorem thinSlab_tight_sheet_lt_halfAnnulus_segment
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {κ₁ κ₂ : M → ℝ} {y₁ y₂ : M} {T₁ T₂ : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ₁ Ψ₂ : ℂ → M} {u₁ u₂ : ℂ → ℝ} {ρ₁_in ρ₁_out α₁ ε₁ ρ₂_in ρ₂_out α₂ ε₂ : ℝ} {N₁ N₂ : ℕ}
    {mg₁ : AlmostFlatMultigraph (fun q => Y q - Y y₁) κ₁ T₁ Ψ₁ u₁ ρ₁_in ρ₁_out α₁ N₁ ε₁}
    {mg₂ : AlmostFlatMultigraph (fun q => Y q - Y y₂) κ₂ T₂ Ψ₂ u₂ ρ₂_in ρ₂_out α₂ N₂ ε₂}
    (th₁ : ThinSlabTightHorizData mg₁) (th₂ : ThinSlabTightHorizData mg₂)
    (hρ₁_pos : 0 < ρ₁_in) (hρ₂_pos : 0 < ρ₂_in)
    {θ₁ θ₂ : ℝ} {z₀ z₁ : ℂ}
    (hθ₁_lo : th₁.α_lo + Real.pi / 2 ≤ θ₁) (hθ₁_hi : θ₁ ≤ th₁.α_hi - Real.pi / 2)
    (hθ₂_lo : th₂.α_lo + Real.pi / 2 ≤ θ₂) (hθ₂_hi : θ₂ ≤ th₂.α_hi - Real.pi / 2)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1,
      ((1 - t : ℝ) • z₀ + t • z₁) ∈
        thinSlabHalfAnnulus (spatialGraphProjection 0 1 (Y y₁)) ((25 / 24 : ℝ) * ρ₁_in) ((24 / 25 : ℝ) * ρ₁_out) θ₁ ∧
      ((1 - t : ℝ) • z₀ + t • z₁) ∈
        thinSlabHalfAnnulus (spatialGraphProjection 0 1 (Y y₂)) ((25 / 24 : ℝ) * ρ₂_in) ((24 / 25 : ℝ) * ρ₂_out) θ₂)
    (hstart :
      Y y₂ 2 + th₂.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y₂)) θ₂ z₀) <
      Y y₁ 2 + th₁.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y₁)) θ₁ z₀)) :
    Y y₂ 2 + th₂.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y₂)) θ₂ z₁) <
    Y y₁ 2 + th₁.u_h (thinSlabHalfLog (spatialGraphProjection 0 1 (Y y₁)) θ₁ z₁) := by
  set y₁' : ℂ := spatialGraphProjection 0 1 (Y y₁)
  set y₂' : ℂ := spatialGraphProjection 0 1 (Y y₂)
  let γ : ℝ → ℂ := fun t => (1 - t : ℝ) • z₀ + t • z₁
  let φ₁ : ℝ → ℝ := fun t => Complex.arg ((γ t - y₁') * exp (-((θ₁ : ℂ) * I))) + θ₁
  let φ₂ : ℝ → ℝ := fun t => Complex.arg ((γ t - y₂') * exp (-((θ₂ : ℂ) * I))) + θ₂
  have hγ_cont : Continuous γ := by fun_prop
  have hφ₁_cont : ContinuousOn φ₁ (Icc 0 1) := fun t ht => by
    have hc : Continuous (fun τ : ℝ => (γ τ - y₁') * exp (-((θ₁ : ℂ) * I))) :=
      (hγ_cont.sub continuous_const).mul continuous_const
    have hslit := Complex.mem_slitPlane_iff.mpr (Or.inl (hseg t ht).1.1)
    exact (((Complex.continuousAt_arg hslit).comp (f := fun τ : ℝ => (γ τ - y₁') * exp (-((θ₁ : ℂ) * I)))
      hc.continuousAt).add continuousAt_const).continuousWithinAt
  have hφ₂_cont : ContinuousOn φ₂ (Icc 0 1) := fun t ht => by
    have hc : Continuous (fun τ : ℝ => (γ τ - y₂') * exp (-((θ₂ : ℂ) * I))) :=
      (hγ_cont.sub continuous_const).mul continuous_const
    have hslit := Complex.mem_slitPlane_iff.mpr (Or.inl (hseg t ht).2.1)
    exact (((Complex.continuousAt_arg hslit).comp (f := fun τ : ℝ => (γ τ - y₂') * exp (-((θ₂ : ℂ) * I)))
      hc.continuousAt).add continuousAt_const).continuousWithinAt
  have hpolar : ∀ (y' : ℂ) (θ : ℝ) (z : ℂ),
      z - y' = (‖z - y'‖ : ℂ) * exp (((Complex.arg ((z - y') * exp (-((θ : ℂ) * I))) + θ : ℝ) : ℂ) * I) := by
    intro y' θ z
    set ζ := (z - y') * exp (-((θ : ℂ) * I))
    have hne_e : ‖exp (-((θ : ℂ) * I))‖ = 1 := by rw [Complex.norm_exp]; simp
    have hnz : ‖ζ‖ = ‖z - y'‖ := by dsimp only [ζ]; rw [norm_mul, hne_e, mul_one]
    have h1 := Complex.norm_mul_exp_arg_mul_I ζ; rw [hnz] at h1
    have h2 : z - y' = ζ * exp ((θ : ℂ) * I) := by
      dsimp only [ζ]; rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    calc z - y' = ζ * exp ((θ : ℂ) * I) := h2
      _ = ((‖z - y'‖ : ℂ) * exp ((Complex.arg ζ : ℂ) * I)) * exp ((θ : ℂ) * I) := by rw [h1]
      _ = (‖z - y'‖ : ℂ) * exp (((Complex.arg ζ + θ : ℝ) : ℂ) * I) := by
            rw [mul_assoc, ← exp_add]; congr 2; push_cast; ring
  have hlog : ∀ (y' : ℂ) (θ : ℝ) (z : ℂ),
      thinSlabHalfLog y' θ z =
        (Real.log ‖z - y'‖ : ℂ) + ((Complex.arg ((z - y') * exp (-((θ : ℂ) * I))) + θ : ℝ) : ℂ) * I := by
    intro y' θ z
    have hne_e : ‖exp (-((θ : ℂ) * I))‖ = 1 := by rw [Complex.norm_exp]; simp
    apply Complex.ext
    · simp [thinSlabHalfLog, Complex.log_re, hne_e]
    · simp [thinSlabHalfLog, Complex.log_im]
  have hprop := thinSlab_tight_sheet_lt_propagate_arc d th₁ th₂ hρ₁_pos hρ₂_pos hγ_cont.continuousOn hφ₁_cont hφ₂_cont
    (fun t ht => by
      have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hseg t ht).1.1))
      exact ⟨(hseg t ht).1.2.1, (hseg t ht).1.2.2, hpolar y₁' θ₁ (γ t),
        ⟨by dsimp only [φ₁]; linarith only [harg.1, hθ₁_lo], by dsimp only [φ₁]; linarith only [harg.2, hθ₁_hi]⟩⟩)
    (fun t ht => by
      have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hseg t ht).2.1))
      exact ⟨(hseg t ht).2.2.1, (hseg t ht).2.2.2, hpolar y₂' θ₂ (γ t),
        ⟨by dsimp only [φ₂]; linarith only [harg.1, hθ₂_lo], by dsimp only [φ₂]; linarith only [harg.2, hθ₂_hi]⟩⟩)
    (by
      have hγ0 : γ 0 = z₀ := by simp [γ]
      have h1 := hlog y₁' θ₁ z₀; have h2 := hlog y₂' θ₂ z₀
      dsimp only [φ₁, φ₂]; rw [hγ0, ← h1, ← h2]; exact hstart)
  have hres := hprop 1 (right_mem_Icc.mpr zero_le_one)
  have hγ1 : γ 1 = z₁ := by simp [γ]
  have h1 := hlog y₁' θ₁ z₁; have h2 := hlog y₂' θ₂ z₁
  dsimp only [φ₁, φ₂] at hres; rw [hγ1, ← h1, ← h2] at hres
  exact hres


end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_tight_sheet_lt_propagate_arc
#print axioms TwoAxisHelicoid.thinSlab_tight_sheet_lt_wind_small_circle
#print axioms TwoAxisHelicoid.thinSlab_tight_sheet_lt_wind_big_circle
#print axioms TwoAxisHelicoid.thinSlab_tight_sheet_lt_halfAnnulus_segment
