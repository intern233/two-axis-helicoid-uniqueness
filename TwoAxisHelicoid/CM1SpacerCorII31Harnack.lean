import TwoAxisHelicoid.CM1SpacerCorII31Sector
import TwoAxisHelicoid.SpacerCorII31

/-!
# Node H5 Sector Walls, Pinch-Free Handoff & Harnack Gap (`CM1SpacerCorII31Harnack`)
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter MeasureTheory Metric Topology Manifold Bundle InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
  DifferentialGeometry.Topology Riemannian
open scoped ContDiff Topology Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Helper lemmas: sheet ordering, span bound, and MVT wall variation from `k₀` -/

private theorem cm1_spacer_ord_nat
    {u_g : ℂ → ℝ} {r₂ R₂ α : ℝ} {m₀ : ℕ}
    (hord : ∀ w ∈ almostFlatLogRegion r₂ R₂ α m₀,
      w + logarithmicGraphStep ∈ almostFlatLogRegion r₂ R₂ α m₀ →
      u_g w < u_g (w + logarithmicGraphStep))
    {w : ℂ} {k : ℕ} (hk : 0 < k) (hw : w ∈ almostFlatLogRegion r₂ R₂ α m₀)
    (hw1 : w + (k : ℂ) * logarithmicGraphStep ∈ almostFlatLogRegion r₂ R₂ α m₀) :
    u_g w < u_g (w + (k : ℂ) * logarithmicGraphStep) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  induction k with
  | zero => omega
  | succ j ih =>
    by_cases hj0 : j = 0
    · subst hj0; simpa using hord w hw (by simpa using hw1)
    · have hwj : w + (j : ℂ) * logarithmicGraphStep ∈ almostFlatLogRegion r₂ R₂ α m₀ :=
        ⟨by simpa [logarithmicGraphStep] using hw.1, by simpa [logarithmicGraphStep] using hw.2.1,
         by simp [logarithmicGraphStep]; nlinarith [hw.2.2.1, hpi, Nat.cast_nonneg (α := ℝ) j],
         by have h := hw1.2.2.2; simp [logarithmicGraphStep] at h ⊢; linarith⟩
      have hstep : w + ((j + 1 : ℕ) : ℂ) * logarithmicGraphStep =
          (w + (j : ℂ) * logarithmicGraphStep) + logarithmicGraphStep := by push_cast; ring
      exact (ih (Nat.pos_of_ne_zero hj0) hwj).trans (hstep ▸ hord _ hwj (hstep ▸ hw1))

private theorem cm1_spacer_span_bound
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ_g : ℂ → barrierRegularLocus ctx.Q} {u_g : ℂ → ℝ} {r₂ R₂ α τ₁ : ℝ} {m₀ : ℕ}
    (hr₂ : 0 < r₂) (hm₀ : 1 ≤ m₀)
    (mg_g : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r₂ R₂ α m₀ τ₁)
    (hord : ∀ w ∈ almostFlatLogRegion r₂ R₂ α m₀,
      w + logarithmicGraphStep ∈ almostFlatLogRegion r₂ R₂ α m₀ →
      u_g w < u_g (w + logarithmicGraphStep))
    {t θ_a θ_b B_bound : ℝ} (ht1 : r₂ < t) (ht2 : t < R₂)
    (ha_lo : α < θ_a) (hab : θ_a ≤ θ_b) (hb_hi : θ_b < α + 2 * Real.pi * (m₀ : ℝ))
    (hexp_ab : Complex.exp ((θ_a : ℂ) * I) = Complex.exp ((θ_b : ℂ) * I))
    (hB : ∀ θ_0 : ℝ, α < θ_0 → θ_0 < α + 2 * Real.pi →
      u_g ((Real.log t : ℂ) + ((θ_0 + 2 * Real.pi * ((m₀ - 1 : ℕ) : ℝ) : ℝ) : ℂ) * I) -
        u_g ((Real.log t : ℂ) + (θ_0 : ℂ) * I) ≤ B_bound) :
    u_g ((Real.log t : ℂ) + (θ_b : ℂ) * I) - u_g ((Real.log t : ℂ) + (θ_a : ℂ) * I) ≤ B_bound := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let j_a : ℕ := Nat.floor ((θ_a - α) / (2 * Real.pi))
  set θ_0 : ℝ := θ_a - 2 * Real.pi * (j_a : ℝ)
  have hq_nn : 0 ≤ (θ_a - α) / (2 * Real.pi) := div_nonneg (by linarith) (by positivity)
  have hj_le : (j_a : ℝ) ≤ (θ_a - α) / (2 * Real.pi) := Nat.floor_le hq_nn
  have hj_gt : (θ_a - α) / (2 * Real.pi) - 1 < (j_a : ℝ) := by
    have := Nat.lt_floor_add_one ((θ_a - α) / (2 * Real.pi)); linarith
  have hmul_q : 2 * Real.pi * ((θ_a - α) / (2 * Real.pi)) = θ_a - α := by field_simp [hpi.ne']
  have hθ0_ge : α ≤ θ_0 := by dsimp [θ_0]; nlinarith only [hj_le, hmul_q, hpi]
  have hθ0_lt : θ_0 < α + 2 * Real.pi := by dsimp [θ_0]; nlinarith only [hj_gt, hmul_q, hpi]
  have hcont_diff : ContinuousAt (fun s : ℝ =>
      u_g ((Real.log t : ℂ) + ((θ_b + s : ℝ) : ℂ) * I) -
        u_g ((Real.log t : ℂ) + ((θ_a + s : ℝ) : ℂ) * I)) 0 := by
    have hwa : (Real.log t : ℂ) + (θ_a : ℂ) * I ∈ almostFlatLogRegion r₂ R₂ α m₀ :=
      ⟨by simpa using Real.log_lt_log hr₂ ht1, by simpa using Real.log_lt_log (hr₂.trans ht1) ht2,
       by simp; exact ha_lo, by simp; linarith⟩
    have hwb : (Real.log t : ℂ) + (θ_b : ℂ) * I ∈ almostFlatLogRegion r₂ R₂ α m₀ :=
      ⟨by simpa using Real.log_lt_log hr₂ ht1, by simpa using Real.log_lt_log (hr₂.trans ht1) ht2,
       by simp; linarith, by simp; exact hb_hi⟩
    have hca_in : Continuous (fun s : ℝ => (Real.log t : ℂ) + ((θ_a + s : ℝ) : ℂ) * I) :=
      continuous_const.add ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul continuous_const)
    have hcb_in : Continuous (fun s : ℝ => (Real.log t : ℂ) + ((θ_b + s : ℝ) : ℂ) * I) :=
      continuous_const.add ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul continuous_const)
    have h0a : (Real.log t : ℂ) + ((θ_a + (0 : ℝ) : ℝ) : ℂ) * I = (Real.log t : ℂ) + (θ_a : ℂ) * I := by simp
    have h0b : (Real.log t : ℂ) + ((θ_b + (0 : ℝ) : ℝ) : ℂ) * I = (Real.log t : ℂ) + (θ_b : ℂ) * I := by simp
    have hca := ((mg_g.smooth _ (h0a.symm ▸ hwa)).continuousAt).comp
      (f := fun s : ℝ => (Real.log t : ℂ) + ((θ_a + s : ℝ) : ℂ) * I) hca_in.continuousAt
    have hcb := ((mg_g.smooth _ (h0b.symm ▸ hwb)).continuousAt).comp
      (f := fun s : ℝ => (Real.log t : ℂ) + ((θ_b + s : ℝ) : ℂ) * I) hcb_in.continuousAt
    exact hcb.sub hca
  have hev_le : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      u_g ((Real.log t : ℂ) + ((θ_b + s : ℝ) : ℂ) * I) -
        u_g ((Real.log t : ℂ) + ((θ_a + s : ℝ) : ℂ) * I) ≤ B_bound := by
    have hdiff_exp : Complex.exp (((θ_b - θ_a : ℝ) : ℂ) * I) = 1 := by
      rw [show ((θ_b - θ_a : ℝ) : ℂ) * I = (θ_b : ℂ) * I - (θ_a : ℂ) * I by push_cast; ring,
        Complex.exp_sub, hexp_ab, div_self (Complex.exp_ne_zero _)]
    obtain ⟨k_ab_z, hk_ab_z⟩ := Complex.exp_eq_one_iff.mp hdiff_exp
    have hk_ab_re : θ_b - θ_a = (k_ab_z : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hk_ab_z; simpa [mul_comm] using this
    have hk_ab_nn : 0 ≤ k_ab_z := by
      have : (0 : ℝ) ≤ (k_ab_z : ℝ) := by nlinarith only [hk_ab_re, hab, hpi]
      exact_mod_cast this
    set k_ab : ℕ := k_ab_z.toNat
    have hθb_eq : θ_b = θ_0 + 2 * Real.pi * ((j_a + k_ab : ℕ) : ℝ) := by
      have h1 : (k_ab : ℝ) = (k_ab_z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk_ab_nn
      dsimp only [θ_0]; push_cast; rw [h1]; linarith
    have hjab_le : j_a + k_ab ≤ m₀ - 1 := by
      have hlt : ((j_a + k_ab : ℕ) : ℝ) < (m₀ : ℝ) := by
        have : α + 2 * Real.pi * ((j_a + k_ab : ℕ) : ℝ) < α + 2 * Real.pi * (m₀ : ℝ) := by
          linarith [hθ0_ge, hθb_eq, hb_hi]
        nlinarith only [this, hpi]
      have : j_a + k_ab < m₀ := by exact_mod_cast hlt
      omega
    set δ_s : ℝ := min (α + 2 * Real.pi - θ_0) (α + 2 * Real.pi * (m₀ : ℝ) - θ_b)
    have hδs_pos : 0 < δ_s := lt_min (by linarith) (by linarith)
    filter_upwards [Ioo_mem_nhdsGT hδs_pos] with s hs
    have hs_lo : α < θ_0 + s := by linarith [hθ0_ge, hs.1]
    have hs_hi : θ_0 + s < α + 2 * Real.pi := by
      linarith [hs.2, min_le_left (α + 2 * Real.pi - θ_0) (α + 2 * Real.pi * (m₀ : ℝ) - θ_b)]
    have hwa0 : (Real.log t : ℂ) + ((θ_0 + s : ℝ) : ℂ) * I ∈ almostFlatLogRegion r₂ R₂ α m₀ :=
      ⟨by simpa using Real.log_lt_log hr₂ ht1, by simpa using Real.log_lt_log (hr₂.trans ht1) ht2,
       by simp; exact hs_lo,
       by simp
          have hm1 : (1 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀
          nlinarith only [hs_hi, hm1, hpi]⟩
    have hwa_in : (Real.log t : ℂ) + ((θ_a + s : ℝ) : ℂ) * I ∈ almostFlatLogRegion r₂ R₂ α m₀ := by
      have htop_lt : θ_0 + s + 2 * Real.pi * ((m₀ - 1 : ℕ) : ℝ) < α + 2 * Real.pi * (m₀ : ℝ) := by
        rw [Nat.cast_sub hm₀, Nat.cast_one]; linarith
      have hja_le_m : (j_a : ℝ) ≤ ((m₀ - 1 : ℕ) : ℝ) := by exact_mod_cast (show j_a ≤ m₀ - 1 by omega)
      refine ⟨by simpa using Real.log_lt_log hr₂ ht1, by simpa using Real.log_lt_log (hr₂.trans ht1) ht2,
        by simp; linarith [ha_lo, hs.1],
        by simp; have : θ_a + s = θ_0 + s + 2 * Real.pi * (j_a : ℝ) := by dsimp [θ_0]; ring
           rw [this]; nlinarith only [htop_lt, hja_le_m, hpi]⟩
    have hwb_in : (Real.log t : ℂ) + ((θ_b + s : ℝ) : ℂ) * I ∈ almostFlatLogRegion r₂ R₂ α m₀ :=
      ⟨by simpa using Real.log_lt_log hr₂ ht1, by simpa using Real.log_lt_log (hr₂.trans ht1) ht2,
       by simp; linarith [ha_lo, hab, hs.1],
       by simp; linarith [hs.2, min_le_right (α + 2 * Real.pi - θ_0) (α + 2 * Real.pi * (m₀ : ℝ) - θ_b)]⟩
    have htop_in : (Real.log t : ℂ) + ((θ_0 + s + 2 * Real.pi * ((m₀ - 1 : ℕ) : ℝ) : ℝ) : ℂ) * I ∈
        almostFlatLogRegion r₂ R₂ α m₀ := by
      have hm1 : ((m₀ - 1 : ℕ) : ℝ) = (m₀ : ℝ) - 1 := by rw [Nat.cast_sub hm₀, Nat.cast_one]
      exact ⟨by simpa using Real.log_lt_log hr₂ ht1, by simpa using Real.log_lt_log (hr₂.trans ht1) ht2,
        by simp; nlinarith [hs_lo, hpi, Nat.cast_nonneg (α := ℝ) (m₀ - 1)],
        by simp; rw [hm1]; linarith⟩
    have hle_a : u_g ((Real.log t : ℂ) + ((θ_0 + s : ℝ) : ℂ) * I) ≤
        u_g ((Real.log t : ℂ) + ((θ_a + s : ℝ) : ℂ) * I) := by
      by_cases hj0 : j_a = 0
      · have : θ_a + s = θ_0 + s := by dsimp [θ_0]; rw [hj0]; simp
        rw [this]
      · have heq : (Real.log t : ℂ) + ((θ_a + s : ℝ) : ℂ) * I =
            ((Real.log t : ℂ) + ((θ_0 + s : ℝ) : ℂ) * I) + (j_a : ℂ) * logarithmicGraphStep := by
          dsimp [θ_0, logarithmicGraphStep]; push_cast; ring
        rw [heq]; exact (cm1_spacer_ord_nat hord (Nat.pos_of_ne_zero hj0) hwa0 (heq ▸ hwa_in)).le
    have hle_b : u_g ((Real.log t : ℂ) + ((θ_b + s : ℝ) : ℂ) * I) ≤
        u_g ((Real.log t : ℂ) + ((θ_0 + s + 2 * Real.pi * ((m₀ - 1 : ℕ) : ℝ) : ℝ) : ℂ) * I) := by
      by_cases heq_m : j_a + k_ab = m₀ - 1
      · have : θ_b + s = θ_0 + s + 2 * Real.pi * ((m₀ - 1 : ℕ) : ℝ) := by rw [hθb_eq, heq_m]; ring
        rw [this]
      · set d_top : ℕ := (m₀ - 1) - (j_a + k_ab)
        have hd_pos : 0 < d_top := by omega
        have heq : (Real.log t : ℂ) + ((θ_0 + s + 2 * Real.pi * ((m₀ - 1 : ℕ) : ℝ) : ℝ) : ℂ) * I =
            ((Real.log t : ℂ) + ((θ_b + s : ℝ) : ℂ) * I) + (d_top : ℂ) * logarithmicGraphStep := by
          have hsum : ((m₀ - 1 : ℕ) : ℝ) = ((j_a + k_ab : ℕ) : ℝ) + (d_top : ℝ) := by
            exact_mod_cast (show m₀ - 1 = (j_a + k_ab) + d_top by omega)
          rw [hsum, hθb_eq]; unfold logarithmicGraphStep; push_cast; ring
        rw [heq]; exact (cm1_spacer_ord_nat hord hd_pos hwb_in (heq ▸ htop_in)).le
    linarith [hB (θ_0 + s) hs_lo hs_hi, hle_a, hle_b]
  have hlim := le_of_tendsto (hcont_diff.continuousWithinAt (s := Ioi 0)) hev_le
  simpa only [add_zero] using hlim

private theorem cm1_spacer_wall_var_from_k0
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {R₂ w_ext θ_mid α_c θ_w : ℝ} {Ψ : ℂ → barrierRegularLocus ctx.Q} {u_log : ℂ → ℝ}
    (hR₂_pos : 0 < R₂) (hw : 8 < w_ext)
    (mg : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ u_log (R₂ / 4) (2 * w_ext * R₂) α_c 1 spacerDeltaW)
    (hθw : Complex.exp ((θ_w : ℂ) * I) = Complex.exp ((θ_mid : ℂ) * I))
    (hlo : α_c + Real.pi / 3 < θ_w) (hhi : θ_w + Real.pi / 3 < α_c + 2 * Real.pi * (1 : ℕ))
    {z : ℂ} (hz : z ∈ cm1PolarSector (R₂ / 4) (2 * w_ext * R₂) θ_mid (Real.pi / 3)) :
    let k₀ : ℂ := ((17 / 20 : ℝ) * R₂ : ℂ) * Complex.exp ((θ_mid : ℂ) * I)
    |u_log (cm1SectorLog θ_w z) - u_log (cm1SectorLog θ_w k₀)| ≤ spacerDeltaW * (7 * ‖z‖) := by
  intro k₀
  have hk₀_rot : k₀ * Complex.exp (-((θ_mid : ℂ) * I)) = ((17 / 20 : ℝ) * R₂ : ℂ) := by
    dsimp only [k₀]; rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hrot_z : z * Complex.exp (-((θ_w : ℂ) * I)) = z * Complex.exp (-((θ_mid : ℂ) * I)) := by
    rw [Complex.exp_neg, Complex.exp_neg, hθw]
  have hrot_k : k₀ * Complex.exp (-((θ_w : ℂ) * I)) = ((17 / 20 : ℝ) * R₂ : ℂ) := by
    rw [Complex.exp_neg, hθw, ← Complex.exp_neg]; exact hk₀_rot
  set φ := Complex.arg (z * Complex.exp (-((θ_mid : ℂ) * I)))
  have hφ := abs_lt.mp hz.2.2.2
  have hlog_z : cm1SectorLog θ_w z = (Real.log ‖z‖ : ℂ) + ((θ_w + φ : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [cm1_sectorLog_re, cm1_sectorLog_im, hrot_z, φ]
  have hlog_k : cm1SectorLog θ_w k₀ = (Real.log ((17 / 20 : ℝ) * R₂) : ℂ) + (θ_w : ℂ) * I := by
    unfold cm1SectorLog
    rw [hrot_k, show ((17 / 20 : ℝ) * R₂ : ℂ) = (((17 / 20 : ℝ) * R₂ : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_log (by positivity)]
  have hz_pos : 0 < ‖z‖ := lt_trans (by positivity) hz.1
  have hgrad_xy : ∀ w ∈ almostFlatLogRegion (R₂ / 4) (2 * w_ext * R₂) α_c 1,
      |fderiv ℝ u_log w 1| ≤ spacerDeltaW * Real.exp w.re ∧
      |fderiv ℝ u_log w I| ≤ spacerDeltaW * Real.exp w.re := fun w hw' => by
    have hg := mg.gradient w hw'
    rw [show Real.exp (2 * w.re) = (Real.exp w.re) ^ 2 by rw [two_mul, Real.exp_add, sq]] at hg
    have hnn : 0 ≤ spacerDeltaW * Real.exp w.re := mul_nonneg spacerDeltaW_nonneg (Real.exp_pos _).le
    exact ⟨abs_le_of_sq_le_sq (by nlinarith [hg, sq_nonneg (fderiv ℝ u_log w I)]) hnn,
      abs_le_of_sq_le_sq (by nlinarith [hg, sq_nonneg (fderiv ℝ u_log w 1)]) hnn⟩
  set w_m : ℂ := (Real.log ‖z‖ : ℂ) + (θ_w : ℂ) * I
  have hrad : |u_log w_m - u_log (cm1SectorLog θ_w k₀)| ≤ spacerDeltaW * (‖z‖ + (17 / 20 : ℝ) * R₂) := by
    rw [hlog_k]
    let f : ℝ → ℝ := fun t => u_log ((t : ℂ) + (θ_w : ℂ) * I)
    have hf_in : ∀ t ∈ uIcc (Real.log ((17 / 20 : ℝ) * R₂)) (Real.log ‖z‖),
        (t : ℂ) + (θ_w : ℂ) * I ∈ almostFlatLogRegion (R₂ / 4) (2 * w_ext * R₂) α_c 1 := fun t ht =>
      ⟨by simpa using lt_of_lt_of_le (lt_min (Real.log_lt_log (by positivity) (by linarith)) (Real.log_lt_log (by positivity) hz.1)) ht.1,
       by simpa using lt_of_le_of_lt ht.2 (max_lt (Real.log_lt_log (by positivity) (by nlinarith)) (Real.log_lt_log hz_pos hz.2.1)),
       by simp; linarith, by simp; linarith⟩
    have hf_d : ∀ t ∈ uIcc (Real.log ((17 / 20 : ℝ) * R₂)) (Real.log ‖z‖),
        HasDerivAt f (fderiv ℝ u_log ((t : ℂ) + (θ_w : ℂ) * I) 1) t := fun t ht =>
      ((mg.smooth _ (hf_in t ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
        (by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((θ_w : ℂ) * I))
    have hmon : ∀ a b : ℝ, a ∈ uIcc (Real.log ((17 / 20 : ℝ) * R₂)) (Real.log ‖z‖) →
        b ∈ uIcc (Real.log ((17 / 20 : ℝ) * R₂)) (Real.log ‖z‖) → a ≤ b →
        |f b - f a| ≤ spacerDeltaW * (Real.exp b - Real.exp a) := by
      intro a b ha hb hab
      have hsub : Icc a b ⊆ uIcc (Real.log ((17 / 20 : ℝ) * R₂)) (Real.log ‖z‖) :=
        fun t ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
      have hfc : ContinuousOn f (Icc a b) := fun t ht => (hf_d t (hsub ht)).continuousAt.continuousWithinAt
      have h1 : (fun t => f t - spacerDeltaW * Real.exp t) b ≤ (fun t => f t - spacerDeltaW * Real.exp t) a := by
        apply antitoneOn_of_deriv_nonpos (f := fun t => f t - spacerDeltaW * Real.exp t) (convex_Icc a b)
        · exact hfc.sub (continuous_const.mul Real.continuous_exp).continuousOn
        · exact fun t ht => ((hf_d t (hsub (interior_subset ht))).differentiableAt.sub
            ((differentiableAt_const _).mul Real.differentiableAt_exp)).differentiableWithinAt
        · intro t ht
          have hd : HasDerivAt (fun y => f y - spacerDeltaW * Real.exp y)
              (fderiv ℝ u_log ((t : ℂ) + (θ_w : ℂ) * I) 1 - spacerDeltaW * Real.exp t) t :=
            (hf_d t (hsub (interior_subset ht))).sub ((Real.hasDerivAt_exp t).const_mul spacerDeltaW)
          rw [hd.deriv]
          have hle := (abs_le.mp (hgrad_xy _ (hf_in t (hsub (interior_subset ht)))).1).2
          rw [show ((t : ℂ) + (θ_w : ℂ) * I).re = t by simp] at hle; linarith
        · exact left_mem_Icc.mpr hab
        · exact right_mem_Icc.mpr hab
        · exact hab
      have h2 : (fun t => f t + spacerDeltaW * Real.exp t) a ≤ (fun t => f t + spacerDeltaW * Real.exp t) b := by
        apply monotoneOn_of_deriv_nonneg (f := fun t => f t + spacerDeltaW * Real.exp t) (convex_Icc a b)
        · exact hfc.add (continuous_const.mul Real.continuous_exp).continuousOn
        · exact fun t ht => ((hf_d t (hsub (interior_subset ht))).differentiableAt.add
            ((differentiableAt_const _).mul Real.differentiableAt_exp)).differentiableWithinAt
        · intro t ht
          have hd : HasDerivAt (fun y => f y + spacerDeltaW * Real.exp y)
              (fderiv ℝ u_log ((t : ℂ) + (θ_w : ℂ) * I) 1 + spacerDeltaW * Real.exp t) t :=
            (hf_d t (hsub (interior_subset ht))).add ((Real.hasDerivAt_exp t).const_mul spacerDeltaW)
          rw [hd.deriv]
          have hlo := (abs_le.mp (hgrad_xy _ (hf_in t (hsub (interior_subset ht)))).1).1
          rw [show ((t : ℂ) + (θ_w : ℂ) * I).re = t by simp] at hlo; linarith
        · exact left_mem_Icc.mpr hab
        · exact right_mem_Icc.mpr hab
        · exact hab
      dsimp only at h1 h2; exact abs_le.mpr ⟨by linarith, by linarith⟩
    rcases le_total (Real.log ((17 / 20 : ℝ) * R₂)) (Real.log ‖z‖) with hle | hle
    · have h := hmon _ _ left_mem_uIcc right_mem_uIcc hle
      rw [Real.exp_log hz_pos, Real.exp_log (by positivity)] at h
      exact h.trans (by nlinarith [spacerDeltaW_nonneg, hR₂_pos])
    · rw [abs_sub_comm]
      have h := hmon _ _ right_mem_uIcc left_mem_uIcc hle
      rw [Real.exp_log hz_pos, Real.exp_log (by positivity)] at h
      exact h.trans (by nlinarith [spacerDeltaW_nonneg, hz_pos])
  have hang : |u_log (cm1SectorLog θ_w z) - u_log w_m| ≤ spacerDeltaW * ‖z‖ * (Real.pi / 3) := by
    rw [hlog_z]
    let g : ℝ → ℝ := fun θ => u_log ((Real.log ‖z‖ : ℂ) + (θ : ℂ) * I)
    have hg_in : ∀ θ ∈ uIcc θ_w (θ_w + φ),
        (Real.log ‖z‖ : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion (R₂ / 4) (2 * w_ext * R₂) α_c 1 := fun θ hθ =>
      ⟨by simpa using Real.log_lt_log (by positivity) hz.1,
       by simpa using Real.log_lt_log hz_pos hz.2.1,
       by simp; exact lt_of_lt_of_le (lt_min (by linarith) (by linarith)) hθ.1,
       by simp; exact lt_of_le_of_lt hθ.2 (max_lt (by linarith) (by linarith))⟩
    have hg_d : ∀ θ ∈ uIcc θ_w (θ_w + φ),
        HasDerivAt g (fderiv ℝ u_log ((Real.log ‖z‖ : ℂ) + (θ : ℂ) * I) I) θ := fun θ hθ =>
      ((mg.smooth _ (hg_in θ hθ)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt θ
        (by simpa [one_mul] using ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const I).const_add (Real.log ‖z‖ : ℂ))
    have hnb : ∀ θ ∈ uIcc θ_w (θ_w + φ), ‖deriv g θ‖ ≤ spacerDeltaW * ‖z‖ := fun θ hθ => by
      rw [Real.norm_eq_abs, (hg_d θ hθ).deriv]
      have h1 := (hgrad_xy _ (hg_in θ hθ)).2
      rw [show ((Real.log ‖z‖ : ℂ) + (θ : ℂ) * I).re = Real.log ‖z‖ by simp, Real.exp_log hz_pos] at h1
      exact h1
    have hmv := (convex_uIcc θ_w (θ_w + φ)).norm_image_sub_le_of_norm_deriv_le
      (fun θ hθ => (hg_d θ hθ).differentiableAt) hnb left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    have hφ_sub : |(θ_w + φ) - θ_w| ≤ Real.pi / 3 := by
      rw [add_sub_cancel_left]; exact hz.2.2.2.le
    exact hmv.trans (mul_le_mul_of_nonneg_left hφ_sub (mul_nonneg spacerDeltaW_nonneg hz_pos.le))
  have htri := abs_add_le (u_log (cm1SectorLog θ_w z) - u_log w_m) (u_log w_m - u_log (cm1SectorLog θ_w k₀))
  rw [sub_add_sub_cancel] at htri
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hR2_le : R₂ < 4 * ‖z‖ := by linarith [hz.1]
  have hdw_nn : 0 ≤ spacerDeltaW := spacerDeltaW_nonneg
  have hrad2 : spacerDeltaW * (‖z‖ + (17 / 20 : ℝ) * R₂) ≤ spacerDeltaW * ((22 / 5 : ℝ) * ‖z‖) :=
    mul_le_mul_of_nonneg_left (by linarith only [hR2_le]) hdw_nn
  have hang2 : spacerDeltaW * ‖z‖ * (Real.pi / 3) ≤ spacerDeltaW * ((4 / 3 : ℝ) * ‖z‖) := by
    have h1 := mul_le_mul_of_nonneg_left (show Real.pi / 3 ≤ 4 / 3 by linarith only [hpi4])
      (mul_nonneg hdw_nn hz_pos.le)
    linarith only [h1]
  have htot : spacerDeltaW * ((22 / 5 : ℝ) * ‖z‖) + spacerDeltaW * ((4 / 3 : ℝ) * ‖z‖) ≤
      spacerDeltaW * (7 * ‖z‖) := by
    have h1 := mul_le_mul_of_nonneg_left (show (22 / 5 : ℝ) * ‖z‖ + (4 / 3 : ℝ) * ‖z‖ ≤ 7 * ‖z‖ by linarith only [hz_pos]) hdw_nn
    linarith only [h1]
  linarith only [htri, hrad, hang, hrad2, hang2, htot]

/-- Inner sector ordering, `TrappedWalls`/`TrappedScale` on `(r₂, R₂)`, and pinch-free propagation
of `TrappedPresence` from `p₀ = (3/2) r₂ e^{i θ_mid}` to `k₀ = (17/20) R₂ e^{i θ_mid}` for
`(v_lo_g, u_m)`, `(u_m, v_hi_g)`, and `(v_lo_g, v_hi_g)`. -/
private theorem cm1_spacer_inner_presence_and_handoff
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ_g : ℂ → barrierRegularLocus ctx.Q} {u_g u₁ u₃ : ℂ → ℝ}
    {r₂ r_E R₂ w_ext α τ₁ θ_mid θ_lo_g θ_hi_g : ℝ} {m₀ B_w k_M m : ℕ}
    (hw : 8 < w_ext) (hr₂ : 0 < r₂) (hr2E : 2 * r₂ ≤ r_E) (h48rE : 48 * r_E < R₂)
    (hRf : 48 * w_ext * R₂ < ctx.Rf) (hτ0 : 0 ≤ τ₁) (hτ1 : τ₁ ≤ 1 / 10 ^ 6)
    (hkM_lo : B_w + 3 ≤ k_M) (hkM_hi : k_M + m + B_w + 3 ≤ m₀)
    (mg_g : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r₂ R₂ α m₀ τ₁)
    (hord : ∀ w ∈ almostFlatLogRegion r₂ R₂ α m₀,
      w + logarithmicGraphStep ∈ almostFlatLogRegion r₂ R₂ α m₀ →
      u_g w < u_g (w + logarithmicGraphStep))
    (hheight : ∀ w ∈ almostFlatLogRegion r₂ R₂ α m₀,
      |u_g w| ≤ r₂ / 2 + τ₁ * Real.exp w.re)
    (hgap_all : ∀ (t θ : ℝ), r₂ < t → t < R₂ → α < θ → θ < α + 2 * Real.pi →
      u_g ((Real.log t : ℂ) + ((θ + 2 * Real.pi * ((m₀ - 1 : ℕ) : ℝ) : ℝ) : ℂ) * I) -
        u_g ((Real.log t : ℂ) + (θ : ℂ) * I) ≤ (1 / 6400 : ℝ) * t)
    (hpres : CM1SpacerVerticalPresence ctx u_g r₂ r_E α m₀)
    (hθ_lo : α + 2 * Real.pi * (k_M : ℝ) < θ_mid)
    (hθ_hi : θ_mid < α + 2 * Real.pi * ((k_M + m : ℕ) : ℝ))
    (hθlog_band : α + 2 * Real.pi < θ_lo_g ∧ θ_lo_g < α + 2 * Real.pi * ((1 + B_w : ℕ) : ℝ))
    (hθhig_band : α + 2 * Real.pi * ((m₀ - B_w - 1 : ℕ) : ℝ) < θ_hi_g ∧
      θ_hi_g < α + 2 * Real.pi * ((m₀ - 1 : ℕ) : ℝ))
    (hθlog_exp : Complex.exp ((θ_lo_g : ℂ) * I) = Complex.exp ((θ_mid : ℂ) * I))
    (hθhig_exp : Complex.exp ((θ_hi_g : ℂ) * I) = Complex.exp ((θ_mid : ℂ) * I))
    (hu₁_eq_vg : ∀ z ∈ cm1PolarSector (R₂ / 4) R₂ θ_mid (Real.pi / 3),
      u₁ z = u_g (cm1SectorLog θ_lo_g z))
    (hu₃_eq_vg : ∀ z ∈ cm1PolarSector (R₂ / 4) R₂ θ_mid (Real.pi / 3),
      u₃ z = u_g (cm1SectorLog θ_hi_g z)) :
    let v_lo_g : ℂ → ℝ := fun z => u_g (cm1SectorLog θ_lo_g z)
    let v_hi_g : ℂ → ℝ := fun z => u_g (cm1SectorLog θ_hi_g z)
    let u_m : ℂ → ℝ := fun z => u_g (cm1SectorLog θ_mid z)
    let p₀ : ℂ := (((3 / 2 : ℝ) * r₂ : ℝ) : ℂ) * Complex.exp ((θ_mid : ℂ) * I)
    let k₀ : ℂ := ((17 / 20 : ℝ) * R₂ : ℂ) * Complex.exp ((θ_mid : ℂ) * I)
    (∀ z ∈ cm1PolarSector r₂ R₂ θ_mid (Real.pi / 3), v_lo_g z < u_m z ∧ u_m z < v_hi_g z) ∧
    TrappedWalls ctx.Y (cm1PolarSector r₂ R₂ θ_mid (Real.pi / 3)) v_lo_g v_hi_g τ₁ ∧
    TrappedScale ctx.Y (cm1PolarSector r₂ R₂ θ_mid (Real.pi / 3)) v_lo_g v_hi_g
      (cm1PolarSector ((8 / 7 : ℝ) * r₂) ((8 / 9 : ℝ) * R₂) θ_mid (Real.pi / 4))
      (fun z => ‖z‖ / 64) ∧
    p₀ ∈ cm1PolarSector ((8 / 7 : ℝ) * r₂) ((8 / 9 : ℝ) * R₂) θ_mid (Real.pi / 4) ∧
    p₀ ∈ cm1PolarSector r₂ R₂ θ_mid (Real.pi / 3) ∧
    TrappedPresence ctx.Y (cm1PolarSector r₂ R₂ θ_mid (Real.pi / 3)) v_lo_g v_hi_g p₀ (‖p₀‖ / 64) ∧
    (∃ y : M, ctx.Y y ∈ trappedRegion (closedBall k₀ (R₂ / 40)) u₁ u_m) ∧
    (∃ y : M, ctx.Y y ∈ trappedRegion (closedBall k₀ (R₂ / 40)) u_m u₃) := by
  intro v_lo_g v_hi_g u_m p₀ k₀
  have hpi : 0 < Real.pi := Real.pi_pos
  have hR₂_pos : 0 < R₂ := by linarith only [hr₂, hr2E, h48rE]
  have hgap_lo_mid : θ_lo_g + 2 * Real.pi ≤ θ_mid := by
    have h1 : ((1 + B_w : ℕ) : ℝ) + 1 ≤ (k_M : ℝ) := by exact_mod_cast (show 1 + B_w + 1 ≤ k_M by omega)
    nlinarith only [hθlog_band.2, hθ_lo, h1, hpi]
  have hgap_mid_hi : θ_mid + 2 * Real.pi ≤ θ_hi_g := by
    have h1 : ((k_M + m : ℕ) : ℝ) + 1 ≤ ((m₀ - B_w - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show k_M + m + 1 ≤ m₀ - B_w - 1 by omega)
    nlinarith only [hθhig_band.1, hθ_hi, h1, hpi]
  have hord_nat : ∀ (w : ℂ) (k : ℕ), 0 < k → w ∈ almostFlatLogRegion r₂ R₂ α m₀ →
      w + (k : ℂ) * logarithmicGraphStep ∈ almostFlatLogRegion r₂ R₂ α m₀ →
      u_g w < u_g (w + (k : ℂ) * logarithmicGraphStep) := fun _ _ hk hw hw1 =>
    cm1_spacer_ord_nat hord hk hw hw1
  have hspan_bound : ∀ {t θ_a θ_b B_bound : ℝ}, r₂ < t → t < R₂ →
      α < θ_a → θ_a ≤ θ_b → θ_b < α + 2 * Real.pi * (m₀ : ℝ) →
      Complex.exp ((θ_a : ℂ) * I) = Complex.exp ((θ_b : ℂ) * I) →
      (∀ θ_0 : ℝ, α < θ_0 → θ_0 < α + 2 * Real.pi →
        u_g ((Real.log t : ℂ) + ((θ_0 + 2 * Real.pi * ((m₀ - 1 : ℕ) : ℝ) : ℝ) : ℂ) * I) -
          u_g ((Real.log t : ℂ) + (θ_0 : ℂ) * I) ≤ B_bound) →
      u_g ((Real.log t : ℂ) + (θ_b : ℂ) * I) - u_g ((Real.log t : ℂ) + (θ_a : ℂ) * I) ≤ B_bound :=
    fun ht1 ht2 ha hab hb hex hB => cm1_spacer_span_bound ctx hr₂ (by omega) mg_g hord ht1 ht2 ha hab hb hex hB
  have hθlog_m : α + Real.pi / 3 ≤ θ_lo_g ∧ θ_lo_g + Real.pi / 3 ≤ α + 2 * Real.pi * (m₀ : ℝ) :=
    ⟨by linarith only [hθlog_band.1, hpi], by
      have : ((1 + B_w : ℕ) : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast (show 1 + B_w + 1 ≤ m₀ by omega)
      nlinarith only [hθlog_band.2, this, hpi]⟩
  have hθmid_m : α + Real.pi / 3 ≤ θ_mid ∧ θ_mid + Real.pi / 3 ≤ α + 2 * Real.pi * (m₀ : ℝ) :=
    ⟨by have : (1 : ℝ) ≤ (k_M : ℝ) := by exact_mod_cast (show 1 ≤ k_M by omega)
        nlinarith only [hθ_lo, this, hpi],
     by have : ((k_M + m : ℕ) : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast (show k_M + m + 1 ≤ m₀ by omega)
        nlinarith only [hθ_hi, this, hpi]⟩
  have hθhig_m : α + Real.pi / 3 ≤ θ_hi_g ∧ θ_hi_g + Real.pi / 3 ≤ α + 2 * Real.pi * (m₀ : ℝ) :=
    ⟨by have : (1 : ℝ) ≤ ((m₀ - B_w - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m₀ - B_w - 1 by omega)
        nlinarith only [hθhig_band.1, this, hpi],
     by have : ((m₀ - 1 : ℕ) : ℝ) = (m₀ : ℝ) - 1 := by rw [Nat.cast_sub (show 1 ≤ m₀ by omega), Nat.cast_one]
        nlinarith only [hθhig_band.2, this, hpi]⟩
  have hord_g_sec : ∀ z ∈ cm1PolarSector r₂ R₂ θ_mid (Real.pi / 3),
      v_lo_g z < u_m z ∧ u_m z < v_hi_g z := by
    intro z hz
    have harg := abs_lt.mp hz.2.2.2
    have hmem_g : ∀ θ_a : ℝ, Complex.exp ((θ_a : ℂ) * I) = Complex.exp ((θ_mid : ℂ) * I) →
        α + Real.pi / 3 ≤ θ_a → θ_a + Real.pi / 3 ≤ α + 2 * Real.pi * (m₀ : ℝ) →
        cm1SectorLog θ_a z ∈ almostFlatLogRegion r₂ R₂ α m₀ := fun θ_a he h1 h2 => by
      have hr : z * Complex.exp (-((θ_a : ℂ) * I)) = z * Complex.exp (-((θ_mid : ℂ) * I)) := by
        rw [Complex.exp_neg, Complex.exp_neg, he]
      exact ⟨by rw [cm1_sectorLog_re]; exact Real.log_lt_log hr₂ hz.1,
        by rw [cm1_sectorLog_re]; exact Real.log_lt_log (hr₂.trans hz.1) hz.2.1,
        by rw [cm1_sectorLog_im, hr]; linarith only [h1, harg.1],
        by rw [cm1_sectorLog_im, hr]; linarith only [h2, harg.2]⟩
    have hm_lo := hmem_g θ_lo_g hθlog_exp hθlog_m.1 hθlog_m.2
    have hm_mid := hmem_g θ_mid rfl hθmid_m.1 hθmid_m.2
    have hm_hi := hmem_g θ_hi_g hθhig_exp hθhig_m.1 hθhig_m.2
    have hstep_pos : ∀ {θ_a θ_b : ℝ}, Complex.exp ((θ_a : ℂ) * I) = Complex.exp ((θ_b : ℂ) * I) →
        θ_a + 2 * Real.pi ≤ θ_b →
        cm1SectorLog θ_a z ∈ almostFlatLogRegion r₂ R₂ α m₀ →
        cm1SectorLog θ_b z ∈ almostFlatLogRegion r₂ R₂ α m₀ →
        u_g (cm1SectorLog θ_a z) < u_g (cm1SectorLog θ_b z) := by
      intro θ_a θ_b hab hle ha hb
      have h1 : Complex.exp (((θ_b - θ_a : ℝ) : ℂ) * I) = 1 := by
        rw [show ((θ_b - θ_a : ℝ) : ℂ) * I = (θ_b : ℂ) * I - (θ_a : ℂ) * I by push_cast; ring,
          Complex.exp_sub, hab, div_self (Complex.exp_ne_zero _)]
      obtain ⟨k_z, hk_z⟩ := Complex.exp_eq_one_iff.mp h1
      have hre : θ_b - θ_a = (k_z : ℝ) * (2 * Real.pi) := by
        have := congrArg Complex.im hk_z; simpa [mul_comm] using this
      have hk_pos_z : 1 ≤ k_z := by
        have : (1 : ℝ) ≤ (k_z : ℝ) := by nlinarith only [hre, hle, hpi]
        exact_mod_cast this
      set k_n : ℕ := k_z.toNat
      have hk_n_pos : 0 < k_n := by omega
      have hlog_eq : cm1SectorLog θ_b z = cm1SectorLog θ_a z + (k_n : ℂ) * logarithmicGraphStep := by
        have hknR : (k_n : ℝ) = (k_z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
        have hrot_ab : z * Complex.exp (-((θ_b : ℂ) * I)) = z * Complex.exp (-((θ_a : ℂ) * I)) := by
          rw [Complex.exp_neg, Complex.exp_neg, hab]
        rw [← hknR] at hre
        unfold cm1SectorLog logarithmicGraphStep
        rw [hrot_ab, show θ_b = θ_a + (k_n : ℝ) * (2 * Real.pi) by linarith only [hre]]; push_cast; ring
      rw [hlog_eq]; exact hord_nat _ k_n hk_n_pos ha (hlog_eq ▸ hb)
    exact ⟨hstep_pos hθlog_exp hgap_lo_mid hm_lo hm_mid,
      hstep_pos hθhig_exp.symm hgap_mid_hi hm_mid hm_hi⟩
  have hthin_g : ∀ (θ_a θ_b : ℝ), Complex.exp ((θ_a : ℂ) * I) = Complex.exp ((θ_mid : ℂ) * I) →
      Complex.exp ((θ_b : ℂ) * I) = Complex.exp ((θ_mid : ℂ) * I) →
      α + Real.pi / 3 ≤ θ_a → θ_a ≤ θ_b → θ_b + Real.pi / 3 ≤ α + 2 * Real.pi * (m₀ : ℝ) →
      ∀ z ∈ cm1PolarSector ((8 / 7 : ℝ) * r₂) ((8 / 9 : ℝ) * R₂) θ_mid (Real.pi / 4),
        |u_g (cm1SectorLog θ_b z) - u_g (cm1SectorLog θ_a z)| ≤ ‖z‖ / 6400 := by
    intro θ_a θ_b hea heb ha_lo hab hb_hi z hz
    have hz_lo : r₂ < ‖z‖ := by linarith only [hz.1, hr₂]
    have hz_hi : ‖z‖ < R₂ := by linarith only [hz.2.1, hR₂_pos]
    have hrot_a : z * Complex.exp (-((θ_a : ℂ) * I)) = z * Complex.exp (-((θ_mid : ℂ) * I)) := by
      rw [Complex.exp_neg, Complex.exp_neg, hea]
    have hrot_b : z * Complex.exp (-((θ_b : ℂ) * I)) = z * Complex.exp (-((θ_mid : ℂ) * I)) := by
      rw [Complex.exp_neg, Complex.exp_neg, heb]
    set φ := Complex.arg (z * Complex.exp (-((θ_mid : ℂ) * I)))
    have hφ := abs_lt.mp hz.2.2.2
    have hlog_a : cm1SectorLog θ_a z = (Real.log ‖z‖ : ℂ) + ((θ_a + φ : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [cm1_sectorLog_re, cm1_sectorLog_im, hrot_a, φ]
    have hlog_b : cm1SectorLog θ_b z = (Real.log ‖z‖ : ℂ) + ((θ_b + φ : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [cm1_sectorLog_re, cm1_sectorLog_im, hrot_b, φ]
    rw [hlog_a, hlog_b]
    have hexp_ab : Complex.exp (((θ_a + φ : ℝ) : ℂ) * I) = Complex.exp (((θ_b + φ : ℝ) : ℂ) * I) := by
      rw [show ((θ_a + φ : ℝ) : ℂ) * I = (θ_a : ℂ) * I + (φ : ℂ) * I by push_cast; ring,
        show ((θ_b + φ : ℝ) : ℂ) * I = (θ_b : ℂ) * I + (φ : ℂ) * I by push_cast; ring,
        Complex.exp_add, Complex.exp_add, hea, heb]
    have hup := hspan_bound hz_lo hz_hi (by linarith only [ha_lo, hφ.1, hpi])
      (by linarith only [hab]) (by linarith only [hb_hi, hφ.2, hpi]) hexp_ab
      (fun θ_0 h1 h2 => hgap_all ‖z‖ θ_0 hz_lo hz_hi h1 h2)
    have hge0 : 0 ≤ u_g ((Real.log ‖z‖ : ℂ) + ((θ_b + φ : ℝ) : ℂ) * I) -
        u_g ((Real.log ‖z‖ : ℂ) + ((θ_a + φ : ℝ) : ℂ) * I) := by
      rcases hab.eq_or_lt with rfl | hlt
      · simp
      · have hdiff_exp : Complex.exp (((θ_b - θ_a : ℝ) : ℂ) * I) = 1 := by
          rw [show ((θ_b - θ_a : ℝ) : ℂ) * I = (θ_b : ℂ) * I - (θ_a : ℂ) * I by push_cast; ring,
            Complex.exp_sub, hea, heb, div_self (Complex.exp_ne_zero _)]
        obtain ⟨k_z, hk_z⟩ := Complex.exp_eq_one_iff.mp hdiff_exp
        have hre : θ_b - θ_a = (k_z : ℝ) * (2 * Real.pi) := by
          have := congrArg Complex.im hk_z; simpa [mul_comm] using this
        have hk_pos : 0 < k_z := by
          have : (0 : ℝ) < (k_z : ℝ) := by nlinarith only [hre, hlt, hpi]
          exact_mod_cast this
        set k_n : ℕ := k_z.toNat
        have hknR : (k_n : ℝ) = (k_z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
        rw [← hknR] at hre
        have hlog_step : (Real.log ‖z‖ : ℂ) + ((θ_b + φ : ℝ) : ℂ) * I =
            ((Real.log ‖z‖ : ℂ) + ((θ_a + φ : ℝ) : ℂ) * I) + (k_n : ℂ) * logarithmicGraphStep := by
          rw [show θ_b = θ_a + (k_n : ℝ) * (2 * Real.pi) by linarith only [hre]]; unfold logarithmicGraphStep; push_cast; ring
        have hwa : (Real.log ‖z‖ : ℂ) + ((θ_a + φ : ℝ) : ℂ) * I ∈ almostFlatLogRegion r₂ R₂ α m₀ :=
          ⟨by simpa using Real.log_lt_log hr₂ hz_lo, by simpa using Real.log_lt_log (hr₂.trans hz_lo) hz_hi,
           by simp; linarith only [ha_lo, hφ.1, hpi], by simp; linarith only [hab, hb_hi, hφ.2, hpi]⟩
        have hwb : (Real.log ‖z‖ : ℂ) + ((θ_b + φ : ℝ) : ℂ) * I ∈ almostFlatLogRegion r₂ R₂ α m₀ :=
          ⟨by simpa using Real.log_lt_log hr₂ hz_lo, by simpa using Real.log_lt_log (hr₂.trans hz_lo) hz_hi,
           by simp; linarith only [ha_lo, hab, hφ.1, hpi], by simp; linarith only [hb_hi, hφ.2, hpi]⟩
        rw [hlog_step]; linarith only [hord_nat _ k_n (by omega) hwa (hlog_step ▸ hwb)]
    rw [abs_of_nonneg hge0]; linarith only [hup]
  have hroom_g : ∀ (θ_a θ_b : ℝ), Complex.exp ((θ_a : ℂ) * I) = Complex.exp ((θ_mid : ℂ) * I) →
      Complex.exp ((θ_b : ℂ) * I) = Complex.exp ((θ_mid : ℂ) * I) →
      α + Real.pi / 3 ≤ θ_a → θ_a + Real.pi / 3 ≤ α + 2 * Real.pi * (m₀ : ℝ) →
      α + Real.pi / 3 ≤ θ_b → θ_b + Real.pi / 3 ≤ α + 2 * Real.pi * (m₀ : ℝ) →
      ∀ z ∈ cm1PolarSector ((8 / 7 : ℝ) * r₂) ((8 / 9 : ℝ) * R₂) θ_mid (Real.pi / 4),
        ‖z‖ + |u_g (cm1SectorLog θ_a z)| + |u_g (cm1SectorLog θ_b z)| + ‖z‖ / 8 < ctx.Rf := by
    intro θ_a θ_b hea heb ha1 ha2 hb1 hb2 z hz
    have hz_lo : r₂ < ‖z‖ := by linarith only [hz.1, hr₂]
    have hz_hi : ‖z‖ < R₂ := by linarith only [hz.2.1, hR₂_pos]
    have hha : |u_g (cm1SectorLog θ_a z)| ≤ r₂ / 2 + τ₁ * ‖z‖ := by
      have hrot : z * Complex.exp (-((θ_a : ℂ) * I)) = z * Complex.exp (-((θ_mid : ℂ) * I)) := by
        rw [Complex.exp_neg, Complex.exp_neg, hea]
      have harg := abs_lt.mp hz.2.2.2
      have hm : cm1SectorLog θ_a z ∈ almostFlatLogRegion r₂ R₂ α m₀ :=
        ⟨by rw [cm1_sectorLog_re]; exact Real.log_lt_log hr₂ hz_lo,
         by rw [cm1_sectorLog_re]; exact Real.log_lt_log (hr₂.trans hz_lo) hz_hi,
         by rw [cm1_sectorLog_im, hrot]; linarith only [ha1, harg.1, hpi],
         by rw [cm1_sectorLog_im, hrot]; linarith only [ha2, harg.2, hpi]⟩
      simpa [cm1_sectorLog_re, Real.exp_log (hr₂.trans hz_lo)] using hheight _ hm
    have hhb : |u_g (cm1SectorLog θ_b z)| ≤ r₂ / 2 + τ₁ * ‖z‖ := by
      have hrot : z * Complex.exp (-((θ_b : ℂ) * I)) = z * Complex.exp (-((θ_mid : ℂ) * I)) := by
        rw [Complex.exp_neg, Complex.exp_neg, heb]
      have harg := abs_lt.mp hz.2.2.2
      have hm : cm1SectorLog θ_b z ∈ almostFlatLogRegion r₂ R₂ α m₀ :=
        ⟨by rw [cm1_sectorLog_re]; exact Real.log_lt_log hr₂ hz_lo,
         by rw [cm1_sectorLog_re]; exact Real.log_lt_log (hr₂.trans hz_lo) hz_hi,
         by rw [cm1_sectorLog_im, hrot]; linarith only [hb1, harg.1, hpi],
         by rw [cm1_sectorLog_im, hrot]; linarith only [hb2, harg.2, hpi]⟩
      simpa [cm1_sectorLog_re, Real.exp_log (hr₂.trans hz_lo)] using hheight _ hm
    have hτz : τ₁ * ‖z‖ ≤ (1 / 10 ^ 6 : ℝ) * R₂ := by
      nlinarith only [hτ0, hτ1, hz_lo, hz_hi, hr₂]
    nlinarith only [hha, hhb, hτz, hz_hi, hr₂, hr2E, h48rE, hRf, hw, hR₂_pos]
  obtain ⟨hw_lm, hs_lm, -, -, -, -, -⟩ := cm1_spacer_two_sheets_trapped_walls ctx hr₂ hτ0 (by linarith only [hτ1])
    hτ0 le_rfl hτ0 le_rfl mg_g mg_g hθlog_exp rfl hθlog_m.1 hθlog_m.2 hθmid_m.1 hθmid_m.2 le_rfl le_rfl
    (hthin_g θ_lo_g θ_mid hθlog_exp rfl hθlog_m.1 (by linarith only [hgap_lo_mid, hpi]) hθmid_m.2)
    (hroom_g θ_lo_g θ_mid hθlog_exp rfl hθlog_m.1 hθlog_m.2 hθmid_m.1 hθmid_m.2)
  obtain ⟨hw_mh, hs_mh, -, -, -, -, -⟩ := cm1_spacer_two_sheets_trapped_walls ctx hr₂ hτ0 (by linarith only [hτ1])
    hτ0 le_rfl hτ0 le_rfl mg_g mg_g rfl hθhig_exp hθmid_m.1 hθmid_m.2 hθhig_m.1 hθhig_m.2 le_rfl le_rfl
    (hthin_g θ_mid θ_hi_g rfl hθhig_exp hθmid_m.1 (by linarith only [hgap_mid_hi, hpi]) hθhig_m.2)
    (hroom_g θ_mid θ_hi_g rfl hθhig_exp hθmid_m.1 hθmid_m.2 hθhig_m.1 hθhig_m.2)
  obtain ⟨hw_lh, hs_lh, -, -, -, -, -⟩ := cm1_spacer_two_sheets_trapped_walls ctx hr₂ hτ0 (by linarith only [hτ1])
    hτ0 le_rfl hτ0 le_rfl mg_g mg_g hθlog_exp hθhig_exp hθlog_m.1 hθlog_m.2 hθhig_m.1 hθhig_m.2 le_rfl le_rfl
    (hthin_g θ_lo_g θ_hi_g hθlog_exp hθhig_exp hθlog_m.1 (by linarith only [hgap_lo_mid, hgap_mid_hi, hpi]) hθhig_m.2)
    (hroom_g θ_lo_g θ_hi_g hθlog_exp hθhig_exp hθlog_m.1 hθlog_m.2 hθhig_m.1 hθhig_m.2)
  have hp₀_norm : ‖p₀‖ = (3 / 2 : ℝ) * r₂ := by
    dsimp only [p₀]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hp₀_rot : p₀ * Complex.exp (-((θ_mid : ℂ) * I)) = (((3 / 2 : ℝ) * r₂ : ℝ) : ℂ) := by
    dsimp only [p₀]; rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hp₀_V : p₀ ∈ cm1PolarSector ((8 / 7 : ℝ) * r₂) ((8 / 9 : ℝ) * R₂) θ_mid (Real.pi / 4) :=
    ⟨by rw [hp₀_norm]; linarith only [hr₂],
     by rw [hp₀_norm]; linarith only [hr₂, hr2E, h48rE],
     by rw [hp₀_rot]; simp; positivity,
     by rw [hp₀_rot, Complex.arg_ofReal_of_nonneg (by positivity), abs_zero]; positivity⟩
  have hp₀_U : p₀ ∈ cm1PolarSector r₂ R₂ θ_mid (Real.pi / 3) :=
    ⟨by rw [hp₀_norm]; linarith only [hr₂],
     by rw [hp₀_norm]; linarith only [hr₂, hr2E, h48rE], hp₀_V.2.2.1,
     hp₀_V.2.2.2.trans (by linarith only [hpi])⟩
  have hp₀_log : ∀ θ_a : ℝ, Complex.exp ((θ_a : ℂ) * I) = Complex.exp ((θ_mid : ℂ) * I) →
      cm1SectorLog θ_a p₀ = (Real.log ((3 / 2 : ℝ) * r₂) : ℂ) + (θ_a : ℂ) * I := fun θ_a ha => by
    have hrot : p₀ * Complex.exp (-((θ_a : ℂ) * I)) = (((3 / 2 : ℝ) * r₂ : ℝ) : ℂ) := by
      rw [Complex.exp_neg, ha, ← Complex.exp_neg]; exact hp₀_rot
    unfold cm1SectorLog
    rw [hrot, Complex.ofReal_log (by positivity)]
  have hpres_p0_lm : TrappedPresence ctx.Y (cm1PolarSector r₂ R₂ θ_mid (Real.pi / 3)) v_lo_g u_m p₀ (‖p₀‖ / 64) := by
    have hw_lo_E : cm1SectorLog θ_lo_g p₀ ∈ almostFlatLogRegion r₂ r_E α m₀ := by
      rw [hp₀_log θ_lo_g hθlog_exp]
      exact ⟨by simpa using Real.log_lt_log hr₂ (by linarith only [hr₂]),
        by simpa using Real.log_lt_log (by positivity) (by linarith only [hr₂, hr2E]),
        by simp; linarith only [hθlog_band.1, hpi], by simp; linarith only [hθlog_m.2, hpi]⟩
    have hw_lo_step_E : cm1SectorLog θ_lo_g p₀ + logarithmicGraphStep ∈ almostFlatLogRegion r₂ r_E α m₀ := by
      rw [hp₀_log θ_lo_g hθlog_exp]
      have h1 : ((1 + B_w : ℕ) : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast (show 1 + B_w + 1 ≤ m₀ by omega)
      exact ⟨by simpa [logarithmicGraphStep] using Real.log_lt_log hr₂ (by linarith only [hr₂]),
        by simpa [logarithmicGraphStep] using Real.log_lt_log (by positivity) (by linarith only [hr₂, hr2E]),
        by simp [logarithmicGraphStep]; linarith only [hθlog_band.1, hpi],
        by simp [logarithmicGraphStep]; nlinarith only [hθlog_band.2, h1, hpi]⟩
    obtain ⟨q, hq_proj, hq_lo, hq_hi⟩ := hpres _ hw_lo_E hw_lo_step_E
    have hq_exp : Complex.exp (cm1SectorLog θ_lo_g p₀) = p₀ := by
      rw [hp₀_log θ_lo_g hθlog_exp, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by positivity), hθlog_exp]
    have hstep_le_mid : u_g (cm1SectorLog θ_lo_g p₀ + logarithmicGraphStep) ≤ u_m p₀ := by
      rw [hp₀_log θ_lo_g hθlog_exp]; dsimp only [u_m]; rw [hp₀_log θ_mid rfl]
      rcases hgap_lo_mid.eq_or_lt with heq | hlt
      · have : (Real.log ((3 / 2 : ℝ) * r₂) : ℂ) + (θ_lo_g : ℂ) * I + logarithmicGraphStep =
            (Real.log ((3 / 2 : ℝ) * r₂) : ℂ) + (θ_mid : ℂ) * I := by
          rw [← heq]; unfold logarithmicGraphStep; push_cast; ring
        rw [this]
      · have h1 : Complex.exp (((θ_mid - (θ_lo_g + 2 * Real.pi) : ℝ) : ℂ) * I) = 1 := by
          rw [show ((θ_mid - (θ_lo_g + 2 * Real.pi) : ℝ) : ℂ) * I =
            (θ_mid : ℂ) * I - ((θ_lo_g : ℂ) * I + 2 * Real.pi * I) by push_cast; ring,
            Complex.exp_sub, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hθlog_exp,
            div_self (Complex.exp_ne_zero _)]
        obtain ⟨k_z, hk_z⟩ := Complex.exp_eq_one_iff.mp h1
        have hre : θ_mid - (θ_lo_g + 2 * Real.pi) = (k_z : ℝ) * (2 * Real.pi) := by
          have := congrArg Complex.im hk_z; simpa [mul_comm] using this
        have hk_pos : 0 < k_z := by
          have : (0 : ℝ) < (k_z : ℝ) := by nlinarith only [hre, hlt, hpi]
          exact_mod_cast this
        set k_n : ℕ := k_z.toNat
        have hknR : (k_n : ℝ) = (k_z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
        rw [← hknR] at hre
        have heq_m : (Real.log ((3 / 2 : ℝ) * r₂) : ℂ) + (θ_mid : ℂ) * I =
            ((Real.log ((3 / 2 : ℝ) * r₂) : ℂ) + (θ_lo_g : ℂ) * I + logarithmicGraphStep) +
              (k_n : ℂ) * logarithmicGraphStep := by
          rw [show θ_mid = θ_lo_g + 2 * Real.pi + (k_n : ℝ) * (2 * Real.pi) by linarith only [hre]]
          unfold logarithmicGraphStep; push_cast; ring
        have hwa : (Real.log ((3 / 2 : ℝ) * r₂) : ℂ) + (θ_lo_g : ℂ) * I + logarithmicGraphStep ∈
            almostFlatLogRegion r₂ R₂ α m₀ := by
          have h := hw_lo_step_E; rw [hp₀_log θ_lo_g hθlog_exp] at h
          exact ⟨h.1, h.2.1.trans (Real.log_lt_log (by linarith only [hr₂, hr2E]) (by linarith only [hr₂, hr2E, h48rE])),
            h.2.2.1, h.2.2.2⟩
        have hwb : (Real.log ((3 / 2 : ℝ) * r₂) : ℂ) + (θ_mid : ℂ) * I ∈ almostFlatLogRegion r₂ R₂ α m₀ :=
          ⟨by simpa using Real.log_lt_log hr₂ (by linarith only [hr₂]),
           by simpa using Real.log_lt_log (by positivity) (by linarith only [hr₂, hr2E, h48rE]),
           by simp; linarith only [hθmid_m.1, hpi], by simp; linarith only [hθmid_m.2, hpi]⟩
        rw [heq_m]; exact (hord_nat _ k_n (by omega) hwa (heq_m ▸ hwb)).le
    have hwide : u_m p₀ - v_lo_g p₀ < 2 * (‖p₀‖ / 64) := by
      have hth := hthin_g θ_lo_g θ_mid hθlog_exp rfl hθlog_m.1 (by linarith only [hgap_lo_mid, hpi]) hθmid_m.2 p₀ hp₀_V
      have hpos : 0 < ‖p₀‖ := by rw [hp₀_norm]; positivity
      linarith only [(abs_le.mp hth).2, hpos]
    exact trapped_presence_of_vertical hp₀_U (hq_proj.trans hq_exp) hq_lo (hq_hi.trans_le hstep_le_mid) hwide
  have hpres_p0_mh : TrappedPresence ctx.Y (cm1PolarSector r₂ R₂ θ_mid (Real.pi / 3)) u_m v_hi_g p₀ (‖p₀‖ / 64) := by
    have hw_m_E : cm1SectorLog θ_mid p₀ ∈ almostFlatLogRegion r₂ r_E α m₀ := by
      rw [hp₀_log θ_mid rfl]
      exact ⟨by simpa using Real.log_lt_log hr₂ (by linarith only [hr₂]),
        by simpa using Real.log_lt_log (by positivity) (by linarith only [hr₂, hr2E]),
        by simp; linarith only [hθmid_m.1, hpi], by simp; linarith only [hθmid_m.2, hpi]⟩
    have hw_m_step_E : cm1SectorLog θ_mid p₀ + logarithmicGraphStep ∈ almostFlatLogRegion r₂ r_E α m₀ := by
      rw [hp₀_log θ_mid rfl]
      have h1 : ((k_M + m : ℕ) : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast (show k_M + m + 1 ≤ m₀ by omega)
      exact ⟨by simpa [logarithmicGraphStep] using Real.log_lt_log hr₂ (by linarith only [hr₂]),
        by simpa [logarithmicGraphStep] using Real.log_lt_log (by positivity) (by linarith only [hr₂, hr2E]),
        by simp [logarithmicGraphStep]; linarith only [hθmid_m.1, hpi],
        by simp [logarithmicGraphStep]; nlinarith only [hθ_hi, h1, hpi]⟩
    obtain ⟨q, hq_proj, hq_lo, hq_hi⟩ := hpres _ hw_m_E hw_m_step_E
    have hq_exp : Complex.exp (cm1SectorLog θ_mid p₀) = p₀ := by
      rw [hp₀_log θ_mid rfl, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by positivity)]
    have hstep_le_hi : u_g (cm1SectorLog θ_mid p₀ + logarithmicGraphStep) ≤ v_hi_g p₀ := by
      rw [hp₀_log θ_mid rfl]; dsimp only [v_hi_g]; rw [hp₀_log θ_hi_g hθhig_exp]
      rcases hgap_mid_hi.eq_or_lt with heq | hlt
      · have : (Real.log ((3 / 2 : ℝ) * r₂) : ℂ) + (θ_mid : ℂ) * I + logarithmicGraphStep =
            (Real.log ((3 / 2 : ℝ) * r₂) : ℂ) + (θ_hi_g : ℂ) * I := by
          rw [← heq]; unfold logarithmicGraphStep; push_cast; ring
        rw [this]
      · have h1 : Complex.exp (((θ_hi_g - (θ_mid + 2 * Real.pi) : ℝ) : ℂ) * I) = 1 := by
          rw [show ((θ_hi_g - (θ_mid + 2 * Real.pi) : ℝ) : ℂ) * I =
            (θ_hi_g : ℂ) * I - ((θ_mid : ℂ) * I + 2 * Real.pi * I) by push_cast; ring,
            Complex.exp_sub, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hθhig_exp,
            div_self (Complex.exp_ne_zero _)]
        obtain ⟨k_z, hk_z⟩ := Complex.exp_eq_one_iff.mp h1
        have hre : θ_hi_g - (θ_mid + 2 * Real.pi) = (k_z : ℝ) * (2 * Real.pi) := by
          have := congrArg Complex.im hk_z; simpa [mul_comm] using this
        have hk_pos : 0 < k_z := by
          have : (0 : ℝ) < (k_z : ℝ) := by nlinarith only [hre, hlt, hpi]
          exact_mod_cast this
        set k_n : ℕ := k_z.toNat
        have hknR : (k_n : ℝ) = (k_z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
        rw [← hknR] at hre
        have heq_m : (Real.log ((3 / 2 : ℝ) * r₂) : ℂ) + (θ_hi_g : ℂ) * I =
            ((Real.log ((3 / 2 : ℝ) * r₂) : ℂ) + (θ_mid : ℂ) * I + logarithmicGraphStep) +
              (k_n : ℂ) * logarithmicGraphStep := by
          rw [show θ_hi_g = θ_mid + 2 * Real.pi + (k_n : ℝ) * (2 * Real.pi) by linarith only [hre]]
          unfold logarithmicGraphStep; push_cast; ring
        have hwa : (Real.log ((3 / 2 : ℝ) * r₂) : ℂ) + (θ_mid : ℂ) * I + logarithmicGraphStep ∈
            almostFlatLogRegion r₂ R₂ α m₀ := by
          have h := hw_m_step_E; rw [hp₀_log θ_mid rfl] at h
          exact ⟨h.1, h.2.1.trans (Real.log_lt_log (by linarith only [hr₂, hr2E]) (by linarith only [hr₂, hr2E, h48rE])),
            h.2.2.1, h.2.2.2⟩
        have hwb : (Real.log ((3 / 2 : ℝ) * r₂) : ℂ) + (θ_hi_g : ℂ) * I ∈ almostFlatLogRegion r₂ R₂ α m₀ :=
          ⟨by simpa using Real.log_lt_log hr₂ (by linarith only [hr₂]),
           by simpa using Real.log_lt_log (by positivity) (by linarith only [hr₂, hr2E, h48rE]),
           by simp; linarith only [hθhig_m.1, hpi], by simp; linarith only [hθhig_m.2, hpi]⟩
        rw [heq_m]; exact (hord_nat _ k_n (by omega) hwa (heq_m ▸ hwb)).le
    have hwide : v_hi_g p₀ - u_m p₀ < 2 * (‖p₀‖ / 64) := by
      have hth := hthin_g θ_mid θ_hi_g rfl hθhig_exp hθmid_m.1 (by linarith only [hgap_mid_hi, hpi]) hθhig_m.2 p₀ hp₀_V
      have hpos : 0 < ‖p₀‖ := by rw [hp₀_norm]; positivity
      linarith only [(abs_le.mp hth).2, hpos]
    exact trapped_presence_of_vertical hp₀_U (hq_proj.trans hq_exp) hq_lo (hq_hi.trans_le hstep_le_hi) hwide
  have hpres_p0_lh : TrappedPresence ctx.Y (cm1PolarSector r₂ R₂ θ_mid (Real.pi / 3)) v_lo_g v_hi_g p₀ (‖p₀‖ / 64) := by
    have hw_lo_E : cm1SectorLog θ_lo_g p₀ ∈ almostFlatLogRegion r₂ r_E α m₀ := by
      rw [hp₀_log θ_lo_g hθlog_exp]
      exact ⟨by simpa using Real.log_lt_log hr₂ (by linarith only [hr₂]),
        by simpa using Real.log_lt_log (by positivity) (by linarith only [hr₂, hr2E]),
        by simp; linarith only [hθlog_band.1, hpi], by simp; linarith only [hθlog_m.2, hpi]⟩
    have hw_lo_step_E : cm1SectorLog θ_lo_g p₀ + logarithmicGraphStep ∈ almostFlatLogRegion r₂ r_E α m₀ := by
      rw [hp₀_log θ_lo_g hθlog_exp]
      have h1 : ((1 + B_w : ℕ) : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast (show 1 + B_w + 1 ≤ m₀ by omega)
      exact ⟨by simpa [logarithmicGraphStep] using Real.log_lt_log hr₂ (by linarith only [hr₂]),
        by simpa [logarithmicGraphStep] using Real.log_lt_log (by positivity) (by linarith only [hr₂, hr2E]),
        by simp [logarithmicGraphStep]; linarith only [hθlog_band.1, hpi],
        by simp [logarithmicGraphStep]; nlinarith only [hθlog_band.2, h1, hpi]⟩
    obtain ⟨q₀, hq0_proj, hq0_lo, hq0_hi⟩ := hpres _ hw_lo_E hw_lo_step_E
    have hq0_exp : Complex.exp (cm1SectorLog θ_lo_g p₀) = p₀ := by
      rw [hp₀_log θ_lo_g hθlog_exp, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by positivity), hθlog_exp]
    have hlo_lt_hi : u_g (cm1SectorLog θ_lo_g p₀ + logarithmicGraphStep) < v_hi_g p₀ := by
      have h1 : cm1SectorLog θ_lo_g p₀ + logarithmicGraphStep ∈ almostFlatLogRegion r₂ R₂ α m₀ :=
        ⟨hw_lo_step_E.1, hw_lo_step_E.2.1.trans (Real.log_lt_log (by linarith only [hr₂, hr2E]) (by linarith only [hr₂, hr2E, h48rE])),
         hw_lo_step_E.2.2.1, hw_lo_step_E.2.2.2⟩
      have h2 : cm1SectorLog θ_hi_g p₀ ∈ almostFlatLogRegion r₂ R₂ α m₀ := by
        rw [hp₀_log θ_hi_g hθhig_exp]
        exact ⟨by simpa using Real.log_lt_log hr₂ (by linarith only [hr₂]),
          by simpa using Real.log_lt_log (by positivity) (by linarith only [hr₂, hr2E, h48rE]),
          by simp; linarith only [hθhig_m.1, hpi], by simp; linarith only [hθhig_m.2, hpi]⟩
      have hdiff_exp : Complex.exp (((θ_hi_g - (θ_lo_g + 2 * Real.pi) : ℝ) : ℂ) * I) = 1 := by
        rw [show ((θ_hi_g - (θ_lo_g + 2 * Real.pi) : ℝ) : ℂ) * I =
          (θ_hi_g : ℂ) * I - ((θ_lo_g : ℂ) * I + 2 * Real.pi * I) by push_cast; ring,
          Complex.exp_sub, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hθhig_exp, hθlog_exp,
          div_self (Complex.exp_ne_zero _)]
      obtain ⟨k_z, hk_z⟩ := Complex.exp_eq_one_iff.mp hdiff_exp
      have hre : θ_hi_g - (θ_lo_g + 2 * Real.pi) = (k_z : ℝ) * (2 * Real.pi) := by
        have := congrArg Complex.im hk_z; simpa [mul_comm] using this
      have hk_pos : 0 < k_z := by
        have : (0 : ℝ) < (k_z : ℝ) := by nlinarith only [hre, hgap_lo_mid, hgap_mid_hi, hpi]
        exact_mod_cast this
      set k_n : ℕ := k_z.toNat
      have hknR : (k_n : ℝ) = (k_z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [← hknR] at hre
      have heq : cm1SectorLog θ_hi_g p₀ = (cm1SectorLog θ_lo_g p₀ + logarithmicGraphStep) + (k_n : ℂ) * logarithmicGraphStep := by
        rw [hp₀_log θ_hi_g hθhig_exp, hp₀_log θ_lo_g hθlog_exp,
          show θ_hi_g = θ_lo_g + 2 * Real.pi + (k_n : ℝ) * (2 * Real.pi) by linarith only [hre]]
        unfold logarithmicGraphStep; push_cast; ring
      dsimp only [v_hi_g]; rw [heq]; exact hord_nat _ k_n (by omega) h1 (heq ▸ h2)
    have hwide : v_hi_g p₀ - v_lo_g p₀ < 2 * (‖p₀‖ / 64) := by
      have hth := hthin_g θ_lo_g θ_hi_g hθlog_exp hθhig_exp hθlog_m.1 (by linarith only [hgap_lo_mid, hgap_mid_hi, hpi]) hθhig_m.2 p₀ hp₀_V
      have hpos : 0 < ‖p₀‖ := by rw [hp₀_norm]; positivity
      linarith only [(abs_le.mp hth).2, hpos]
    exact trapped_presence_of_vertical hp₀_U (hq0_proj.trans hq0_exp) hq0_lo (hq0_hi.trans hlo_lt_hi) hwide
  have hVg_conn : IsPreconnected (cm1PolarSector ((8 / 7 : ℝ) * r₂) ((8 / 9 : ℝ) * R₂) θ_mid (Real.pi / 4)) :=
    cm1_polarSector_isPreconnected (by positivity) (by positivity) (by linarith only [hpi])
  have hk₀_norm : ‖k₀‖ = (17 / 20 : ℝ) * R₂ := by
    dsimp only [k₀]
    rw [show ((17 / 20 : ℝ) * R₂ : ℂ) = (((17 / 20 : ℝ) * R₂ : ℝ) : ℂ) by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hk₀_rot : k₀ * Complex.exp (-((θ_mid : ℂ) * I)) = (((17 / 20 : ℝ) * R₂ : ℝ) : ℂ) := by
    dsimp only [k₀]; rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]; push_cast; ring
  have hk₀_Vg : k₀ ∈ cm1PolarSector ((8 / 7 : ℝ) * r₂) ((8 / 9 : ℝ) * R₂) θ_mid (Real.pi / 4) :=
    ⟨by rw [hk₀_norm]; linarith only [hr₂, hr2E, h48rE],
     by rw [hk₀_norm]; linarith only [hR₂_pos],
     by rw [hk₀_rot]; simp; positivity,
     by rw [hk₀_rot, Complex.arg_ofReal_of_nonneg (by positivity), abs_zero]; positivity⟩
  have hpf_lm := (f6_walls_pinch_free hw_lm hs_lm hVg_conn hp₀_V (hord_g_sec p₀ hp₀_U).1 hpres_p0_lm k₀ hk₀_Vg).2
  have hpf_mh := (f6_walls_pinch_free hw_mh hs_mh hVg_conn hp₀_V (hord_g_sec p₀ hp₀_U).2 hpres_p0_mh k₀ hk₀_Vg).2
  have hball_k0_sub : closedBall k₀ (R₂ / 40) ⊆ cm1PolarSector (R₂ / 4) R₂ θ_mid (Real.pi / 3) := by
    have hk₀_in : k₀ ∈ cm1PolarSector ((R₂ / 4) / (1 - 1 / 20)) (R₂ / (1 + 1 / 20)) θ_mid (Real.pi / 4) :=
      ⟨by rw [hk₀_norm]; norm_num; linarith only [hR₂_pos],
       by rw [hk₀_norm]; norm_num; linarith only [hR₂_pos],
       hk₀_Vg.2.2.1, hk₀_Vg.2.2.2⟩
    have hsub := cm1_polarSector_closedBall_subset (β_out := Real.pi / 3) (c := 1 / 20) (by norm_num) (by norm_num)
      (by linarith [Real.pi_gt_three]) (by linarith only [hpi]) hk₀_in
    refine Subset.trans (closedBall_subset_closedBall ?_) hsub
    rw [hk₀_norm]; linarith only [hR₂_pos]
  have hpresentBelow : ∃ y : M, ctx.Y y ∈ trappedRegion (closedBall k₀ (R₂ / 40)) u₁ u_m := by
    obtain ⟨y, ⟨-, hy_lo, hy_hi⟩, hy_dist⟩ := hpf_lm
    have hpy_mem : spatialGraphProjection 0 1 (ctx.Y y) ∈ closedBall k₀ (R₂ / 40) := by
      rw [mem_closedBall, dist_eq_norm]
      have h1 : ‖spatialGraphProjection 0 1 (ctx.Y y) - k₀‖ ≤
          ‖coordinateToEuclidean (ctx.Y y - wallMidpoint v_lo_g u_m k₀)‖ := by
        have hproj_eq : spatialGraphProjection 0 1 (ctx.Y y) - k₀ =
            spatialGraphProjection 0 1 (ctx.Y y - wallMidpoint v_lo_g u_m k₀) := by
          rw [map_sub]; congr 1
        rw [hproj_eq]; exact horizontal_complex_projection_norm_le _
      rw [hk₀_norm] at hy_dist; linarith only [h1, hy_dist, hR₂_pos]
    refine ⟨y, hpy_mem, ?_, hy_hi⟩
    rw [hu₁_eq_vg _ (hball_k0_sub hpy_mem)]; exact hy_lo
  have hpresentAbove : ∃ y : M, ctx.Y y ∈ trappedRegion (closedBall k₀ (R₂ / 40)) u_m u₃ := by
    obtain ⟨y, ⟨-, hy_lo, hy_hi⟩, hy_dist⟩ := hpf_mh
    have hpy_mem : spatialGraphProjection 0 1 (ctx.Y y) ∈ closedBall k₀ (R₂ / 40) := by
      rw [mem_closedBall, dist_eq_norm]
      have h1 : ‖spatialGraphProjection 0 1 (ctx.Y y) - k₀‖ ≤
          ‖coordinateToEuclidean (ctx.Y y - wallMidpoint u_m v_hi_g k₀)‖ := by
        have hproj_eq : spatialGraphProjection 0 1 (ctx.Y y) - k₀ =
            spatialGraphProjection 0 1 (ctx.Y y - wallMidpoint u_m v_hi_g k₀) := by
          rw [map_sub]; congr 1
        rw [hproj_eq]; exact horizontal_complex_projection_norm_le _
      rw [hk₀_norm] at hy_dist; linarith only [h1, hy_dist, hR₂_pos]
    refine ⟨y, hpy_mem, hy_lo, ?_⟩
    rw [hu₃_eq_vg _ (hball_k0_sub hpy_mem)]; exact hy_hi
  exact ⟨hord_g_sec, hw_lh, hs_lh, hp₀_V, hp₀_U, hpres_p0_lh, hpresentBelow, hpresentAbove⟩

/-- Applies `spacer_corII31_walls_harnack_gap` along every ray in `cm1PolarSector ((16/25)*R₂) ((3/2)*w_ext*R₂) θ_mid (π/6)`. -/
private theorem cm1_spacer_sector_harnack_gap
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ_g : ℂ → barrierRegularLocus ctx.Q} {u_g u₁ u₃ : ℂ → ℝ}
    {r₂ R₂ w_ext δ α τ₁ θ_mid θ_lo_g θ_hi_g : ℝ} {m₀ : ℕ}
    (hw : 8 < w_ext) (hr₂ : 0 < r₂) (hR₂_pos : 0 < R₂) (hr₂_R₂ : 4 * r₂ < R₂) (hm₀ : 1 ≤ m₀)
    (mg_g : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r₂ R₂ α m₀ τ₁)
    (hord : ∀ w ∈ almostFlatLogRegion r₂ R₂ α m₀,
      w + logarithmicGraphStep ∈ almostFlatLogRegion r₂ R₂ α m₀ →
      u_g w < u_g (w + logarithmicGraphStep))
    (hgap_outer : ∀ θ : ℝ, α < θ → θ < α + 2 * Real.pi →
      ∀ t ∈ Ioo ((3 / 4 : ℝ) * R₂) R₂,
        u_g ((Real.log t : ℂ) + ((θ + 2 * Real.pi * ((m₀ - 1 : ℕ) : ℝ) : ℝ) : ℂ) * I) -
          u_g ((Real.log t : ℂ) + (θ : ℂ) * I) ≤ δ * R₂)
    (hθlog_m : α + Real.pi / 3 ≤ θ_lo_g ∧ θ_lo_g + Real.pi / 3 ≤ α + 2 * Real.pi * (m₀ : ℝ))
    (hθhig_m : α + Real.pi / 3 ≤ θ_hi_g ∧ θ_hi_g + Real.pi / 3 ≤ α + 2 * Real.pi * (m₀ : ℝ))
    (hθlog_le_hi : θ_lo_g ≤ θ_hi_g)
    (hθlog_exp : Complex.exp ((θ_lo_g : ℂ) * I) = Complex.exp ((θ_mid : ℂ) * I))
    (hθhig_exp : Complex.exp ((θ_hi_g : ℂ) * I) = Complex.exp ((θ_mid : ℂ) * I))
    (hu₁_eq_vg : ∀ z ∈ cm1PolarSector (R₂ / 4) R₂ θ_mid (Real.pi / 3),
      u₁ z = u_g (cm1SectorLog θ_lo_g z))
    (hu₃_eq_vg : ∀ z ∈ cm1PolarSector (R₂ / 4) R₂ θ_mid (Real.pi / 3),
      u₃ z = u_g (cm1SectorLog θ_hi_g z))
    (hw_w : TrappedWalls ctx.Y
      (cm1PolarSector (R₂ / 4) (2 * w_ext * R₂) θ_mid (Real.pi / 3)) u₁ u₃ spacerDeltaW)
    (hs_w : TrappedScale ctx.Y (cm1PolarSector (R₂ / 4) (2 * w_ext * R₂) θ_mid (Real.pi / 3))
      u₁ u₃ (cm1PolarSector (R₂ / 3) ((7 / 4 : ℝ) * w_ext * R₂) θ_mid (Real.pi / 4))
      (fun z => ‖z‖ / 64))
    (hsm_w : ∀ z ∈ cm1PolarSector (R₂ / 4) (2 * w_ext * R₂) θ_mid (Real.pi / 3),
      ContDiffAt ℝ ∞ u₁ z ∧ ContDiffAt ℝ ∞ u₃ z)
    (hmin_w : ∀ z ∈ cm1PolarSector (R₂ / 4) (2 * w_ext * R₂) θ_mid (Real.pi / 3),
      MinimalGraphEquation u₁ z ∧ MinimalGraphEquation u₃ z)
    (hgrad_w : ∀ z ∈ cm1PolarSector (R₂ / 4) (2 * w_ext * R₂) θ_mid (Real.pi / 3),
      fderiv ℝ u₁ z 1 ^ 2 + fderiv ℝ u₁ z I ^ 2 ≤ 1 / 4 ∧
      fderiv ℝ u₃ z 1 ^ 2 + fderiv ℝ u₃ z I ^ 2 ≤ 1 / 4)
    (hpf_k0 : let k₀ : ℂ := ((17 / 20 : ℝ) * R₂ : ℂ) * Complex.exp ((θ_mid : ℂ) * I)
      u₁ k₀ < u₃ k₀ ∧
      TrappedPresence ctx.Y (cm1PolarSector (R₂ / 4) (2 * w_ext * R₂) θ_mid (Real.pi / 3))
        u₁ u₃ k₀ (‖k₀‖ / 64)) :
    ∀ z ∈ cm1PolarSector ((16 / 25 : ℝ) * R₂) ((3 / 2 : ℝ) * w_ext * R₂) θ_mid (Real.pi / 6),
      u₁ z < u₃ z ∧ u₃ z - u₁ z ≤ minimalGraphSeparationHarnackConstant ^
        spacerCorII31HarnackSteps ((3 / 2 : ℝ) * w_ext) * (δ * R₂) := by
  let U_sec := cm1PolarSector (R₂ / 4) (2 * w_ext * R₂) θ_mid (Real.pi / 3)
  let k₀ : ℂ := ((17 / 20 : ℝ) * R₂ : ℂ) * Complex.exp ((θ_mid : ℂ) * I)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk₀_norm : ‖k₀‖ = (17 / 20 : ℝ) * R₂ := by
    dsimp only [k₀]
    rw [show ((17 / 20 : ℝ) * R₂ : ℂ) = (((17 / 20 : ℝ) * R₂ : ℝ) : ℂ) by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hk₀_rot : k₀ * Complex.exp (-((θ_mid : ℂ) * I)) = (((17 / 20 : ℝ) * R₂ : ℝ) : ℂ) := by
    dsimp only [k₀]; rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]; push_cast; ring
  have hk₀_Vw : k₀ ∈ cm1PolarSector (R₂ / 3) ((7 / 4 : ℝ) * w_ext * R₂) θ_mid (Real.pi / 4) :=
    ⟨by rw [hk₀_norm]; linarith only [hR₂_pos],
     by rw [hk₀_norm]; nlinarith only [hw, hR₂_pos],
     by rw [hk₀_rot]; simp; positivity,
     by rw [hk₀_rot, Complex.arg_ofReal_of_nonneg (by positivity), abs_zero]; positivity⟩
  have hVw_conn : IsPreconnected (cm1PolarSector (R₂ / 3) ((7 / 4 : ℝ) * w_ext * R₂) θ_mid (Real.pi / 4)) :=
    cm1_polarSector_isPreconnected (by positivity) (by positivity) (by linarith only [hpi])
  intro z hz
  set φ := Complex.arg (z * Complex.exp (-((θ_mid : ℂ) * I)))
  set θ := θ_mid + φ
  have hφ := abs_lt.mp hz.2.2.2
  have hinside : ∀ t ∈ Icc (Real.log (4 / 5 * ((4 / 5 : ℝ) * R₂)))
      (Real.log (5 / 4 * ((3 / 2 : ℝ) * w_ext) * ((4 / 5 : ℝ) * R₂))),
      closedBall (Complex.exp ((t : ℂ) + (θ : ℂ) * I))
        ((1 / 25 : ℝ) * ‖Complex.exp ((t : ℂ) + (θ : ℂ) * I)‖) ⊆ U_sec := by
    intro t ht
    have hr1 : (16 / 25 : ℝ) * R₂ ≤ Real.exp t := by
      have := Real.exp_le_exp.mpr ht.1
      rwa [show 4 / 5 * ((4 / 5 : ℝ) * R₂) = (16 / 25 : ℝ) * R₂ by ring, Real.exp_log (by positivity)] at this
    have hr2 : Real.exp t ≤ (3 / 2 : ℝ) * w_ext * R₂ := by
      have := Real.exp_le_exp.mpr ht.2
      rwa [show 5 / 4 * ((3 / 2 : ℝ) * w_ext) * ((4 / 5 : ℝ) * R₂) = (3 / 2 : ℝ) * w_ext * R₂ by ring,
        Real.exp_log (by positivity)] at this
    have hpt : Complex.exp ((t : ℂ) + (θ : ℂ) * I) ∈
        cm1PolarSector ((R₂ / 4) / (1 - 1 / 25)) ((2 * w_ext * R₂) / (1 + 1 / 25)) θ_mid (Real.pi / 6) := by
      have hn : ‖Complex.exp ((t : ℂ) + (θ : ℂ) * I)‖ = Real.exp t := by rw [Complex.norm_exp]; simp
      have hrot : Complex.exp ((t : ℂ) + (θ : ℂ) * I) * Complex.exp (-((θ_mid : ℂ) * I)) =
          ((Real.exp t : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * I) := by
        rw [← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; dsimp [θ]; push_cast; ring
      have hre : (Complex.exp ((t : ℂ) + (θ : ℂ) * I) * Complex.exp (-((θ_mid : ℂ) * I))).re =
          Real.exp t * Real.cos φ := by
        rw [hrot, mul_re, ofReal_re, ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
      have harg : Complex.arg (Complex.exp ((t : ℂ) + (θ : ℂ) * I) * Complex.exp (-((θ_mid : ℂ) * I))) = φ := by
        rw [hrot, Complex.arg_real_mul _ (Real.exp_pos t), Complex.exp_mul_I,
          Complex.arg_cos_add_sin_mul_I ⟨by linarith only [hφ.1, hpi], by linarith only [hφ.2, hpi]⟩]
      exact ⟨by rw [hn, show (1 : ℝ) - 1 / 25 = 24 / 25 by norm_num]; linarith only [hr1, hR₂_pos],
        by rw [hn, show (1 : ℝ) + 1 / 25 = 26 / 25 by norm_num]; nlinarith only [hr2, hw, hR₂_pos],
        by rw [hre]; exact mul_pos (Real.exp_pos t) (Real.cos_pos_of_mem_Ioo ⟨by linarith only [hφ.1, hpi], by linarith only [hφ.2, hpi]⟩),
        by rw [harg]; exact hz.2.2.2⟩
    exact cm1_polarSector_closedBall_subset (by norm_num) (by norm_num)
      (by linarith [Real.pi_gt_three]) (by linarith only [hpi]) hpt
  have hcovered : ∀ t ∈ Icc (Real.log (4 / 5 * ((4 / 5 : ℝ) * R₂)))
      (Real.log (5 / 4 * ((3 / 2 : ℝ) * w_ext) * ((4 / 5 : ℝ) * R₂))),
      ball (Complex.exp ((t : ℂ) + (θ : ℂ) * I))
        ((1 / 25 : ℝ) * ‖Complex.exp ((t : ℂ) + (θ : ℂ) * I)‖) ⊆
        cm1PolarSector (R₂ / 3) ((7 / 4 : ℝ) * w_ext * R₂) θ_mid (Real.pi / 4) := by
    intro t ht
    refine Subset.trans ball_subset_closedBall ?_
    have hr1 : (16 / 25 : ℝ) * R₂ ≤ Real.exp t := by
      have := Real.exp_le_exp.mpr ht.1
      rwa [show 4 / 5 * ((4 / 5 : ℝ) * R₂) = (16 / 25 : ℝ) * R₂ by ring, Real.exp_log (by positivity)] at this
    have hr2 : Real.exp t ≤ (3 / 2 : ℝ) * w_ext * R₂ := by
      have := Real.exp_le_exp.mpr ht.2
      rwa [show 5 / 4 * ((3 / 2 : ℝ) * w_ext) * ((4 / 5 : ℝ) * R₂) = (3 / 2 : ℝ) * w_ext * R₂ by ring,
        Real.exp_log (by positivity)] at this
    have hpt : Complex.exp ((t : ℂ) + (θ : ℂ) * I) ∈
        cm1PolarSector ((R₂ / 3) / (1 - 1 / 25)) (((7 / 4 : ℝ) * w_ext * R₂) / (1 + 1 / 25)) θ_mid (Real.pi / 6) := by
      have hn : ‖Complex.exp ((t : ℂ) + (θ : ℂ) * I)‖ = Real.exp t := by rw [Complex.norm_exp]; simp
      have hrot : Complex.exp ((t : ℂ) + (θ : ℂ) * I) * Complex.exp (-((θ_mid : ℂ) * I)) =
          ((Real.exp t : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * I) := by
        rw [← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; dsimp [θ]; push_cast; ring
      have hre : (Complex.exp ((t : ℂ) + (θ : ℂ) * I) * Complex.exp (-((θ_mid : ℂ) * I))).re =
          Real.exp t * Real.cos φ := by
        rw [hrot, mul_re, ofReal_re, ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
      have harg : Complex.arg (Complex.exp ((t : ℂ) + (θ : ℂ) * I) * Complex.exp (-((θ_mid : ℂ) * I))) = φ := by
        rw [hrot, Complex.arg_real_mul _ (Real.exp_pos t), Complex.exp_mul_I,
          Complex.arg_cos_add_sin_mul_I ⟨by linarith only [hφ.1, hpi], by linarith only [hφ.2, hpi]⟩]
      exact ⟨by rw [hn, show (1 : ℝ) - 1 / 25 = 24 / 25 by norm_num]; linarith only [hr1, hR₂_pos],
        by rw [hn, show (1 : ℝ) + 1 / 25 = 26 / 25 by norm_num]; nlinarith only [hr2, hw, hR₂_pos],
        by rw [hre]; exact mul_pos (Real.exp_pos t) (Real.cos_pos_of_mem_Ioo ⟨by linarith only [hφ.1, hpi], by linarith only [hφ.2, hpi]⟩),
        by rw [harg]; exact hz.2.2.2⟩
    exact cm1_polarSector_closedBall_subset (by norm_num) (by norm_num)
      (by linarith [Real.pi_gt_three]) (by linarith only [hpi]) hpt
  have hanchor : u₃ (Complex.exp ((Real.log ((4 / 5 : ℝ) * R₂) : ℂ) + (θ : ℂ) * I)) -
      u₁ (Complex.exp ((Real.log ((4 / 5 : ℝ) * R₂) : ℂ) + (θ : ℂ) * I)) ≤
      ((5 / 4 : ℝ) * δ) * ((4 / 5 : ℝ) * R₂) := by
    set z_a := Complex.exp ((Real.log ((4 / 5 : ℝ) * R₂) : ℂ) + (θ : ℂ) * I)
    have hza_norm : ‖z_a‖ = (4 / 5 : ℝ) * R₂ := by
      dsimp only [z_a]; rw [Complex.norm_exp]; simp [Real.exp_log (by positivity : 0 < (4 / 5 : ℝ) * R₂)]
    have hza_rot : z_a * Complex.exp (-((θ_mid : ℂ) * I)) =
        (((4 / 5 : ℝ) * R₂ : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * I) := by
      dsimp only [z_a, θ]
      rw [← Complex.exp_add, show (Real.log ((4 / 5 : ℝ) * R₂) : ℂ) + ((θ_mid + φ : ℝ) : ℂ) * I + -((θ_mid : ℂ) * I) =
        (Real.log ((4 / 5 : ℝ) * R₂) : ℂ) + (φ : ℂ) * I by push_cast; ring,
        Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by positivity)]
    have hza_sec : z_a ∈ cm1PolarSector (R₂ / 4) R₂ θ_mid (Real.pi / 3) := by
      have hre : (z_a * Complex.exp (-((θ_mid : ℂ) * I))).re = (4 / 5 : ℝ) * R₂ * Real.cos φ := by
        rw [hza_rot, mul_re, ofReal_re, ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
      have harg : Complex.arg (z_a * Complex.exp (-((θ_mid : ℂ) * I))) = φ := by
        rw [hza_rot, Complex.arg_real_mul _ (by positivity), Complex.exp_mul_I,
          Complex.arg_cos_add_sin_mul_I ⟨by linarith only [hφ.1, hpi], by linarith only [hφ.2, hpi]⟩]
      exact ⟨by rw [hza_norm]; linarith only [hR₂_pos], by rw [hza_norm]; linarith only [hR₂_pos],
        by rw [hre]; exact mul_pos (by positivity) (Real.cos_pos_of_mem_Ioo ⟨by linarith only [hφ.1, hpi], by linarith only [hφ.2, hpi]⟩),
        by rw [harg]; exact hz.2.2.2.trans (by linarith only [hpi])⟩
    rw [hu₃_eq_vg z_a hza_sec, hu₁_eq_vg z_a hza_sec]
    have hlog_za : ∀ θ_a : ℝ, Complex.exp ((θ_a : ℂ) * I) = Complex.exp ((θ_mid : ℂ) * I) →
        cm1SectorLog θ_a z_a = (Real.log ((4 / 5 : ℝ) * R₂) : ℂ) + ((θ_a + φ : ℝ) : ℂ) * I := fun θ_a ha => by
      have hr : z_a * Complex.exp (-((θ_a : ℂ) * I)) = z_a * Complex.exp (-((θ_mid : ℂ) * I)) := by
        rw [Complex.exp_neg, Complex.exp_neg, ha]
      have harg : Complex.arg (z_a * Complex.exp (-((θ_a : ℂ) * I))) = φ := by
        rw [hr, hza_rot, Complex.arg_real_mul _ (by positivity), Complex.exp_mul_I,
          Complex.arg_cos_add_sin_mul_I ⟨by linarith only [hφ.1, hpi], by linarith only [hφ.2, hpi]⟩]
      apply Complex.ext <;> simp [cm1_sectorLog_re, cm1_sectorLog_im, hza_norm, harg]
    rw [hlog_za θ_hi_g hθhig_exp, hlog_za θ_lo_g hθlog_exp,
      show ((5 / 4 : ℝ) * δ) * ((4 / 5 : ℝ) * R₂) = δ * R₂ by ring]
    exact cm1_spacer_span_bound ctx hr₂ hm₀ mg_g hord
      (t := (4 / 5 : ℝ) * R₂) (θ_a := θ_lo_g + φ) (θ_b := θ_hi_g + φ) (B_bound := δ * R₂)
      (by linarith only [hr₂_R₂, hR₂_pos]) (by linarith only [hR₂_pos])
      (by linarith only [hθlog_m.1, hφ.1, hpi]) (by linarith only [hθlog_le_hi])
      (by linarith only [hθhig_m.2, hφ.2, hpi])
      (by rw [show ((θ_lo_g + φ : ℝ) : ℂ) * I = (θ_lo_g : ℂ) * I + (φ : ℂ) * I by push_cast; ring,
            show ((θ_hi_g + φ : ℝ) : ℂ) * I = (θ_hi_g : ℂ) * I + (φ : ℂ) * I by push_cast; ring,
            Complex.exp_add, Complex.exp_add, hθlog_exp, hθhig_exp])
      (fun θ_0 h1 h2 => hgap_outer θ_0 h1 h2 ((4 / 5 : ℝ) * R₂) ⟨by linarith only [hR₂_pos], by linarith only [hR₂_pos]⟩)
  have hgap_ray := (spacer_corII31_walls_harnack_gap hw_w hs_w hVw_conn hk₀_Vw
    hpf_k0.1 hpf_k0.2
    (fun w hw => (hsm_w w hw).1.of_le (by norm_num))
    (fun w hw => (hsm_w w hw).2.of_le (by norm_num))
    (fun w hw => (hmin_w w hw).1) (fun w hw => (hmin_w w hw).2)
    (fun w hw => (hgrad_w w hw).1) (fun w hw => (hgrad_w w hw).2)
    (R₂ := (4 / 5 : ℝ) * R₂) (w := (3 / 2 : ℝ) * w_ext) (θ := θ) (δ := (5 / 4 : ℝ) * δ)
    (by positivity) (by linarith only [hw]) hinside hcovered hanchor).2.1
  have hz_eq_exp : Complex.exp ((Real.log ‖z‖ : ℂ) + (θ : ℂ) * I) = z := by
    have h1 : (Real.log ‖z‖ : ℂ) + (θ : ℂ) * I = cm1SectorLog θ_mid z := by
      apply Complex.ext <;> simp [cm1_sectorLog_re, cm1_sectorLog_im, θ, φ]
    rw [h1]; exact cm1_sectorLog_exp hz.2.2.1
  have ht_mem : Real.log ‖z‖ ∈ Icc (Real.log (4 / 5 * ((4 / 5 : ℝ) * R₂)))
      (Real.log (5 / 4 * ((3 / 2 : ℝ) * w_ext) * ((4 / 5 : ℝ) * R₂))) :=
    ⟨Real.log_le_log (by positivity) (by linarith only [hz.1]),
     Real.log_le_log (lt_trans (by positivity) hz.1) (by
       rw [show 5 / 4 * ((3 / 2 : ℝ) * w_ext) * ((4 / 5 : ℝ) * R₂) = (3 / 2 : ℝ) * w_ext * R₂ by ring]
       exact hz.2.1.le)⟩
  have hres := hgap_ray (Real.log ‖z‖) ht_mem
  rw [hz_eq_exp, show (5 / 4 : ℝ) * δ * ((4 / 5 : ℝ) * R₂) = δ * R₂ by ring] at hres
  exact ⟨by linarith only [hres.1], hres.2⟩

/-- Transfers `√2 κ r ≤ ε / 20000` from the lower horizontal log-wall `(Ψ_lo, u_lo)` to
`chartCurvatureScale (euclideanGraph u₁) z ≤ ε / (20000 * ‖z‖)` on `U_sec`. -/
private theorem cm1_spacer_wall_curvature_bound
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ_lo : ℂ → barrierRegularLocus ctx.Q} {u_lo : ℂ → ℝ}
    {R₂ w_ext ε α_lo α_lo_c θ_mid θ_lo_w : ℝ}
    (hR₂_pos : 0 < R₂) (_hw : 8 < w_ext)
    (hmg_lo_c : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_lo u_lo (R₂ / 4) (2 * w_ext * R₂) α_lo_c 1 spacerDeltaW)
    (hcurv_lo : ∀ ξ ∈ almostFlatLogRegion (R₂ / 4) (2 * w_ext * R₂) α_lo 1 ∪
        almostFlatLogRegion (R₂ / 4) (2 * w_ext * R₂) (α_lo + Real.pi) 1,
      Real.sqrt 2 * surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ_lo ξ) * Real.exp ξ.re ≤ ε / 20000)
    (hn_lo : (α_lo + Real.pi / 3 < θ_lo_w ∧ θ_lo_w < α_lo + 2 * Real.pi - Real.pi / 3) ∨
      (α_lo + Real.pi + Real.pi / 3 < θ_lo_w ∧ θ_lo_w < α_lo + 3 * Real.pi - Real.pi / 3))
    (hθlo_bounds : α_lo_c + Real.pi / 3 < θ_lo_w ∧ θ_lo_w + Real.pi / 3 < α_lo_c + 2 * Real.pi * (1 : ℕ))
    (hθlo_exp : Complex.exp ((θ_lo_w : ℂ) * I) = Complex.exp ((θ_mid : ℂ) * I))
    (hsm_u₁ : ∀ z ∈ cm1PolarSector (R₂ / 4) (2 * w_ext * R₂) θ_mid (Real.pi / 3),
      ContDiffAt ℝ ∞ (fun w => u_lo (cm1SectorLog θ_lo_w w)) z)
    (hmin_u₁ : ∀ z ∈ cm1PolarSector (R₂ / 4) (2 * w_ext * R₂) θ_mid (Real.pi / 3),
      MinimalGraphEquation (fun w => u_lo (cm1SectorLog θ_lo_w w)) z) :
    ∀ z ∈ cm1PolarSector (R₂ / 4) (2 * w_ext * R₂) θ_mid (Real.pi / 3),
      chartCurvatureScale (euclideanGraph (fun w => u_lo (cm1SectorLog θ_lo_w w))) z ≤
        ε / (20000 * ‖z‖) := by
  let U_sec := cm1PolarSector (R₂ / 4) (2 * w_ext * R₂) θ_mid (Real.pi / 3)
  let u₁ : ℂ → ℝ := fun w => u_lo (cm1SectorLog θ_lo_w w)
  obtain ⟨_, _, reg, minimal, _, _⟩ :=
    canonical_domain_regular_stable_immersion ctx.hδ ctx.U ctx.hU ctx.flat ctx.hq ctx.hQ
      ctx.core ctx.harmonic (barrierRegularLocus ctx.Q)
      (barrierRegularLocus_inside ctx.Q) (barrierRegularLocus_regular ctx.Q)
  intro z hz
  have hz_pos : 0 < ‖z‖ := lt_trans (by positivity) hz.1
  have hrot : z * Complex.exp (-((θ_lo_w : ℂ) * I)) = z * Complex.exp (-((θ_mid : ℂ) * I)) := by
    rw [Complex.exp_neg, Complex.exp_neg, hθlo_exp]
  have hz_arg := hz.2.2.2
  rw [← hrot] at hz_arg
  have harg := abs_lt.mp hz_arg
  have hξ_mem : cm1SectorLog θ_lo_w z ∈
      almostFlatLogRegion (R₂ / 4) (2 * w_ext * R₂) α_lo 1 ∪
      almostFlatLogRegion (R₂ / 4) (2 * w_ext * R₂) (α_lo + Real.pi) 1 := by
    have hre1 : Real.log (R₂ / 4) < (cm1SectorLog θ_lo_w z).re := by
      rw [cm1_sectorLog_re]; exact Real.log_lt_log (by positivity) hz.1
    have hre2 : (cm1SectorLog θ_lo_w z).re < Real.log (2 * w_ext * R₂) := by
      rw [cm1_sectorLog_re]; exact Real.log_lt_log hz_pos hz.2.1
    by_cases h1 : α_lo + Real.pi / 3 < θ_lo_w ∧ θ_lo_w < α_lo + 2 * Real.pi - Real.pi / 3
    · left; exact ⟨hre1, hre2, by rw [cm1_sectorLog_im]; linarith only [h1.1, harg.1],
        by rw [cm1_sectorLog_im]; simp only [Nat.cast_one, mul_one]; linarith only [h1.2, harg.2]⟩
    · right; rcases hn_lo with h2 | h2
      · exact absurd h2 h1
      · exact ⟨hre1, hre2, by rw [cm1_sectorLog_im]; linarith only [h2.1, harg.1],
          by rw [cm1_sectorLog_im]; simp only [Nat.cast_one, mul_one]; linarith only [h2.2, harg.2]⟩
  have hc := hcurv_lo (cm1SectorLog θ_lo_w z) hξ_mem
  rw [cm1_sectorLog_re, Real.exp_log hz_pos] at hc
  have hceq : chartCurvatureScale (euclideanGraph u₁) z =
      surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ_lo (cm1SectorLog θ_lo_w z)) := by
    let s : ℂ → barrierRegularLocus ctx.Q := fun w => Ψ_lo (cm1SectorLog θ_lo_w w)
    have hU_open := cm1_polarSector_isOpen (R₂ / 4) (2 * w_ext * R₂) θ_mid (Real.pi / 3)
    have hs_graph : ∀ w ∈ U_sec, regularLocusCartesian ctx.Q (s w) = euclideanGraph u₁ w := fun w hw => by
      have hrot' : w * Complex.exp (-((θ_lo_w : ℂ) * I)) = w * Complex.exp (-((θ_mid : ℂ) * I)) := by
        rw [Complex.exp_neg, Complex.exp_neg, hθlo_exp]
      have hw_log : cm1SectorLog θ_lo_w w ∈ almostFlatLogRegion (R₂ / 4) (2 * w_ext * R₂) α_lo_c 1 :=
        ⟨by rw [cm1_sectorLog_re]; exact Real.log_lt_log (by positivity) hw.1,
         by rw [cm1_sectorLog_re]; exact Real.log_lt_log (lt_trans (by positivity) hw.1) hw.2.1,
         by rw [cm1_sectorLog_im, hrot']; linarith only [(abs_lt.mp hw.2.2.2).1, hθlo_bounds.1],
         by rw [cm1_sectorLog_im, hrot']; simp only [Nat.cast_one, mul_one] at hθlo_bounds ⊢
            linarith only [(abs_lt.mp hw.2.2.2).2, hθlo_bounds.2]⟩
      have hgr : regularLocusCartesian ctx.Q (s w) = logarithmicGraph u_lo (cm1SectorLog θ_lo_w w) := by
        simpa [s] using hmg_lo_c.graph _ hw_log
      rw [hgr]; ext j; fin_cases j <;>
        simp [logarithmicGraph, euclideanGraph, u₁, cm1_sectorLog_exp (hrot' ▸ hw.2.2.1)]
    have hdata : ∀ w ∈ U_sec, ContDiffAt ℝ ∞ (regularLocusCartesian ctx.Q ∘ s) w ∧
        Function.Injective (fderiv ℝ (regularLocusCartesian ctx.Q ∘ s) w) := fun w hw => by
      have hgerm : (regularLocusCartesian ctx.Q ∘ s) =ᶠ[𝓝 w] euclideanGraph u₁ := by
        filter_upwards [hU_open.mem_nhds hw] with y hy; exact hs_graph y hy
      have hsm_w := (euclideanGraph_contDiffAt (hsm_u₁ w hw)).congr_of_eventuallyEq hgerm
      refine ⟨hsm_w, ?_⟩
      intro v₁ v₂ hv
      have hcomp := (spatialGraphProjection 0 1).hasFDerivAt.comp w
        (hsm_w.differentiableAt (by simp)).hasFDerivAt
      have hid : (fun y => spatialGraphProjection 0 1 ((regularLocusCartesian ctx.Q ∘ s) y)) =ᶠ[𝓝 w] id := by
        filter_upwards [hU_open.mem_nhds hw] with y hy
        change spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (s y)) = y
        rw [hs_graph y hy]; apply Complex.ext <;> simp [spatialGraphProjection, euclideanGraph]
      have hpr_eq : (spatialGraphProjection 0 1).comp (fderiv ℝ (regularLocusCartesian ctx.Q ∘ s) w) =
          ContinuousLinearMap.id ℝ ℂ :=
        hcomp.unique ((hasFDerivAt_id w).congr_of_eventuallyEq hid)
      have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v₁) hpr_eq
      have h2 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v₂) hpr_eq
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, ← h2, hv]
    have hs_cont : ContinuousAt s z := by
      have hlog_z : cm1SectorLog θ_lo_w z ∈ almostFlatLogRegion (R₂ / 4) (2 * w_ext * R₂) α_lo_c 1 :=
        ⟨by rw [cm1_sectorLog_re]; exact Real.log_lt_log (by positivity) hz.1,
         by rw [cm1_sectorLog_re]; exact Real.log_lt_log hz_pos hz.2.1,
         by rw [cm1_sectorLog_im, hrot]; linarith only [(abs_lt.mp hz.2.2.2).1, hθlo_bounds.1],
         by rw [cm1_sectorLog_im, hrot]; simp only [Nat.cast_one, mul_one] at hθlo_bounds ⊢
            linarith only [(abs_lt.mp hz.2.2.2).2, hθlo_bounds.2]⟩
      exact (hmg_lo_c.continuous.continuousAt
        ((isOpen_almostFlatLogRegion _ _ _ _).mem_nhds hlog_z)).comp
          (cm1_sectorLog_contDiffAt (hrot ▸ hz.2.2.1)).continuousAt
    have h1 := continuous_minimal_parameter_curvature_scale reg minimal hU_open hz hs_cont hdata
    have hgerm : euclideanGraph u₁ =ᶠ[𝓝 z] (regularLocusCartesian ctx.Q ∘ s) := by
      filter_upwards [hU_open.mem_nhds hz] with y hy; exact (hs_graph y hy).symm
    have hreg_eucl : ∀ w ∈ U_sec, ContDiffAt ℝ ∞ (euclideanGraph u₁) w ∧
        Function.Injective (fderiv ℝ (euclideanGraph u₁) w) := fun w hw => by
      have hgw : euclideanGraph u₁ =ᶠ[𝓝 w] (regularLocusCartesian ctx.Q ∘ s) := by
        filter_upwards [hU_open.mem_nhds hw] with y hy; exact (hs_graph y hy).symm
      exact ⟨(hdata w hw).1.congr_of_eventuallyEq hgw, by rw [hgw.fderiv_eq]; exact (hdata w hw).2⟩
    have hmin_eucl : coordinateMeanCurvature (euclideanGraph u₁) z = 0 :=
      (euclideanGraph_zero_mean_curvature_iff ((hsm_u₁ z hz).of_le (by norm_num))).mpr (hmin_u₁ z hz)
    have hmin_comp : coordinateMeanCurvature (regularLocusCartesian ctx.Q ∘ s) z = 0 := by
      rw [coordinateMeanCurvature_congr hgerm.symm]; exact hmin_eucl
    exact (cm1_chartCurvatureScale_congr hU_open hz hgerm hreg_eucl hdata hmin_eucl hmin_comp).trans h1
  rw [hceq, le_div_iff₀ (by positivity)]
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hκ_nn : 0 ≤ surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ_lo (cm1SectorLog θ_lo_w z)) :=
    surfaceCurvatureScale_nonnegative _ _
  have h1 : surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ_lo (cm1SectorLog θ_lo_w z)) * ‖z‖ ≤
      Real.sqrt 2 * surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ_lo (cm1SectorLog θ_lo_w z)) * ‖z‖ :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hsqrt2, hκ_nn]) hz_pos.le
  linarith only [h1, hc]

/-! ## 2. Two-wall Harnack gap + `TrappedPresence` propagation for a fixed ray `θ_mid` -/

/-- For any middle sheet angle `θ_mid ∈ (α + 2π k_M, α + 2π (k_M + m))`, extracts single-valued
lower/upper wall functions `(u₁, u₃)` on `U_sec = cm1PolarSector (R₂ / 4) (2 * w_ext * R₂) θ_mid (π / 3)`,
propagates `TrappedPresence` from `(r₂, r_E)` out to `k₀ = (17/20) * R₂ * e^{i θ_mid}` for both
`(u₁, u_mid)` and `(u_mid, u₃)`, and establishes the Harnack gap bound across
`cm1PolarSector ((16 / 25) * R₂) ((3 / 2) * w_ext * R₂) θ_mid (π / 6)`. -/
theorem cm1_spacer_two_walls_harnack_on_sector
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ_g : ℂ → barrierRegularLocus ctx.Q} {u_g : ℂ → ℝ}
    {r₂ r_E R₂ w_ext ε δ α τ₁ : ℝ} {m₀ B_w k_M m : ℕ}
    (hw : 8 < w_ext) (_hε : 0 < ε) (_hε_le : ε ≤ 1 / 10 ^ 6)
    (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 10 ^ 8)
    (hr₂ : 0 < r₂) (hr2E : 2 * r₂ ≤ r_E) (h48rE : 48 * r_E < R₂)
    (hRf : 48 * w_ext * R₂ < ctx.Rf)
    (hτ0 : 0 ≤ τ₁) (hτ1 : τ₁ ≤ 1 / 10 ^ 6)
    (hkM_lo : B_w + 3 ≤ k_M) (hkM_hi : k_M + m + B_w + 3 ≤ m₀)
    (mg_g : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r₂ R₂ α m₀ τ₁)
    (hord : ∀ w ∈ almostFlatLogRegion r₂ R₂ α m₀,
      w + logarithmicGraphStep ∈ almostFlatLogRegion r₂ R₂ α m₀ →
      u_g w < u_g (w + logarithmicGraphStep))
    (hheight : ∀ w ∈ almostFlatLogRegion r₂ R₂ α m₀,
      |u_g w| ≤ r₂ / 2 + τ₁ * Real.exp w.re)
    (hgap_all : ∀ (t θ : ℝ), r₂ < t → t < R₂ → α < θ → θ < α + 2 * Real.pi →
      u_g ((Real.log t : ℂ) + ((θ + 2 * Real.pi * ((m₀ - 1 : ℕ) : ℝ) : ℝ) : ℂ) * I) -
        u_g ((Real.log t : ℂ) + (θ : ℂ) * I) ≤ (1 / 6400 : ℝ) * t)
    (hgap_outer : ∀ θ : ℝ, α < θ → θ < α + 2 * Real.pi →
      ∀ t ∈ Ioo ((3 / 4 : ℝ) * R₂) R₂,
        u_g ((Real.log t : ℂ) + ((θ + 2 * Real.pi * ((m₀ - 1 : ℕ) : ℝ) : ℝ) : ℂ) * I) -
          u_g ((Real.log t : ℂ) + (θ : ℂ) * I) ≤ δ * R₂)
    (hpres : CM1SpacerVerticalPresence ctx u_g r₂ r_E α m₀)
    -- Lower wall (inside `[1, 1 + B_w)`) and upper wall (inside `[m₀ - B_w - 1, m₀ - 1)`) from Band
    {Ψ_lo Ψ_hi : ℂ → barrierRegularLocus ctx.Q} {u_lo u_hi : ℂ → ℝ}
    {α_lo α_hi : ℝ} {k_lo k_hi : ℤ}
    (mg_lo1 : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_lo u_lo (R₂ / 4) (2 * w_ext * R₂) α_lo 1 spacerDeltaW)
    (mg_lo2 : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_lo u_lo (R₂ / 4) (2 * w_ext * R₂) (α_lo + Real.pi) 1 spacerDeltaW)
    (hcurv_lo : ∀ ξ ∈ almostFlatLogRegion (R₂ / 4) (2 * w_ext * R₂) α_lo 1 ∪
        almostFlatLogRegion (R₂ / 4) (2 * w_ext * R₂) (α_lo + Real.pi) 1,
      Real.sqrt 2 * surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ_lo ξ) * Real.exp ξ.re ≤ ε / 20000)
    (hmatch_lo : ∀ ξ ∈ almostFlatLogRegion (R₂ / 4) R₂ α_lo 1 ∪ almostFlatLogRegion (R₂ / 4) R₂ (α_lo + Real.pi) 1,
      ξ + (k_lo : ℂ) * (2 * Real.pi * I) ∈ almostFlatLogRegion r₂ R₂ (α + 2 * Real.pi * (1 : ℕ)) B_w ∧
      Ψ_lo ξ = Ψ_g (ξ + (k_lo : ℂ) * (2 * Real.pi * I)) ∧
      u_lo ξ = u_g (ξ + (k_lo : ℂ) * (2 * Real.pi * I)))
    (mg_hi1 : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_hi u_hi (R₂ / 4) (2 * w_ext * R₂) α_hi 1 spacerDeltaW)
    (mg_hi2 : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_hi u_hi (R₂ / 4) (2 * w_ext * R₂) (α_hi + Real.pi) 1 spacerDeltaW)
    (hmatch_hi : ∀ ξ ∈ almostFlatLogRegion (R₂ / 4) R₂ α_hi 1 ∪ almostFlatLogRegion (R₂ / 4) R₂ (α_hi + Real.pi) 1,
      ξ + (k_hi : ℂ) * (2 * Real.pi * I) ∈ almostFlatLogRegion r₂ R₂ (α + 2 * Real.pi * ((m₀ - B_w - 1 : ℕ) : ℝ)) B_w ∧
      Ψ_hi ξ = Ψ_g (ξ + (k_hi : ℂ) * (2 * Real.pi * I)) ∧
      u_hi ξ = u_g (ξ + (k_hi : ℂ) * (2 * Real.pi * I)))
    {θ_mid θ_lo_w θ_hi_w : ℝ} (hθ_lo : α + 2 * Real.pi * (k_M : ℝ) < θ_mid)
    (hθ_hi : θ_mid < α + 2 * Real.pi * ((k_M + m : ℕ) : ℝ))
    (hn_lo : (α_lo + Real.pi / 3 < θ_lo_w ∧ θ_lo_w < α_lo + 2 * Real.pi - Real.pi / 3) ∨
      (α_lo + Real.pi + Real.pi / 3 < θ_lo_w ∧ θ_lo_w < α_lo + 3 * Real.pi - Real.pi / 3))
    (hn_hi : (α_hi + Real.pi / 3 < θ_hi_w ∧ θ_hi_w < α_hi + 2 * Real.pi - Real.pi / 3) ∨
      (α_hi + Real.pi + Real.pi / 3 < θ_hi_w ∧ θ_hi_w < α_hi + 3 * Real.pi - Real.pi / 3))
    (hθlo_exp : Complex.exp ((θ_lo_w : ℂ) * I) = Complex.exp ((θ_mid : ℂ) * I))
    (hθhi_exp : Complex.exp ((θ_hi_w : ℂ) * I) = Complex.exp ((θ_mid : ℂ) * I)) :
    let U_sec := cm1PolarSector (R₂ / 4) (2 * w_ext * R₂) θ_mid (Real.pi / 3)
    let k₀ : ℂ := ((17 / 20 : ℝ) * R₂ : ℂ) * Complex.exp ((θ_mid : ℂ) * I)
    let u₁ : ℂ → ℝ := fun z => u_lo (cm1SectorLog θ_lo_w z)
    let u₃ : ℂ → ℝ := fun z => u_hi (cm1SectorLog θ_hi_w z)
    (∀ z ∈ U_sec, ContDiffAt ℝ ∞ u₁ z ∧ ContDiffAt ℝ ∞ u₃ z) ∧
    (∀ z ∈ U_sec, MinimalGraphEquation u₁ z ∧ MinimalGraphEquation u₃ z) ∧
    (∀ x ρ, closedBall x ρ ⊆ U_sec → ∀ z ∈ closedBall x ρ,
      |u₁ z - u₁ x| ≤ spacerDeltaW * ‖z - x‖ ∧ |u₃ z - u₃ x| ≤ spacerDeltaW * ‖z - x‖) ∧
    (∀ z ∈ U_sec, ∃ a ∈ ball (0 : ℂ) 1, ctx.F a = wallGraphPoint u₁ z) ∧
    (∀ z ∈ U_sec, ∃ a ∈ ball (0 : ℂ) 1, ctx.F a = wallGraphPoint u₃ z) ∧
    (∀ z ∈ U_sec, |u₁ z| ≤ 2 * ‖z‖ ∧ |u₃ z| ≤ 2 * ‖z‖) ∧
    (∀ z ∈ U_sec, chartCurvatureScale (euclideanGraph u₁) z ≤ ε / (20000 * ‖z‖)) ∧
    (∀ z ∈ cm1PolarSector (R₂ / 4) R₂ θ_mid (Real.pi / 3),
      u₁ z < u_g (cm1SectorLog θ_mid z) ∧ u_g (cm1SectorLog θ_mid z) < u₃ z) ∧
    (∀ z ∈ cm1PolarSector ((16 / 25 : ℝ) * R₂) ((3 / 2 : ℝ) * w_ext * R₂) θ_mid (Real.pi / 6),
      u₁ z < u₃ z ∧
      u₃ z - u₁ z ≤ minimalGraphSeparationHarnackConstant ^
        spacerCorII31HarnackSteps ((3 / 2 : ℝ) * w_ext) * (δ * R₂)) ∧
    (∃ y : M, ctx.Y y ∈ trappedRegion (closedBall k₀ (R₂ / 40)) u₁
      (fun z => u_g (cm1SectorLog θ_mid z))) ∧
    (∃ y : M, ctx.Y y ∈ trappedRegion (closedBall k₀ (R₂ / 40))
      (fun z => u_g (cm1SectorLog θ_mid z)) u₃) := by
  intro U_sec k₀ u₁ u₃
  have hpi : 0 < Real.pi := Real.pi_pos
  have hR₂_pos : 0 < R₂ := by linarith
  -- Choose the chart (`α_lo` vs `α_lo + π`, `α_hi` vs `α_hi + π`) covering `θ_lo_w ± π/3` and `θ_hi_w ± π/3`.
  let α_lo_c : ℝ := if α_lo + Real.pi / 3 < θ_lo_w ∧ θ_lo_w < α_lo + 2 * Real.pi - Real.pi / 3 then α_lo else α_lo + Real.pi
  let α_hi_c : ℝ := if α_hi + Real.pi / 3 < θ_hi_w ∧ θ_hi_w < α_hi + 2 * Real.pi - Real.pi / 3 then α_hi else α_hi + Real.pi
  have hmg_lo_c : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_lo u_lo (R₂ / 4) (2 * w_ext * R₂) α_lo_c 1 spacerDeltaW := by
    dsimp only [α_lo_c]; split_ifs <;> assumption
  have hmg_hi_c : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_hi u_hi (R₂ / 4) (2 * w_ext * R₂) α_hi_c 1 spacerDeltaW := by
    dsimp only [α_hi_c]; split_ifs <;> assumption
  have hθlo_bounds : α_lo_c + Real.pi / 3 < θ_lo_w ∧ θ_lo_w + Real.pi / 3 < α_lo_c + 2 * Real.pi * (1 : ℕ) := by
    dsimp only [α_lo_c]
    split_ifs with h1
    · norm_num; exact ⟨h1.1, by linarith [h1.2]⟩
    · rcases hn_lo with h2 | h2
      · exact absurd h2 h1
      · norm_num; exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have hθhi_bounds : α_hi_c + Real.pi / 3 < θ_hi_w ∧ θ_hi_w + Real.pi / 3 < α_hi_c + 2 * Real.pi * (1 : ℕ) := by
    dsimp only [α_hi_c]
    split_ifs with h1
    · norm_num; exact ⟨h1.1, by linarith [h1.2]⟩
    · rcases hn_hi with h2 | h2
      · exact absurd h2 h1
      · norm_num; exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  -- Corresponding matched angles in `Ψ_g`: `θ_lo_g = θ_lo_w + 2π k_lo`, `θ_hi_g = θ_hi_w + 2π k_hi`.
  let θ_lo_g : ℝ := θ_lo_w + 2 * Real.pi * (k_lo : ℝ)
  let θ_hi_g : ℝ := θ_hi_w + 2 * Real.pi * (k_hi : ℝ)
  let u_m : ℂ → ℝ := fun z => u_g (cm1SectorLog θ_mid z)
  let v_lo_g : ℂ → ℝ := fun z => u_g (cm1SectorLog θ_lo_g z)
  let v_hi_g : ℂ → ℝ := fun z => u_g (cm1SectorLog θ_hi_g z)
  have hord_nat : ∀ (w : ℂ) (k : ℕ), 0 < k → w ∈ almostFlatLogRegion r₂ R₂ α m₀ →
      w + (k : ℂ) * logarithmicGraphStep ∈ almostFlatLogRegion r₂ R₂ α m₀ →
      u_g w < u_g (w + (k : ℂ) * logarithmicGraphStep) := fun _ _ hk hw hw1 =>
    cm1_spacer_ord_nat hord hk hw hw1
  have hspan_bound : ∀ {t θ_a θ_b B_bound : ℝ}, r₂ < t → t < R₂ →
      α < θ_a → θ_a ≤ θ_b → θ_b < α + 2 * Real.pi * (m₀ : ℝ) →
      Complex.exp ((θ_a : ℂ) * I) = Complex.exp ((θ_b : ℂ) * I) →
      (∀ θ_0 : ℝ, α < θ_0 → θ_0 < α + 2 * Real.pi →
        u_g ((Real.log t : ℂ) + ((θ_0 + 2 * Real.pi * ((m₀ - 1 : ℕ) : ℝ) : ℝ) : ℂ) * I) -
          u_g ((Real.log t : ℂ) + (θ_0 : ℂ) * I) ≤ B_bound) →
      u_g ((Real.log t : ℂ) + (θ_b : ℂ) * I) - u_g ((Real.log t : ℂ) + (θ_a : ℂ) * I) ≤ B_bound :=
    fun ht1 ht2 ha hab hb hex hB => cm1_spacer_span_bound ctx hr₂ (by omega) mg_g hord ht1 ht2 ha hab hb hex hB
  -- Determine exact band location of `θ_lo_g` and `θ_hi_g` by evaluating `hmatch_lo`/`hmatch_hi` at `R₂ / 2`.
  have hθlog_band : α + 2 * Real.pi < θ_lo_g ∧ θ_lo_g < α + 2 * Real.pi * ((1 + B_w : ℕ) : ℝ) := by
    set ξ_t : ℂ := (Real.log (R₂ / 2) : ℂ) + (θ_lo_w : ℂ) * I
    have hξ_mem : ξ_t ∈ almostFlatLogRegion (R₂ / 4) R₂ α_lo 1 ∪ almostFlatLogRegion (R₂ / 4) R₂ (α_lo + Real.pi) 1 := by
      have hre1 : Real.log (R₂ / 4) < ξ_t.re := by simpa [ξ_t] using Real.log_lt_log (by positivity) (by linarith)
      have hre2 : ξ_t.re < Real.log R₂ := by simpa [ξ_t] using Real.log_lt_log (by positivity) (by linarith)
      dsimp only [α_lo_c] at hθlo_bounds
      by_cases h1 : α_lo + Real.pi / 3 < θ_lo_w ∧ θ_lo_w < α_lo + 2 * Real.pi - Real.pi / 3
      · left; exact ⟨hre1, hre2, by simp [ξ_t]; linarith, by simp [ξ_t]; linarith⟩
      · right; rcases hn_lo with h2 | h2
        · exact absurd h2 h1
        · exact ⟨hre1, hre2, by simp [ξ_t]; linarith, by simp [ξ_t]; linarith⟩
    have hm := (hmatch_lo ξ_t hξ_mem).1
    have him : (ξ_t + (k_lo : ℂ) * (2 * Real.pi * I)).im = θ_lo_g := by
      simp [ξ_t, θ_lo_g]; ring
    have hm1 := hm.2.2.1
    have hm2 := hm.2.2.2
    rw [him] at hm1 hm2
    exact ⟨by simpa using hm1, by push_cast at hm2 ⊢; linarith only [hm2]⟩
  have hθhig_band : α + 2 * Real.pi * ((m₀ - B_w - 1 : ℕ) : ℝ) < θ_hi_g ∧
      θ_hi_g < α + 2 * Real.pi * ((m₀ - 1 : ℕ) : ℝ) := by
    set ξ_t : ℂ := (Real.log (R₂ / 2) : ℂ) + (θ_hi_w : ℂ) * I
    have hξ_mem : ξ_t ∈ almostFlatLogRegion (R₂ / 4) R₂ α_hi 1 ∪ almostFlatLogRegion (R₂ / 4) R₂ (α_hi + Real.pi) 1 := by
      have hre1 : Real.log (R₂ / 4) < ξ_t.re := by simpa [ξ_t] using Real.log_lt_log (by positivity) (by linarith)
      have hre2 : ξ_t.re < Real.log R₂ := by simpa [ξ_t] using Real.log_lt_log (by positivity) (by linarith)
      by_cases h1 : α_hi + Real.pi / 3 < θ_hi_w ∧ θ_hi_w < α_hi + 2 * Real.pi - Real.pi / 3
      · left; exact ⟨hre1, hre2, by simp [ξ_t]; linarith, by simp [ξ_t]; linarith⟩
      · right; rcases hn_hi with h2 | h2
        · exact absurd h2 h1
        · exact ⟨hre1, hre2, by simp [ξ_t]; linarith, by simp [ξ_t]; linarith⟩
    have hm := (hmatch_hi ξ_t hξ_mem).1
    have him : (ξ_t + (k_hi : ℂ) * (2 * Real.pi * I)).im = θ_hi_g := by
      simp [ξ_t, θ_hi_g]; ring
    have hm1 := hm.2.2.1
    have hm2 := hm.2.2.2
    rw [him] at hm1 hm2
    have hsum : ((m₀ - B_w - 1 : ℕ) : ℝ) + (B_w : ℝ) = ((m₀ - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show (m₀ - B_w - 1) + B_w = m₀ - 1 by omega)
    exact ⟨hm1, by nlinarith only [hm2, hsum, hpi]⟩
  -- Integer turn gaps: `θ_lo_g + 2π ≤ θ_mid` and `θ_mid + 2π ≤ θ_hi_g`.
  have hθlog_exp : Complex.exp ((θ_lo_g : ℂ) * I) = Complex.exp ((θ_mid : ℂ) * I) := by
    dsimp only [θ_lo_g]
    rw [show ((θ_lo_w + 2 * Real.pi * (k_lo : ℝ) : ℝ) : ℂ) * I =
      (θ_lo_w : ℂ) * I + (k_lo : ℂ) * (2 * Real.pi * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hθlo_exp]
  have hθhig_exp : Complex.exp ((θ_hi_g : ℂ) * I) = Complex.exp ((θ_mid : ℂ) * I) := by
    dsimp only [θ_hi_g]
    rw [show ((θ_hi_w + 2 * Real.pi * (k_hi : ℝ) : ℝ) : ℂ) * I =
      (θ_hi_w : ℂ) * I + (k_hi : ℂ) * (2 * Real.pi * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hθhi_exp]
  have hgap_lo_mid : θ_lo_g + 2 * Real.pi ≤ θ_mid := by
    have h1 : ((1 + B_w : ℕ) : ℝ) + 1 ≤ (k_M : ℝ) := by exact_mod_cast (show 1 + B_w + 1 ≤ k_M by omega)
    nlinarith only [hθlog_band.2, hθ_lo, h1, hpi]
  have hgap_mid_hi : θ_mid + 2 * Real.pi ≤ θ_hi_g := by
    have h1 : ((k_M + m : ℕ) : ℝ) + 1 ≤ ((m₀ - B_w - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show k_M + m + 1 ≤ m₀ - B_w - 1 by omega)
    nlinarith only [hθhig_band.1, hθ_hi, h1, hpi]
  -- Matching `u₁ = v_lo_g` and `u₃ = v_hi_g` on `cm1PolarSector (R₂ / 4) R₂ θ_mid (π / 3)`.
  have hlog_shift : ∀ (θ_a : ℝ) (k : ℤ) (z : ℂ),
      Complex.exp ((θ_a : ℂ) * I) = Complex.exp ((θ_mid : ℂ) * I) →
      cm1SectorLog (θ_a + 2 * Real.pi * (k : ℝ)) z =
        cm1SectorLog θ_a z + (k : ℂ) * (2 * Real.pi * I) := fun θ_a k z h => by
    unfold cm1SectorLog
    have he : Complex.exp (-(((θ_a + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * I)) =
        Complex.exp (-((θ_a : ℂ) * I)) := by
      rw [Complex.exp_neg, Complex.exp_neg,
        show ((θ_a + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * I = (θ_a : ℂ) * I + (k : ℂ) * (2 * Real.pi * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [he]; push_cast; ring
  have hu₁_eq_vg : ∀ z ∈ cm1PolarSector (R₂ / 4) R₂ θ_mid (Real.pi / 3), u₁ z = v_lo_g z := by
    intro z hz
    have hrot : z * Complex.exp (-((θ_lo_w : ℂ) * I)) = z * Complex.exp (-((θ_mid : ℂ) * I)) := by
      rw [Complex.exp_neg, Complex.exp_neg, hθlo_exp]
    have hz_arg := hz.2.2.2
    rw [← hrot] at hz_arg
    have harg := abs_lt.mp hz_arg
    have hξ_mem : cm1SectorLog θ_lo_w z ∈
        almostFlatLogRegion (R₂ / 4) R₂ α_lo 1 ∪ almostFlatLogRegion (R₂ / 4) R₂ (α_lo + Real.pi) 1 := by
      have hre1 : Real.log (R₂ / 4) < (cm1SectorLog θ_lo_w z).re := by
        rw [cm1_sectorLog_re]; exact Real.log_lt_log (by positivity) hz.1
      have hre2 : (cm1SectorLog θ_lo_w z).re < Real.log R₂ := by
        rw [cm1_sectorLog_re]; exact Real.log_lt_log (lt_trans (by positivity) hz.1) hz.2.1
      by_cases h1 : α_lo + Real.pi / 3 < θ_lo_w ∧ θ_lo_w < α_lo + 2 * Real.pi - Real.pi / 3
      · left; exact ⟨hre1, hre2, by rw [cm1_sectorLog_im]; linarith only [h1.1, harg.1],
          by rw [cm1_sectorLog_im]; simp only [Nat.cast_one, mul_one]; linarith only [h1.2, harg.2]⟩
      · right; rcases hn_lo with h2 | h2
        · exact absurd h2 h1
        · exact ⟨hre1, hre2, by rw [cm1_sectorLog_im]; linarith only [h2.1, harg.1],
            by rw [cm1_sectorLog_im]; simp only [Nat.cast_one, mul_one]; linarith only [h2.2, harg.2]⟩
    dsimp only [u₁, v_lo_g, θ_lo_g]
    rw [hlog_shift θ_lo_w k_lo z hθlo_exp]
    exact (hmatch_lo _ hξ_mem).2.2
  have hu₃_eq_vg : ∀ z ∈ cm1PolarSector (R₂ / 4) R₂ θ_mid (Real.pi / 3), u₃ z = v_hi_g z := by
    intro z hz
    have hrot : z * Complex.exp (-((θ_hi_w : ℂ) * I)) = z * Complex.exp (-((θ_mid : ℂ) * I)) := by
      rw [Complex.exp_neg, Complex.exp_neg, hθhi_exp]
    have hz_arg := hz.2.2.2
    rw [← hrot] at hz_arg
    have harg := abs_lt.mp hz_arg
    have hξ_mem : cm1SectorLog θ_hi_w z ∈
        almostFlatLogRegion (R₂ / 4) R₂ α_hi 1 ∪ almostFlatLogRegion (R₂ / 4) R₂ (α_hi + Real.pi) 1 := by
      have hre1 : Real.log (R₂ / 4) < (cm1SectorLog θ_hi_w z).re := by
        rw [cm1_sectorLog_re]; exact Real.log_lt_log (by positivity) hz.1
      have hre2 : (cm1SectorLog θ_hi_w z).re < Real.log R₂ := by
        rw [cm1_sectorLog_re]; exact Real.log_lt_log (lt_trans (by positivity) hz.1) hz.2.1
      by_cases h1 : α_hi + Real.pi / 3 < θ_hi_w ∧ θ_hi_w < α_hi + 2 * Real.pi - Real.pi / 3
      · left; exact ⟨hre1, hre2, by rw [cm1_sectorLog_im]; linarith only [h1.1, harg.1],
          by rw [cm1_sectorLog_im]; simp only [Nat.cast_one, mul_one]; linarith only [h1.2, harg.2]⟩
      · right; rcases hn_hi with h2 | h2
        · exact absurd h2 h1
        · exact ⟨hre1, hre2, by rw [cm1_sectorLog_im]; linarith only [h2.1, harg.1],
            by rw [cm1_sectorLog_im]; simp only [Nat.cast_one, mul_one]; linarith only [h2.2, harg.2]⟩
    dsimp only [u₃, v_hi_g, θ_hi_g]
    rw [hlog_shift θ_hi_w k_hi z hθhi_exp]
    exact (hmatch_hi _ hξ_mem).2.2
  -- Inner ordering, `TrappedWalls`/`TrappedScale` on `(r₂, R₂)`, and presence handoff to `k₀`.
  obtain ⟨hord_g_sec, hw_lh, hs_lh, hp₀_V, hp₀_U, hpres_p0_lh, hpresentBelow, hpresentAbove⟩ :=
    cm1_spacer_inner_presence_and_handoff ctx hw hr₂ hr2E h48rE hRf hτ0 hτ1 hkM_lo hkM_hi
      mg_g hord hheight hgap_all hpres hθ_lo hθ_hi hθlog_band hθhig_band
      hθlog_exp hθhig_exp hu₁_eq_vg hu₃_eq_vg
  have hθlog_m : α + Real.pi / 3 ≤ θ_lo_g ∧ θ_lo_g + Real.pi / 3 ≤ α + 2 * Real.pi * (m₀ : ℝ) :=
    ⟨by linarith only [hθlog_band.1, hpi], by
      have : ((1 + B_w : ℕ) : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast (show 1 + B_w + 1 ≤ m₀ by omega)
      nlinarith only [hθlog_band.2, this, hpi]⟩
  have hθhig_m : α + Real.pi / 3 ≤ θ_hi_g ∧ θ_hi_g + Real.pi / 3 ≤ α + 2 * Real.pi * (m₀ : ℝ) :=
    ⟨by have : (1 : ℝ) ≤ ((m₀ - B_w - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m₀ - B_w - 1 by omega)
        nlinarith only [hθhig_band.1, this, hpi],
     by have : ((m₀ - 1 : ℕ) : ℝ) = (m₀ : ℝ) - 1 := by rw [Nat.cast_sub (show 1 ≤ m₀ by omega), Nat.cast_one]
        nlinarith only [hθhig_band.2, this, hpi]⟩
  have hVg_conn : IsPreconnected (cm1PolarSector ((8 / 7 : ℝ) * r₂) ((8 / 9 : ℝ) * R₂) θ_mid (Real.pi / 4)) :=
    cm1_polarSector_isPreconnected (by positivity) (by positivity) (by linarith only [hpi])
  have hk₀_norm : ‖k₀‖ = (17 / 20 : ℝ) * R₂ := by
    dsimp only [k₀]
    rw [show ((17 / 20 : ℝ) * R₂ : ℂ) = (((17 / 20 : ℝ) * R₂ : ℝ) : ℂ) by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hk₀_rot : k₀ * Complex.exp (-((θ_mid : ℂ) * I)) = (((17 / 20 : ℝ) * R₂ : ℝ) : ℂ) := by
    dsimp only [k₀]; rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]; push_cast; ring
  have hk₀_Vg : k₀ ∈ cm1PolarSector ((8 / 7 : ℝ) * r₂) ((8 / 9 : ℝ) * R₂) θ_mid (Real.pi / 4) :=
    ⟨by rw [hk₀_norm]; linarith only [hr₂, hr2E, h48rE],
     by rw [hk₀_norm]; linarith only [hR₂_pos],
     by rw [hk₀_rot]; simp; positivity,
     by rw [hk₀_rot, Complex.arg_ofReal_of_nonneg (by positivity), abs_zero]; positivity⟩
  have hball_k0_sub : closedBall k₀ (R₂ / 40) ⊆ cm1PolarSector (R₂ / 4) R₂ θ_mid (Real.pi / 3) := by
    have hk₀_in : k₀ ∈ cm1PolarSector ((R₂ / 4) / (1 - 1 / 20)) (R₂ / (1 + 1 / 20)) θ_mid (Real.pi / 4) :=
      ⟨by rw [hk₀_norm]; norm_num; linarith only [hR₂_pos],
       by rw [hk₀_norm]; norm_num; linarith only [hR₂_pos],
       hk₀_Vg.2.2.1, hk₀_Vg.2.2.2⟩
    have hsub := cm1_polarSector_closedBall_subset (β_out := Real.pi / 3) (c := 1 / 20) (by norm_num) (by norm_num)
      (by linarith [Real.pi_gt_three]) (by linarith only [hpi]) hk₀_in
    refine Subset.trans (closedBall_subset_closedBall ?_) hsub
    rw [hk₀_norm]; linarith only [hR₂_pos]
  -- Build `TrappedWalls`/`TrappedScale` on `U_sec` / `V_w = cm1PolarSector (R₂ / 3) ((7/4) w_ext R₂) θ_mid (π/4)` for `(u₁, u₃)`!
  have hu_anchor_val : |u₁ k₀| ≤ r₂ / 2 + τ₁ * R₂ ∧ |u₃ k₀| ≤ r₂ / 2 + τ₁ * R₂ ∧
      |u₃ k₀ - u₁ k₀| ≤ δ * R₂ := by
    have hk₀_s : k₀ ∈ cm1PolarSector (R₂ / 4) R₂ θ_mid (Real.pi / 3) :=
      ⟨by rw [hk₀_norm]; linarith only [hR₂_pos], by rw [hk₀_norm]; linarith only [hR₂_pos],
       hk₀_Vg.2.2.1, hk₀_Vg.2.2.2.trans (by linarith only [hpi])⟩
    rw [hu₁_eq_vg k₀ hk₀_s, hu₃_eq_vg k₀ hk₀_s]
    have hlog_k : ∀ θ_a : ℝ, Complex.exp ((θ_a : ℂ) * I) = Complex.exp ((θ_mid : ℂ) * I) →
        cm1SectorLog θ_a k₀ = (Real.log ((17 / 20 : ℝ) * R₂) : ℂ) + (θ_a : ℂ) * I := fun θ_a ha => by
      have hrot : k₀ * Complex.exp (-((θ_a : ℂ) * I)) = (((17 / 20 : ℝ) * R₂ : ℝ) : ℂ) := by
        rw [Complex.exp_neg, ha, ← Complex.exp_neg]; exact hk₀_rot
      unfold cm1SectorLog
      rw [hrot, Complex.ofReal_log (by positivity)]
    have h1 : |v_lo_g k₀| ≤ r₂ / 2 + τ₁ * R₂ := by
      dsimp only [v_lo_g]; rw [hlog_k θ_lo_g hθlog_exp]
      have hm : (Real.log ((17 / 20 : ℝ) * R₂) : ℂ) + (θ_lo_g : ℂ) * I ∈ almostFlatLogRegion r₂ R₂ α m₀ :=
        ⟨by simpa using Real.log_lt_log hr₂ (by linarith only [hr₂, hr2E, h48rE]),
         by simpa using Real.log_lt_log (by positivity) (by linarith only [hR₂_pos]),
         by simp; linarith only [hθlog_m.1, hpi], by simp; linarith only [hθlog_m.2, hpi]⟩
      have hh := hheight _ hm
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero,
        Real.exp_log (by positivity : 0 < (17 / 20 : ℝ) * R₂)] at hh
      nlinarith only [hh, hτ0, hR₂_pos]
    have h3 : |v_hi_g k₀| ≤ r₂ / 2 + τ₁ * R₂ := by
      dsimp only [v_hi_g]; rw [hlog_k θ_hi_g hθhig_exp]
      have hm : (Real.log ((17 / 20 : ℝ) * R₂) : ℂ) + (θ_hi_g : ℂ) * I ∈ almostFlatLogRegion r₂ R₂ α m₀ :=
        ⟨by simpa using Real.log_lt_log hr₂ (by linarith only [hr₂, hr2E, h48rE]),
         by simpa using Real.log_lt_log (by positivity) (by linarith only [hR₂_pos]),
         by simp; linarith only [hθhig_m.1, hpi], by simp; linarith only [hθhig_m.2, hpi]⟩
      have hh := hheight _ hm
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero,
        Real.exp_log (by positivity : 0 < (17 / 20 : ℝ) * R₂)] at hh
      nlinarith only [hh, hτ0, hR₂_pos]
    have hgap : |v_hi_g k₀ - v_lo_g k₀| ≤ δ * R₂ := by
      have hpos : 0 < v_hi_g k₀ - v_lo_g k₀ := by
        have hk0_g : k₀ ∈ cm1PolarSector r₂ R₂ θ_mid (Real.pi / 3) :=
          ⟨by rw [hk₀_norm]; linarith only [hr₂, hr2E, h48rE], by rw [hk₀_norm]; linarith only [hR₂_pos],
           hk₀_s.2.2.1, hk₀_s.2.2.2⟩
        linarith only [(hord_g_sec k₀ hk0_g).1, (hord_g_sec k₀ hk0_g).2]
      rw [abs_of_pos hpos]; dsimp only [v_lo_g, v_hi_g]
      rw [hlog_k θ_lo_g hθlog_exp, hlog_k θ_hi_g hθhig_exp]
      exact hspan_bound (by linarith only [hr₂, hr2E, h48rE]) (by linarith only [hR₂_pos])
        (by linarith only [hθlog_m.1, hpi]) (by linarith only [hgap_lo_mid, hgap_mid_hi, hpi])
        (by linarith only [hθhig_m.2, hpi]) (hθlog_exp.trans hθhig_exp.symm)
        (fun θ_0 h1 h2 => hgap_outer θ_0 h1 h2 ((17 / 20 : ℝ) * R₂) ⟨by linarith only [hR₂_pos], by linarith only [hR₂_pos]⟩)
    exact ⟨h1, h3, hgap⟩
  have hu_var_from_k0 : ∀ (u_log : ℂ → ℝ) (α_c θ_w : ℝ) (Ψ : ℂ → barrierRegularLocus ctx.Q),
      AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
        (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
        (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ u_log (R₂ / 4) (2 * w_ext * R₂) α_c 1 spacerDeltaW →
      Complex.exp ((θ_w : ℂ) * I) = Complex.exp ((θ_mid : ℂ) * I) →
      α_c + Real.pi / 3 < θ_w → θ_w + Real.pi / 3 < α_c + 2 * Real.pi * (1 : ℕ) →
      ∀ z ∈ U_sec, |u_log (cm1SectorLog θ_w z) - u_log (cm1SectorLog θ_w k₀)| ≤ spacerDeltaW * (7 * ‖z‖) :=
    fun _ _ _ _ mg hθw hlo hhi _ hz =>
      cm1_spacer_wall_var_from_k0 ctx hR₂_pos hw mg hθw hlo hhi hz
  have hu_height_U : ∀ z ∈ U_sec, |u₁ z| ≤ 2 * ‖z‖ ∧ |u₃ z| ≤ 2 * ‖z‖ := fun z hz => by
    have hv1 := hu_var_from_k0 u_lo α_lo_c θ_lo_w Ψ_lo hmg_lo_c hθlo_exp hθlo_bounds.1 hθlo_bounds.2 z hz
    have hv3 := hu_var_from_k0 u_hi α_hi_c θ_hi_w Ψ_hi hmg_hi_c hθhi_exp hθhi_bounds.1 hθhi_bounds.2 z hz
    have h1 : |u₁ z| ≤ |u₁ z - u₁ k₀| + |u₁ k₀| := by
      have := abs_add_le (u₁ z - u₁ k₀) (u₁ k₀); rwa [sub_add_cancel] at this
    have h3 : |u₃ z| ≤ |u₃ z - u₃ k₀| + |u₃ k₀| := by
      have := abs_add_le (u₃ z - u₃ k₀) (u₃ k₀); rwa [sub_add_cancel] at this
    have hdw : spacerDeltaW = 21 / 10 ^ 7 := rfl
    have hR2_le : R₂ < 4 * ‖z‖ := by linarith only [hz.1]
    exact ⟨by nlinarith only [h1, hv1, hu_anchor_val.1, hr₂, hr2E, h48rE, hτ1, hdw, hR2_le],
      by nlinarith only [h3, hv3, hu_anchor_val.2.1, hr₂, hr2E, h48rE, hτ1, hdw, hR2_le]⟩
  have hthin_w : ∀ z ∈ cm1PolarSector (R₂ / 3) ((7 / 4 : ℝ) * w_ext * R₂) θ_mid (Real.pi / 4),
      |u₃ z - u₁ z| ≤ ‖z‖ / 6400 := fun z hz => by
    have hz_U : z ∈ U_sec := ⟨by linarith only [hz.1, hR₂_pos], by nlinarith only [hz.2.1, hw, hR₂_pos],
      hz.2.2.1, hz.2.2.2.trans (by linarith only [hpi])⟩
    have hv1 := hu_var_from_k0 u_lo α_lo_c θ_lo_w Ψ_lo hmg_lo_c hθlo_exp hθlo_bounds.1 hθlo_bounds.2 z hz_U
    have hv3 := hu_var_from_k0 u_hi α_hi_c θ_hi_w Ψ_hi hmg_hi_c hθhi_exp hθhi_bounds.1 hθhi_bounds.2 z hz_U
    have htri : |u₃ z - u₁ z| ≤ |u₃ z - u₃ k₀| + |u₃ k₀ - u₁ k₀| + |u₁ z - u₁ k₀| := by
      have h1 := abs_add_le (u₃ z - u₃ k₀) (u₃ k₀ - u₁ k₀)
      have h2 := abs_add_le ((u₃ z - u₃ k₀) + (u₃ k₀ - u₁ k₀)) (u₁ k₀ - u₁ z)
      have heq : (u₃ z - u₃ k₀) + (u₃ k₀ - u₁ k₀) + (u₁ k₀ - u₁ z) = u₃ z - u₁ z := by ring
      rw [heq, abs_sub_comm (u₁ k₀) (u₁ z)] at h2; linarith only [h1, h2]
    have hdw : spacerDeltaW = 21 / 10 ^ 7 := rfl
    have hR2_le : R₂ < 3 * ‖z‖ := by linarith only [hz.1]
    nlinarith only [htri, hv1, hv3, hu_anchor_val.2.2, hδ_le, hdw, hR2_le, hR₂_pos]
  have hroom_w : ∀ z ∈ cm1PolarSector (R₂ / 3) ((7 / 4 : ℝ) * w_ext * R₂) θ_mid (Real.pi / 4),
      ‖z‖ + |u₁ z| + |u₃ z| + ‖z‖ / 8 < ctx.Rf := fun z hz => by
    have hz_U : z ∈ U_sec := ⟨by linarith only [hz.1, hR₂_pos], by nlinarith only [hz.2.1, hw, hR₂_pos],
      hz.2.2.1, hz.2.2.2.trans (by linarith only [hpi])⟩
    have hh := hu_height_U z hz_U
    nlinarith only [hh.1, hh.2, hz.2.1, hRf, hw, hR₂_pos]
  obtain ⟨hw_w, hs_w, hsm_w, hmin_w, hgrad_w, hwall_lo, hwall_hi⟩ :=
    cm1_spacer_two_sheets_trapped_walls ctx (by positivity) spacerDeltaW_nonneg spacer_master_small
      spacerDeltaW_nonneg le_rfl spacerDeltaW_nonneg le_rfl hmg_lo_c hmg_hi_c hθlo_exp hθhi_exp hθlo_bounds.1.le hθlo_bounds.2.le
      hθhi_bounds.1.le hθhi_bounds.2.le (by linarith only [hR₂_pos]) (by nlinarith only [hw, hR₂_pos]) hthin_w hroom_w
  -- Handoff `TrappedPresence` from `(V_g, v_lo_g, v_hi_g)` to `(V_w, u₁, u₃)` at `k₀`!
  have hVw_conn : IsPreconnected (cm1PolarSector (R₂ / 3) ((7 / 4 : ℝ) * w_ext * R₂) θ_mid (Real.pi / 4)) :=
    cm1_polarSector_isPreconnected (by positivity) (by positivity) (by linarith only [hpi])
  have hk₀_Vw : k₀ ∈ cm1PolarSector (R₂ / 3) ((7 / 4 : ℝ) * w_ext * R₂) θ_mid (Real.pi / 4) :=
    ⟨by rw [hk₀_norm]; linarith only [hR₂_pos], by rw [hk₀_norm]; nlinarith only [hw, hR₂_pos],
     hk₀_Vg.2.2.1, hk₀_Vg.2.2.2⟩
  have hpf_w := f6_walls_pinch_free_handoff hw_lh hs_lh hVg_conn hp₀_V
    ((hord_g_sec _ hp₀_U).1.trans (hord_g_sec _ hp₀_U).2) hpres_p0_lh hw_w hs_w hVw_conn
    hk₀_Vg hk₀_Vw (ρ := R₂ / 40)
    (fun z hz => by
      have hz_s := hball_k0_sub (ball_subset_closedBall hz)
      exact ⟨⟨hz_s.1, hz_s.2.1.trans (by nlinarith only [hw, hR₂_pos]), hz_s.2.2.1, hz_s.2.2.2⟩,
        (hu₁_eq_vg z hz_s).symm, (hu₃_eq_vg z hz_s).symm⟩)
    (by rw [hk₀_norm]; linarith only [hR₂_pos]) (by linarith only [norm_nonneg k₀, hR₂_pos])
  have hharnack_sec := cm1_spacer_sector_harnack_gap ctx hw hr₂ hR₂_pos (by linarith only [hr₂, hr2E, h48rE])
    (by omega) mg_g hord hgap_outer hθlog_m hθhig_m (by linarith only [hgap_lo_mid, hgap_mid_hi, hpi])
    hθlog_exp hθhig_exp hu₁_eq_vg hu₃_eq_vg hw_w hs_w hsm_w hmin_w hgrad_w (hpf_w k₀ hk₀_Vw)
  have hcurv_u₁ := cm1_spacer_wall_curvature_bound ctx hR₂_pos hw hmg_lo_c hcurv_lo hn_lo hθlo_bounds
    hθlo_exp (fun z hz => (hsm_w z hz).1) (fun z hz => (hmin_w z hz).1)
  refine ⟨hsm_w, hmin_w, hw_w.lipschitz, hwall_lo, hwall_hi, hu_height_U, hcurv_u₁,
    fun z hz => by
      rw [hu₁_eq_vg z hz, hu₃_eq_vg z hz]
      exact hord_g_sec z ⟨by linarith only [hz.1, hr₂, hr2E, h48rE], hz.2.1, hz.2.2.1, hz.2.2.2⟩,
    hharnack_sec, hpresentBelow, hpresentAbove⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_spacer_two_walls_harnack_on_sector
