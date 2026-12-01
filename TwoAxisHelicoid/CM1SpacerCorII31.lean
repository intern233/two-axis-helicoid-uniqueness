import TwoAxisHelicoid.CM1SpacerCorII31Band
import TwoAxisHelicoid.CM1SpacerCorII31Wedge
import TwoAxisHelicoid.MinimalSurfaceReparametrization

/-!
# Node H5 Unconditional Closure: CM I Corollary II.3.1-R1 (`CM1SpacerCorII31`)

Discharges `CM1CorII31Step` unconditionally on an immersed F6 Morrey spacer disk `ctx` using
`CM1SpacerCorII31Band` (two horizontal barrier walls `(Ψ_lo, u_lo)` and `(Ψ_hi, u_hi)`),
`CM1SpacerCorII31Harnack` (pinch-free presence propagation to `k₀ = (17/20) R₂ e^{i θ}` + radial
Harnack gap across `cm1PolarSector ((16/25) R₂) ((3/2) w_ext R₂) θ (π/6)`), and
`SpacerCorII31.spacer_corII31_middle_sheet_of_TI_lip` on the wide convex wedge `cm1FatWedge`
(which contains EVERY curvature ball `ball (r e^{i θ}) (r / 4)` for `r ∈ ((9/10) R₂, w_ext R₂)`).

Main export:
* `cm1_spacer_corII31_step : CM1CorII31Step`
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter MeasureTheory Metric Topology Manifold Bundle InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
  DifferentialGeometry.Topology Riemannian
open scoped ContDiff Topology Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 4. Modular assembly helpers for Node H5 (`CM1CorII31Step`) -/

private theorem cm1_corII31_ord_nat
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

private theorem cm1_corII31_span_bound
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
        rw [heq]; exact (cm1_corII31_ord_nat hord (Nat.pos_of_ne_zero hj0) hwa0 (heq ▸ hwa_in)).le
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
        rw [heq]; exact (cm1_corII31_ord_nat hord hd_pos hwb_in (heq ▸ htop_in)).le
    linarith [hB (θ_0 + s) hs_lo hs_hi, hle_a, hle_b]
  have hlim := le_of_tendsto (hcont_diff.continuousWithinAt (s := Ioi 0)) hev_le
  simpa only [add_zero] using hlim

private def CM1CorII31WedgeProp
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    (Ψ_g : ℂ → barrierRegularLocus ctx.Q) (u_lo u_hi : ℂ → ℝ)
    (θ_lo_of θ_hi_of : ℝ → ℝ) (R₂ w_ext ε C_H_pow δ : ℝ)
    (φ_of : ℝ → ℂ → barrierRegularLocus ctx.Q) (θ : ℝ) : Prop :=
  ContinuousOn (φ_of θ) (cm1FatWedge R₂ w_ext θ) ∧
  EqOn (φ_of θ) (fun z => Ψ_g (cm1SectorLog θ z))
    (closedBall (((17 / 20 : ℝ) * R₂ : ℂ) * Complex.exp ((θ : ℂ) * I)) (R₂ / 40)) ∧
  (∀ z ∈ cm1FatWedge R₂ w_ext θ,
    spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (φ_of θ z)) = z ∧
    u_lo (cm1SectorLog (θ_lo_of θ) z) < regularLocusCartesian ctx.Q (φ_of θ z) 2 ∧
    regularLocusCartesian ctx.Q (φ_of θ z) 2 < u_hi (cm1SectorLog (θ_hi_of θ) z) ∧
    ChartTilt (regularLocusCartesian ctx.Q) verticalUnit spacerKappa (φ_of θ z)) ∧
  (∀ z ∈ cm1PolarSector (R₂ / 4) (2 * w_ext * R₂) θ (Real.pi / 3),
    ContDiffAt ℝ ∞ (fun w => u_lo (cm1SectorLog (θ_lo_of θ) w)) z ∧
    MinimalGraphEquation (fun w => u_lo (cm1SectorLog (θ_lo_of θ) w)) z ∧
    chartCurvatureScale (euclideanGraph (fun w => u_lo (cm1SectorLog (θ_lo_of θ) w))) z ≤
      ε / (20000 * ‖z‖)) ∧
  (∀ x ρ, closedBall x ρ ⊆ cm1PolarSector (R₂ / 4) (2 * w_ext * R₂) θ (Real.pi / 3) →
    ∀ z ∈ closedBall x ρ,
      |u_lo (cm1SectorLog (θ_lo_of θ) z) - u_lo (cm1SectorLog (θ_lo_of θ) x)| ≤ spacerDeltaW * ‖z - x‖) ∧
  (∀ z ∈ cm1FatWedge R₂ w_ext θ,
    u_hi (cm1SectorLog (θ_hi_of θ) z) - u_lo (cm1SectorLog (θ_lo_of θ) z) ≤ C_H_pow * (δ * R₂))

private def cm1CorII31PsiM
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    (Ψ_g : ℂ → barrierRegularLocus ctx.Q) (φ_of : ℝ → ℂ → barrierRegularLocus ctx.Q)
    (R₂ : ℝ) (w : ℂ) : barrierRegularLocus ctx.Q :=
  if w.re < Real.log ((17 / 20 : ℝ) * R₂) then Ψ_g w else φ_of w.im (Complex.exp w)

private def cm1CorII31UM
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    (Ψ_g : ℂ → barrierRegularLocus ctx.Q) (φ_of : ℝ → ℂ → barrierRegularLocus ctx.Q)
    (R₂ : ℝ) (w : ℂ) : ℝ :=
  regularLocusCartesian ctx.Q (cm1CorII31PsiM ctx Ψ_g φ_of R₂ w) 2

private theorem cm1_corII31_band_of_mid
    {α : ℝ} {k_M m : ℕ} (hkM : 2 ≤ k_M)
    {θ : ℝ} (h1 : α + 2 * Real.pi * (k_M : ℝ) < θ)
    (h2 : θ < α + 2 * Real.pi * (k_M : ℝ) + 2 * Real.pi * (m : ℝ))
    {θ' : ℝ} (hclose : |θ' - θ| < 1 / 100) :
    α + 2 * Real.pi * ((k_M - 1 : ℕ) : ℝ) < θ' ∧
    θ' < α + 2 * Real.pi * (((k_M - 1) + (m + 2) : ℕ) : ℝ) := by
  have hc1 : ((k_M - 1 : ℕ) : ℝ) = (k_M : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hc2 : (((k_M - 1) + (m + 2) : ℕ) : ℝ) = (k_M : ℝ) + (m : ℝ) + 1 := by
    have : (k_M - 1) + (m + 2) = k_M + m + 1 := by omega
    rw [this]; push_cast; ring
  have hc := abs_lt.mp hclose
  exact ⟨by nlinarith only [h1, hc.1, hc1, Real.pi_gt_three],
    by nlinarith only [h2, hc.2, hc2, Real.pi_gt_three]⟩

private theorem cm1_corII31_glue_wedges
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ_g : ℂ → barrierRegularLocus ctx.Q} {u_lo u_hi : ℂ → ℝ}
    {θ_lo_of θ_hi_of : ℝ → ℝ} {R₂ w_ext ε C_H_pow δ : ℝ}
    {φ_of : ℝ → ℂ → barrierRegularLocus ctx.Q}
    (hR₂_pos : 0 < R₂) (hw : 8 < w_ext)
    {θ₀ θ : ℝ}
    (hsp₀ : CM1CorII31WedgeProp ctx Ψ_g u_lo u_hi θ_lo_of θ_hi_of R₂ w_ext ε C_H_pow δ φ_of θ₀)
    (hsp : CM1CorII31WedgeProp ctx Ψ_g u_lo u_hi θ_lo_of θ_hi_of R₂ w_ext ε C_H_pow δ φ_of θ)
    (hclose : |θ - θ₀| < 1 / 100) :
    EqOn (φ_of θ) (φ_of θ₀) (cm1FatWedge R₂ w_ext θ ∩ cm1FatWedge R₂ w_ext θ₀) := by
  set k_θ : ℂ := ((17 / 20 : ℝ) * R₂ : ℂ) * Complex.exp ((θ : ℂ) * I)
  set k_₀ : ℂ := ((17 / 20 : ℝ) * R₂ : ℂ) * Complex.exp ((θ₀ : ℂ) * I)
  have hk_in_ball0 : k_θ ∈ closedBall k_₀ (R₂ / 40) := by
    rw [mem_closedBall, dist_eq_norm]
    have hsub : k_θ - k_₀ = (((17 / 20 : ℝ) * R₂ : ℝ) : ℂ) *
        (Complex.exp ((θ : ℂ) * I) - Complex.exp ((θ₀ : ℂ) * I)) := by dsimp [k_θ, k_₀]; push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hexp_lip : ‖Complex.exp ((θ : ℂ) * I) - Complex.exp ((θ₀ : ℂ) * I)‖ ≤ |θ - θ₀| := by
      set x : ℝ := θ - θ₀
      have h1 : Complex.exp ((θ : ℂ) * I) - Complex.exp ((θ₀ : ℂ) * I) =
          Complex.exp ((θ₀ : ℂ) * I) * (Complex.exp ((x : ℂ) * I) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; dsimp [x]; push_cast; ring
      rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hsq : ‖Complex.exp ((x : ℂ) * I) - 1‖ ^ 2 ≤ |x| ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.exp_mul_I]
        simp only [sub_re, add_re, Complex.cos_ofReal_re, mul_re, Complex.sin_ofReal_re,
          Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self,
          add_zero, one_re, sub_im, add_im, Complex.cos_ofReal_im, mul_im, one_im, zero_add]
        have hcs := Real.cos_sq_add_sin_sq x
        have hhalf := Real.cos_two_mul (x / 2)
        have h2 : 2 * (x / 2) = x := by ring
        rw [h2] at hhalf
        have hs2 := Real.cos_sq_add_sin_sq (x / 2)
        have hsin := Real.abs_sin_le_abs (x := x / 2)
        have hsin_sq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
          rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
          exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
        rw [sq_abs]
        nlinarith only [hcs, hhalf, hs2, hsin_sq]
      exact le_of_sq_le_sq hsq (abs_nonneg x)
    nlinarith only [hexp_lip, hclose, hR₂_pos]
  have hk_in_K0 : k_θ ∈ cm1FatWedge R₂ w_ext θ₀ := by
    have hk0_eq : k_₀ = (((17 / 20 : ℝ) * R₂ : ℝ) : ℂ) * Complex.exp ((θ₀ : ℂ) * I) := by
      dsimp [k_₀]; push_cast; ring
    rw [hk0_eq] at hk_in_ball0
    exact cm1FatWedge_ray_closedBall_sub hR₂_pos hw le_rfl (by nlinarith only [hw, hR₂_pos]) hk_in_ball0
  have hk_in_K : k_θ ∈ cm1FatWedge R₂ w_ext θ := by
    have hk_eq : k_θ = (((17 / 20 : ℝ) * R₂ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I) := by
      dsimp [k_θ]; push_cast; ring
    rw [hk_eq]
    exact cm1FatWedge_ray_closedBall_sub hR₂_pos hw le_rfl (by nlinarith only [hw, hR₂_pos])
      (mem_closedBall_self (by positivity))
  have hstart : φ_of θ k_θ = φ_of θ₀ k_θ := by
    have hk_self : k_θ ∈ closedBall k_θ (R₂ / 40) := mem_closedBall_self (by positivity)
    rw [hsp.2.1 hk_self, hsp₀.2.1 hk_in_ball0]
    refine congrArg Ψ_g ?_
    have hrot1 : k_θ * Complex.exp (-((θ : ℂ) * I)) = (((17 / 20 : ℝ) * R₂ : ℝ) : ℂ) := by
      dsimp only [k_θ]; rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]; push_cast; ring
    have hrot0 : k_θ * Complex.exp (-((θ₀ : ℂ) * I)) =
        (((17 / 20 : ℝ) * R₂ : ℝ) : ℂ) * Complex.exp (((θ - θ₀ : ℝ) : ℂ) * I) := by
      dsimp only [k_θ]; rw [mul_assoc, ← Complex.exp_add]; push_cast; congr 2; ring
    have harg0 : Complex.arg (k_θ * Complex.exp (-((θ₀ : ℂ) * I))) = θ - θ₀ := by
      rw [hrot0, Complex.arg_real_mul _ (by positivity), Complex.exp_mul_I,
        Complex.arg_cos_add_sin_mul_I ⟨by linarith only [(abs_lt.mp hclose).1, Real.pi_gt_three],
          by linarith only [(abs_lt.mp hclose).2, Real.pi_gt_three]⟩]
    have harg1 : Complex.arg (k_θ * Complex.exp (-((θ : ℂ) * I))) = 0 := by
      rw [hrot1]; exact Complex.arg_ofReal_of_nonneg (by positivity)
    apply Complex.ext
    · rw [cm1_sectorLog_re, cm1_sectorLog_re]
    · rw [cm1_sectorLog_im, cm1_sectorLog_im, harg1, harg0]; ring
  exact cm1_horizontal_chartTilt_eqOn_of_preconnected ctx
    ((cm1FatWedge_convex R₂ w_ext θ).inter (cm1FatWedge_convex R₂ w_ext θ₀)).isPreconnected
    ⟨hk_in_K, hk_in_K0⟩
    (hsp.1.mono inter_subset_left) (hsp₀.1.mono inter_subset_right)
    (fun z hz => (hsp.2.2.1 z hz.1).1) (fun z hz => (hsp₀.2.2.1 z hz.2).1)
    (fun z hz => (hsp.2.2.1 z hz.1).2.2.2) hstart

private theorem cm1_corII31_match_inner
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ_g : ℂ → barrierRegularLocus ctx.Q} {u_g u_lo u_hi : ℂ → ℝ}
    {θ_lo_of θ_hi_of : ℝ → ℝ} {r₂ R₂ w_ext α τ₁ ε C_H_pow δ : ℝ} {m m₀ k_M : ℕ}
    {φ_of : ℝ → ℂ → barrierRegularLocus ctx.Q}
    (hr₂ : 0 < r₂) (hr2R : 48 * r₂ < R₂) (hw : 8 < w_ext)
    (hkM : 2 ≤ k_M) (hm₀_ge : k_M + m ≤ m₀)
    (mg_g : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r₂ R₂ α m₀ τ₁)
    (hφ_spec : ∀ {θ : ℝ},
      α + 2 * Real.pi * ((k_M - 1 : ℕ) : ℝ) < θ →
      θ < α + 2 * Real.pi * (((k_M - 1) + (m + 2) : ℕ) : ℝ) →
      CM1CorII31WedgeProp ctx Ψ_g u_lo u_hi θ_lo_of θ_hi_of R₂ w_ext ε C_H_pow δ φ_of θ)
    {w : ℂ} (hw_mem : w ∈ almostFlatLogRegion r₂ R₂ (α + 2 * Real.pi * (k_M : ℝ)) m) :
    cm1CorII31PsiM ctx Ψ_g φ_of R₂ w = Ψ_g w ∧ cm1CorII31UM ctx Ψ_g φ_of R₂ w = u_g w := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hR₂_pos : 0 < R₂ := by linarith only [hr₂, hr2R]
  have hsub_g : ∀ w' ∈ almostFlatLogRegion r₂ R₂ (α + 2 * Real.pi * (k_M : ℝ)) m,
      w' ∈ almostFlatLogRegion r₂ R₂ α m₀ := fun w' hw' => by
    have h1 : (0 : ℝ) ≤ (k_M : ℝ) := Nat.cast_nonneg k_M
    have h2 : (k_M : ℝ) + (m : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀_ge
    exact ⟨hw'.1, hw'.2.1, by nlinarith only [hw'.2.2.1, h1, hpi], by nlinarith only [hw'.2.2.2, h2, hpi]⟩
  have hΨ : cm1CorII31PsiM ctx Ψ_g φ_of R₂ w = Ψ_g w := by
    unfold cm1CorII31PsiM
    split_ifs with hlt
    · rfl
    · push Not at hlt
      have hb := cm1_corII31_band_of_mid hkM hw_mem.2.2.1 hw_mem.2.2.2 (by simp : |w.im - w.im| < 1 / 100)
      have hsp := hφ_spec hb.1 hb.2
      have hexp_ge : (17 / 20 : ℝ) * R₂ ≤ Real.exp w.re := by
        have := Real.exp_le_exp.mpr hlt; rwa [Real.exp_log (by positivity)] at this
      have hexp_lt : Real.exp w.re < R₂ := by
        have := Real.exp_lt_exp.mpr hw_mem.2.1; rwa [Real.exp_log hR₂_pos] at this
      let seg : Set ℂ := (fun r : ℝ => (r : ℂ) * Complex.exp ((w.im : ℂ) * I)) ''
        Icc ((17 / 20 : ℝ) * R₂) (Real.exp w.re)
      have hseg_conn : IsPreconnected seg :=
        isPreconnected_Icc.image _ (Complex.continuous_ofReal.mul continuous_const).continuousOn
      have hseg_sub_K : seg ⊆ cm1FatWedge R₂ w_ext w.im := by
        rintro _ ⟨r, hr, rfl⟩
        exact cm1FatWedge_ray_closedBall_sub hR₂_pos hw hr.1 (by nlinarith only [hr.2, hexp_lt, hw, hR₂_pos])
          (mem_closedBall_self (by positivity))
      have hseg_sub_sec : seg ⊆ cm1PolarSector (R₂ / 4) R₂ w.im (Real.pi / 3) := by
        rintro _ ⟨r, hr, rfl⟩
        have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr.1
        have hnorm : ‖(r : ℂ) * Complex.exp ((w.im : ℂ) * I)‖ = r := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        have hrot : ((r : ℂ) * Complex.exp ((w.im : ℂ) * I)) * Complex.exp (-((w.im : ℂ) * I)) = (r : ℂ) := by
          rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
        exact ⟨by rw [hnorm]; linarith only [hr.1, hR₂_pos],
          by rw [hnorm]; linarith only [hr.2, hexp_lt],
          by rw [hrot]; simpa using hr_pos,
          by rw [hrot, Complex.arg_ofReal_of_nonneg hr_pos.le, abs_zero]; positivity⟩
      have hseg_maps : MapsTo (cm1SectorLog w.im) seg (almostFlatLogRegion r₂ R₂ α m₀) := by
        rintro _ ⟨r, hr, rfl⟩
        have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr.1
        have hrot : ((r : ℂ) * Complex.exp ((w.im : ℂ) * I)) * Complex.exp (-((w.im : ℂ) * I)) = (r : ℂ) := by
          rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
        have hlog : cm1SectorLog w.im ((r : ℂ) * Complex.exp ((w.im : ℂ) * I)) = (Real.log r : ℂ) + (w.im : ℂ) * I := by
          unfold cm1SectorLog; rw [hrot, Complex.ofReal_log hr_pos.le]
        rw [hlog]
        exact hsub_g _ ⟨by simpa using Real.log_lt_log hr₂ (by linarith only [hr.1, hr₂, hr2R]),
          by simpa using Real.log_lt_log hr_pos (by linarith only [hr.2, hexp_lt]),
          by simpa using hw_mem.2.2.1, by simpa using hw_mem.2.2.2⟩
      have hstart_mem : (((17 / 20 : ℝ) * R₂ : ℂ) * Complex.exp ((w.im : ℂ) * I)) ∈ seg :=
        ⟨(17 / 20 : ℝ) * R₂, left_mem_Icc.mpr hexp_ge, by push_cast; ring⟩
      have hend_mem : Complex.exp w ∈ seg :=
        ⟨Real.exp w.re, right_mem_Icc.mpr hexp_ge, by
          dsimp only; rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]⟩
      have heq_seg := cm1_lift_eqOn_of_preconnected_log ctx.hQ mg_g hseg_conn hstart_mem
        (hsp.1.mono hseg_sub_K)
        (fun z hz => (cm1_sectorLog_contDiffAt (hseg_sub_sec hz).2.2.1).continuousAt.continuousWithinAt)
        hseg_maps
        (fun z hz => by rw [(hsp.2.2.1 z (hseg_sub_K hz)).1, cm1_sectorLog_exp (hseg_sub_sec hz).2.2.1])
        (hsp.2.1 (mem_closedBall_self (by positivity)))
      have hlog_exp : cm1SectorLog w.im (Complex.exp w) = w := by
        have hrot : Complex.exp w * Complex.exp (-((w.im : ℂ) * I)) = ((Real.exp w.re : ℝ) : ℂ) := by
          rw [← Complex.exp_add, Complex.ofReal_exp]; congr 1; apply Complex.ext <;> simp
        unfold cm1SectorLog; rw [hrot, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
        apply Complex.ext <;> simp
      have h1 := heq_seg hend_mem
      simpa [Function.comp_apply, hlog_exp] using h1
  refine ⟨hΨ, ?_⟩
  unfold cm1CorII31UM; rw [hΨ]
  have hgr : regularLocusCartesian ctx.Q (Ψ_g w) = logarithmicGraph u_g w := by
    simpa using mg_g.graph w (hsub_g w hw_mem)
  rw [hgr]; simp [logarithmicGraph]

private theorem cm1_corII31_germ_outer
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ_g : ℂ → barrierRegularLocus ctx.Q} {u_g u_lo u_hi : ℂ → ℝ}
    {θ_lo_of θ_hi_of : ℝ → ℝ} {r₂ R₂ w_ext α τ₁ ε C_H_pow δ : ℝ} {m m₀ k_M : ℕ}
    {φ_of : ℝ → ℂ → barrierRegularLocus ctx.Q}
    (hr₂ : 0 < r₂) (hr2R : 48 * r₂ < R₂) (hw : 8 < w_ext)
    (hkM : 2 ≤ k_M) (hm₀_ge : (k_M - 1) + (m + 2) + 1 ≤ m₀)
    (mg_g : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r₂ R₂ α m₀ τ₁)
    (hφ_spec : ∀ {θ : ℝ},
      α + 2 * Real.pi * ((k_M - 1 : ℕ) : ℝ) < θ →
      θ < α + 2 * Real.pi * (((k_M - 1) + (m + 2) : ℕ) : ℝ) →
      CM1CorII31WedgeProp ctx Ψ_g u_lo u_hi θ_lo_of θ_hi_of R₂ w_ext ε C_H_pow δ φ_of θ)
    {w₀ : ℂ} (hw₀ : w₀ ∈ almostFlatLogRegion r₂ (w_ext * R₂) (α + 2 * Real.pi * (k_M : ℝ)) m)
    (hre0 : Real.log ((17 / 20 : ℝ) * R₂) ≤ w₀.re) :
    cm1CorII31PsiM ctx Ψ_g φ_of R₂ =ᶠ[𝓝 w₀] (fun w => φ_of w₀.im (Complex.exp w)) ∧
    ball (Complex.exp w₀) (R₂ / 40) ⊆ cm1FatWedge R₂ w_ext w₀.im := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hR₂_pos : 0 < R₂ := by linarith only [hr₂, hr2R]
  have hexp0_ge : (17 / 20 : ℝ) * R₂ ≤ Real.exp w₀.re := by
    have := Real.exp_le_exp.mpr hre0; rwa [Real.exp_log (by positivity)] at this
  have hexp0_lt : Real.exp w₀.re < w_ext * R₂ := by
    have := Real.exp_lt_exp.mpr hw₀.2.1; rwa [Real.exp_log (by positivity)] at this
  have hball_sub : ball (Complex.exp w₀) (R₂ / 40) ⊆ cm1FatWedge R₂ w_ext w₀.im := by
    have heq : Complex.exp w₀ = ((Real.exp w₀.re : ℝ) : ℂ) * Complex.exp ((w₀.im : ℂ) * I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
    rw [heq]
    exact ball_subset_closedBall.trans (cm1FatWedge_ray_closedBall_sub hR₂_pos hw hexp0_ge hexp0_lt.le)
  refine ⟨?_, hball_sub⟩
  have hb0 := cm1_corII31_band_of_mid hkM hw₀.2.2.1 hw₀.2.2.2 (by simp : |w₀.im - w₀.im| < 1 / 100)
  have hsp0 := hφ_spec hb0.1 hb0.2
  have hnhds1 : {w : ℂ | |w.im - w₀.im| < 1 / 100} ∈ 𝓝 w₀ :=
    (isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const).mem_nhds
      (by simp)
  have hnhds2 : Complex.exp ⁻¹' ball (Complex.exp w₀) (R₂ / 40) ∈ 𝓝 w₀ :=
    Complex.continuous_exp.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
  have hnhds3 : almostFlatLogRegion r₂ (w_ext * R₂) (α + 2 * Real.pi * (k_M : ℝ)) m ∈ 𝓝 w₀ :=
    (isOpen_almostFlatLogRegion _ _ _ _).mem_nhds hw₀
  filter_upwards [hnhds1, hnhds2, hnhds3] with w hw1 hw2 hw3
  have hbw := cm1_corII31_band_of_mid hkM hw₀.2.2.1 hw₀.2.2.2 hw1
  unfold cm1CorII31PsiM
  split_ifs with hlt
  · have hexp_w_lt : Real.exp w.re < (17 / 20 : ℝ) * R₂ := by
      have := Real.exp_lt_exp.mpr hlt; rwa [Real.exp_log (by positivity)] at this
    have hw_in_K0 : Complex.exp w ∈ cm1FatWedge R₂ w_ext w₀.im := hball_sub hw2
    have hseg_sub_K : segment ℝ (((17 / 20 : ℝ) * R₂ : ℂ) * Complex.exp ((w₀.im : ℂ) * I)) (Complex.exp w) ⊆
        cm1FatWedge R₂ w_ext w₀.im := by
      have hk0_K : (((17 / 20 : ℝ) * R₂ : ℂ) * Complex.exp ((w₀.im : ℂ) * I)) ∈ cm1FatWedge R₂ w_ext w₀.im := by
        have hk0_eq : (((17 / 20 : ℝ) * R₂ : ℂ) * Complex.exp ((w₀.im : ℂ) * I)) =
            (((17 / 20 : ℝ) * R₂ : ℝ) : ℂ) * Complex.exp ((w₀.im : ℂ) * I) := by push_cast; ring
        rw [hk0_eq]
        exact cm1FatWedge_ray_closedBall_sub hR₂_pos hw le_rfl (by nlinarith only [hw, hR₂_pos])
          (mem_closedBall_self (by positivity))
      exact (cm1FatWedge_convex R₂ w_ext w₀.im).segment_subset hk0_K hw_in_K0
    have hseg_sub_sec : segment ℝ (((17 / 20 : ℝ) * R₂ : ℂ) * Complex.exp ((w₀.im : ℂ) * I)) (Complex.exp w) ⊆
        cm1PolarSector (R₂ / 4) R₂ w₀.im (Real.pi / 3) := by
      intro z hz
      have hzK := hseg_sub_K hz
      have hz_lo : R₂ / 4 < ‖z‖ := by
        have := (cm1FatWedge_norm_bounds hR₂_pos hw hzK).1; linarith only [this, hR₂_pos]
      have hz_hi : ‖z‖ < R₂ := by
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
        have hk0_n : ‖((17 / 20 : ℝ) * R₂ : ℂ) * Complex.exp ((w₀.im : ℂ) * I)‖ = (17 / 20 : ℝ) * R₂ := by
          rw [show ((17 / 20 : ℝ) * R₂ : ℂ) = (((17 / 20 : ℝ) * R₂ : ℝ) : ℂ) by push_cast; ring,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            Complex.norm_exp_ofReal_mul_I, mul_one]
        have htri := norm_add_le (a • (((17 / 20 : ℝ) * R₂ : ℂ) * Complex.exp ((w₀.im : ℂ) * I))) (b • Complex.exp w)
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, hk0_n, Complex.norm_exp] at htri
        nlinarith only [htri, ha, hb, hab, hexp_w_lt, hR₂_pos]
      have hthick := cm1FatWedge_thickening_sub_sector hR₂_pos hw
        (self_subset_thickening (spacerRS_pos (by positivity)) _ hzK)
      exact ⟨hz_lo, hz_hi, hthick.2.2.1, hthick.2.2.2.trans (by linarith only [hpi])⟩
    have hseg_maps : MapsTo (cm1SectorLog w₀.im)
        (segment ℝ (((17 / 20 : ℝ) * R₂ : ℂ) * Complex.exp ((w₀.im : ℂ) * I)) (Complex.exp w))
        (almostFlatLogRegion r₂ R₂ α m₀) := fun z hz => by
      have hzs := hseg_sub_sec hz
      have h1 : (1 : ℝ) ≤ ((k_M - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k_M - 1 by omega)
      have h2 : (((k_M - 1) + (m + 2) : ℕ) : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast hm₀_ge
      have harg := abs_lt.mp hzs.2.2.2
      exact ⟨by rw [cm1_sectorLog_re]; exact Real.log_lt_log hr₂ (by linarith only [hzs.1, hr₂, hr2R]),
        by rw [cm1_sectorLog_re]; exact Real.log_lt_log (lt_trans (by positivity) hzs.1) hzs.2.1,
        by rw [cm1_sectorLog_im]; nlinarith only [hb0.1, h1, harg.1, hpi],
        by rw [cm1_sectorLog_im]; nlinarith only [hb0.2, h2, harg.2, hpi]⟩
    have heq_seg := cm1_lift_eqOn_of_preconnected_log ctx.hQ mg_g (convex_segment _ _).isPreconnected
      (left_mem_segment ℝ _ _) (hsp0.1.mono hseg_sub_K)
      (fun z hz => (cm1_sectorLog_contDiffAt (hseg_sub_sec hz).2.2.1).continuousAt.continuousWithinAt)
      hseg_maps
      (fun z hz => by rw [(hsp0.2.2.1 z (hseg_sub_K hz)).1, cm1_sectorLog_exp (hseg_sub_sec hz).2.2.1])
      (hsp0.2.1 (mem_closedBall_self (by positivity)))
    have hlog_w : cm1SectorLog w₀.im (Complex.exp w) = w := by
      have hrot : Complex.exp w * Complex.exp (-((w₀.im : ℂ) * I)) =
          ((Real.exp w.re : ℝ) : ℂ) * Complex.exp (((w.im - w₀.im : ℝ) : ℂ) * I) := by
        rw [← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add]; congr 1
        apply Complex.ext <;> simp [sub_eq_add_neg]
      have harg : Complex.arg (Complex.exp w * Complex.exp (-((w₀.im : ℂ) * I))) = w.im - w₀.im := by
        rw [hrot, Complex.arg_real_mul _ (Real.exp_pos _), Complex.exp_mul_I,
          Complex.arg_cos_add_sin_mul_I ⟨by linarith only [(abs_lt.mp hw1).1, Real.pi_gt_three],
            by linarith only [(abs_lt.mp hw1).2, Real.pi_gt_three]⟩]
      apply Complex.ext
      · simp [cm1_sectorLog_re, Complex.norm_exp]
      · simp only [cm1_sectorLog_im, harg]; ring
    have h1 := heq_seg (right_mem_segment ℝ _ _)
    simpa [Function.comp_apply, hlog_w] using h1.symm
  · push Not at hlt
    have hexp_w_ge : (17 / 20 : ℝ) * R₂ ≤ Real.exp w.re := by
      have := Real.exp_le_exp.mpr hlt; rwa [Real.exp_log (by positivity)] at this
    have hexp_w_lt : Real.exp w.re < w_ext * R₂ := by
      have := Real.exp_lt_exp.mpr hw3.2.1; rwa [Real.exp_log (by positivity)] at this
    have hw_in_Kw : Complex.exp w ∈ cm1FatWedge R₂ w_ext w.im := by
      have heq : Complex.exp w = ((Real.exp w.re : ℝ) : ℂ) * Complex.exp ((w.im : ℂ) * I) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
      rw [heq]
      exact cm1FatWedge_ray_closedBall_sub hR₂_pos hw hexp_w_ge hexp_w_lt.le (mem_closedBall_self (by positivity))
    exact cm1_corII31_glue_wedges ctx hR₂_pos hw hsp0 (hφ_spec hbw.1 hbw.2) hw1 ⟨hw_in_Kw, hball_sub hw2⟩

private theorem cm1_corII31_curv_sharp
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ_g : ℂ → barrierRegularLocus ctx.Q} {u_lo u_hi : ℂ → ℝ}
    {θ_lo_of θ_hi_of : ℝ → ℝ} {R₂ w_ext α ε C_H_pow δ : ℝ} {m k_M : ℕ}
    {φ_of : ℝ → ℂ → barrierRegularLocus ctx.Q}
    (hR₂_pos : 0 < R₂) (hw : 8 < w_ext) (hε : 0 < ε) (hε_le : ε ≤ 1 / 10 ^ 6)
    (hCH_pos : 0 < C_H_pow) (hδ_pos : 0 < δ) (hδ_le_eps : δ ≤ ((ε / 10 ^ 8) ^ 2 * (1 / 2)) / C_H_pow)
    (hkM : 2 ≤ k_M)
    (hφ_spec : ∀ {θ : ℝ},
      α + 2 * Real.pi * ((k_M - 1 : ℕ) : ℝ) < θ →
      θ < α + 2 * Real.pi * (((k_M - 1) + (m + 2) : ℕ) : ℝ) →
      CM1CorII31WedgeProp ctx Ψ_g u_lo u_hi θ_lo_of θ_hi_of R₂ w_ext ε C_H_pow δ φ_of θ)
    {w : ℂ} (hw_mem : w ∈ almostFlatLogRegion ((9 / 10 : ℝ) * R₂) (w_ext * R₂) (α + 2 * Real.pi * (k_M : ℝ)) m) :
    Real.sqrt 2 * surfaceCurvatureScale (regularLocusCartesian ctx.Q)
      (cm1CorII31PsiM ctx Ψ_g φ_of R₂ w) * Real.exp w.re ≤ ε := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hr_lo : (9 / 10 : ℝ) * R₂ < Real.exp w.re := by
    have := Real.exp_lt_exp.mpr hw_mem.1; rwa [Real.exp_log (by positivity)] at this
  have hr_hi : Real.exp w.re < w_ext * R₂ := by
    have := Real.exp_lt_exp.mpr hw_mem.2.1; rwa [Real.exp_log (by positivity)] at this
  have hre_ge : Real.log ((17 / 20 : ℝ) * R₂) ≤ w.re :=
    (Real.log_lt_log (by positivity) (by linarith only [hR₂_pos])).le.trans hw_mem.1.le
  have hΨ_eq : cm1CorII31PsiM ctx Ψ_g φ_of R₂ w = φ_of w.im (Complex.exp w) := by
    unfold cm1CorII31PsiM; exact ite_eq_right (not_lt.mpr hre_ge)
  have hb := cm1_corII31_band_of_mid hkM hw_mem.2.2.1 hw_mem.2.2.2 (by simp : |w.im - w.im| < 1 / 100)
  have hsp := hφ_spec hb.1 hb.2
  set r : ℝ := Real.exp w.re
  set a : ℂ := Complex.exp w
  have ha_eq : a = (r : ℂ) * Complex.exp ((w.im : ℂ) * I) := by
    dsimp only [a, r]; rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  have hball_sub_K : ball a (r / 4) ⊆ cm1FatWedge R₂ w_ext w.im := by
    rw [ha_eq]; exact cm1FatWedge_ball_sub hR₂_pos hr_lo hr_hi
  have hball_sub_U : ball a (r / 4) ⊆ cm1PolarSector (R₂ / 4) (2 * w_ext * R₂) w.im (Real.pi / 3) := by
    intro z hz
    have hsec := cm1FatWedge_thickening_sub_sector hR₂_pos hw
      (self_subset_thickening (spacerRS_pos (by positivity)) _ (hball_sub_K hz))
    exact ⟨by linarith only [hsec.1, hR₂_pos], by nlinarith only [hsec.2.1, hw, hR₂_pos],
      hsec.2.2.1, hsec.2.2.2.trans (by linarith only [hpi])⟩
  have hup := cm1_horizontal_section_smooth_and_grad_of_chartTilt ctx isOpen_ball
    (hsp.1.mono hball_sub_K) (fun z hz => (hsp.2.2.1 z (hball_sub_K hz)).1)
    (fun z hz => (hsp.2.2.1 z (hball_sub_K hz)).2.2.2)
  let u₁ : ℂ → ℝ := fun z => u_lo (cm1SectorLog (θ_lo_of w.im) z)
  let v : ℂ → ℝ := fun z => regularLocusCartesian ctx.Q (φ_of w.im z) 2
  have hslope1 : ∀ z ∈ ball a (r / 4), ‖utsMgGrad u₁ z‖ ≤ 1 / 3 := by
    intro z hz
    have hsm_z := (hsp.2.2.2.1 z (hball_sub_U hz)).1
    have hU_open := cm1_polarSector_isOpen (R₂ / 4) (2 * w_ext * R₂) w.im (Real.pi / 3)
    obtain ⟨ρ_z, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hU_open z (hball_sub_U hz)
    have hcl_sub : closedBall z (ρ_z / 2) ⊆ cm1PolarSector (R₂ / 4) (2 * w_ext * R₂) w.im (Real.pi / 3) :=
      (closedBall_subset_ball (by linarith only [hρ_pos])).trans hρ_sub
    have hdir : ∀ e : ℂ, ‖e‖ = 1 → |fderiv ℝ u₁ z e| ≤ spacerDeltaW := fun e he => by
      have hhd : HasDerivAt (fun t : ℝ => u₁ (z + (t : ℂ) * e)) (fderiv ℝ u₁ z e) (0 : ℝ) := by
        have hlin : HasDerivAt (fun t : ℝ => z + (t : ℂ) * e) e (0 : ℝ) := by
          simpa [one_mul] using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const e).const_add z
        have h0 : z + ((0 : ℝ) : ℂ) * e = z := by simp
        have h1 : HasFDerivAt u₁ (fderiv ℝ u₁ z) z := (hsm_z.differentiableAt (by simp)).hasFDerivAt
        rw [← h0] at h1
        simpa only [Function.comp_def, h0] using h1.comp_hasDerivAt (0 : ℝ) hlin
      have hlim : Tendsto (fun t : ℝ => (u₁ (z + (t : ℂ) * e) - u₁ z) / t) (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ u₁ z e)) :=
        ((hasDerivAt_iff_tendsto_slope.mp hhd).mono_left
          (nhdsWithin_mono (0 : ℝ) (fun _ hx => ne_of_gt hx))).congr fun t => by
            simp [slope_def_field]
      have hev : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), |(u₁ (z + (t : ℂ) * e) - u₁ z) / t| ≤ spacerDeltaW := by
        filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < ρ_z / 2)] with t ht
        have hzt : z + (t : ℂ) * e ∈ closedBall z (ρ_z / 2) := by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg ht.1.le, he, mul_one]; exact ht.2.le
        have hlip := hsp.2.2.2.2.1 z (ρ_z / 2) hcl_sub _ hzt
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, he, mul_one] at hlip
        rw [abs_div, abs_of_pos ht.1, div_le_iff₀ ht.1]; exact hlip
      exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hlim) hev
    have h1 := hdir 1 (by simp)
    have hI := hdir I (by simp)
    have hsq : ‖utsMgGrad u₁ z‖ ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      dsimp only [utsMgGrad]
      have h1' : fderiv ℝ u₁ z 1 ^ 2 ≤ spacerDeltaW ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hI' : fderiv ℝ u₁ z I ^ 2 ≤ spacerDeltaW ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hI 2
      have hdw : spacerDeltaW ^ 2 + spacerDeltaW ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by unfold spacerDeltaW; norm_num
      nlinarith only [h1', hI', hdw]
    exact le_of_sq_le_sq hsq (by norm_num)
  have hslopeV : ∀ z ∈ ball a (r / 4), ‖utsMgGrad v z‖ ≤ 1 / 3 := fun z hz => by
    have hg := (hup z hz).2.2.2.2.1
    have hsq : ‖utsMgGrad v z‖ ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp only [utsMgGrad]
      have hk : spacerKappaPrime ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by unfold spacerKappaPrime; norm_num
      nlinarith only [hg, hk]
    exact le_of_sq_le_sq hsq (by norm_num)
  have hcurv1 : ∀ z ∈ ball a (r / 4), chartCurvatureScale (euclideanGraph u₁) z ≤ ε / (6000 * r) := by
    intro z hz
    have hc := (hsp.2.2.2.1 z (hball_sub_U hz)).2.2
    have ha_norm : ‖a‖ = r := by dsimp [a, r]; exact Complex.norm_exp w
    have hz_norm : (3 / 4 : ℝ) * r < ‖z‖ := by
      have htri := norm_sub_norm_le a z
      rw [mem_ball, dist_eq_norm, norm_sub_rev] at hz
      linarith only [htri, ha_norm, hz]
    refine hc.trans ?_
    exact div_le_div_of_nonneg_left hε.le (by positivity) (by nlinarith only [hz_norm, hr_lo, hR₂_pos])
  have hw₀_le : C_H_pow * (δ * R₂) ≤ (ε / 10 ^ 8) ^ 2 * r := by
    have h1 : C_H_pow * δ ≤ (ε / 10 ^ 8) ^ 2 * (1 / 2) := by
      have := mul_le_mul_of_nonneg_left hδ_le_eps hCH_pos.le
      rwa [mul_div_cancel₀ _ hCH_pos.ne'] at this
    have h2 : C_H_pow * (δ * R₂) ≤ (ε / 10 ^ 8) ^ 2 * (R₂ / 2) := by
      rw [← mul_assoc]; nlinarith only [h1, hR₂_pos]
    nlinarith only [h2, hr_lo, hR₂_pos, sq_nonneg (ε / 10 ^ 8)]
  have hgap_ball : ∀ z ∈ ball a (r / 4), |v z - u₁ z| ≤ C_H_pow * (δ * R₂) := fun z hz => by
    have hbet := hsp.2.2.1 z (hball_sub_K hz)
    have hhg := hsp.2.2.2.2.2 z (hball_sub_K hz)
    rw [abs_of_pos (sub_pos.mpr hbet.2.1)]
    linarith only [hbet.2.2.1, hhg]
  have hcb := cm1_corII31_sheet_curvature_bound (Real.exp_pos w.re) hε (by linarith only [hε_le])
    (mul_nonneg hCH_pos.le (mul_nonneg hδ_pos.le hR₂_pos.le)) hw₀_le
    (fun z hz => (hsp.2.2.2.1 z (hball_sub_U hz)).1) (fun z hz => (hup z hz).2.2.1)
    (fun z hz => (hsp.2.2.2.1 z (hball_sub_U hz)).2.1) (fun z hz => (hup z hz).2.2.2.1)
    hslope1 hslopeV hcurv1 hgap_ball
  rw [(hup a (mem_ball_self (by positivity))).2.2.2.2.2, ← hΨ_eq] at hcb
  exact hcb

private theorem cm1_corII31_multigraph
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ_g : ℂ → barrierRegularLocus ctx.Q} {u_g u_lo u_hi : ℂ → ℝ}
    {θ_lo_of θ_hi_of : ℝ → ℝ} {r₂ R₂ w_ext α τ₁ ε C_H_pow δ : ℝ} {m m₀ k_M : ℕ}
    {φ_of : ℝ → ℂ → barrierRegularLocus ctx.Q}
    (hr₂ : 0 < r₂) (hr2R : 48 * r₂ < R₂) (hw : 8 < w_ext)
    (hτ0 : 0 ≤ τ₁) (hτ1 : τ₁ ≤ 1 / 10 ^ 6) (hε_le : ε ≤ 1 / 10 ^ 6)
    (hkM : 2 ≤ k_M) (hm₀_ge : k_M + m ≤ m₀)
    (mg_g : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r₂ R₂ α m₀ τ₁)
    (hφ_spec : ∀ {θ : ℝ},
      α + 2 * Real.pi * ((k_M - 1 : ℕ) : ℝ) < θ →
      θ < α + 2 * Real.pi * (((k_M - 1) + (m + 2) : ℕ) : ℝ) →
      CM1CorII31WedgeProp ctx Ψ_g u_lo u_hi θ_lo_of θ_hi_of R₂ w_ext ε C_H_pow δ φ_of θ)
    (hmatch_inner : ∀ w ∈ almostFlatLogRegion r₂ R₂ (α + 2 * Real.pi * (k_M : ℝ)) m,
      cm1CorII31PsiM ctx Ψ_g φ_of R₂ w = Ψ_g w ∧ cm1CorII31UM ctx Ψ_g φ_of R₂ w = u_g w)
    (hgerm_outer : ∀ w₀ ∈ almostFlatLogRegion r₂ (w_ext * R₂) (α + 2 * Real.pi * (k_M : ℝ)) m,
      Real.log ((17 / 20 : ℝ) * R₂) ≤ w₀.re →
      cm1CorII31PsiM ctx Ψ_g φ_of R₂ =ᶠ[𝓝 w₀] (fun w => φ_of w₀.im (Complex.exp w)) ∧
      ball (Complex.exp w₀) (R₂ / 40) ⊆ cm1FatWedge R₂ w_ext w₀.im)
    (hcurv_sharp : ∀ w ∈ almostFlatLogRegion ((9 / 10 : ℝ) * R₂) (w_ext * R₂) (α + 2 * Real.pi * (k_M : ℝ)) m,
      Real.sqrt 2 * surfaceCurvatureScale (regularLocusCartesian ctx.Q)
        (cm1CorII31PsiM ctx Ψ_g φ_of R₂ w) * Real.exp w.re ≤ ε) :
    AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ))
      (cm1CorII31PsiM ctx Ψ_g φ_of R₂) (cm1CorII31UM ctx Ψ_g φ_of R₂)
      r₂ (w_ext * R₂) (α + 2 * Real.pi * (k_M : ℝ)) m spacerKappaPrime := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hR₂_pos : 0 < R₂ := by linarith only [hr₂, hr2R]
  let α_M : ℝ := α + 2 * Real.pi * (k_M : ℝ)
  have hsub_g : ∀ w ∈ almostFlatLogRegion r₂ R₂ α_M m, w ∈ almostFlatLogRegion r₂ R₂ α m₀ := fun w hw => by
    have h1 : (0 : ℝ) ≤ (k_M : ℝ) := Nat.cast_nonneg k_M
    have h2 : (k_M : ℝ) + (m : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀_ge
    exact ⟨hw.1, hw.2.1, by nlinarith only [hw.2.2.1, h1, hpi], by nlinarith only [hw.2.2.2, h2, hpi]⟩
  have hcont_at : ∀ w₀ ∈ almostFlatLogRegion r₂ (w_ext * R₂) α_M m,
      ContinuousAt (cm1CorII31PsiM ctx Ψ_g φ_of R₂) w₀ ∧
      ContDiffAt ℝ ∞ (cm1CorII31UM ctx Ψ_g φ_of R₂) w₀ ∧
      coordinateMeanCurvature (logarithmicGraph (cm1CorII31UM ctx Ψ_g φ_of R₂)) w₀ = 0 ∧
      fderiv ℝ (cm1CorII31UM ctx Ψ_g φ_of R₂) w₀ 1 ^ 2 +
        fderiv ℝ (cm1CorII31UM ctx Ψ_g φ_of R₂) w₀ I ^ 2 ≤ spacerKappaPrime ^ 2 * Real.exp (2 * w₀.re) := by
    intro w₀ hw₀
    by_cases hinner : w₀.re < Real.log R₂
    · have hw₀_in : w₀ ∈ almostFlatLogRegion r₂ R₂ α_M m := ⟨hw₀.1, hinner, hw₀.2.2.1, hw₀.2.2.2⟩
      have hopen_in := isOpen_almostFlatLogRegion r₂ R₂ α_M m
      have hΨ_ev : cm1CorII31PsiM ctx Ψ_g φ_of R₂ =ᶠ[𝓝 w₀] Ψ_g := by
        filter_upwards [hopen_in.mem_nhds hw₀_in] with w hw; exact (hmatch_inner w hw).1
      have hu_ev : cm1CorII31UM ctx Ψ_g φ_of R₂ =ᶠ[𝓝 w₀] u_g := by
        filter_upwards [hopen_in.mem_nhds hw₀_in] with w hw; exact (hmatch_inner w hw).2
      have hlg_ev : logarithmicGraph (cm1CorII31UM ctx Ψ_g φ_of R₂) =ᶠ[𝓝 w₀] logarithmicGraph u_g :=
        hu_ev.mono fun w hw => by ext j; fin_cases j <;> simp [logarithmicGraph, hw]
      have hτ_le : τ₁ ^ 2 ≤ spacerKappaPrime ^ 2 := by
        have hk : (1 / 10 ^ 6 : ℝ) ≤ spacerKappaPrime := by unfold spacerKappaPrime; norm_num
        nlinarith only [hτ0, hτ1, hk]
      refine ⟨(mg_g.continuous.continuousAt ((isOpen_almostFlatLogRegion _ _ _ _).mem_nhds (hsub_g w₀ hw₀_in))).congr hΨ_ev.symm,
        (mg_g.smooth w₀ (hsub_g w₀ hw₀_in)).congr_of_eventuallyEq hu_ev,
        by rw [coordinateMeanCurvature_congr hlg_ev]; exact mg_g.minimal w₀ (hsub_g w₀ hw₀_in),
        by rw [hu_ev.fderiv_eq]; exact (mg_g.gradient w₀ (hsub_g w₀ hw₀_in)).trans
            (mul_le_mul_of_nonneg_right hτ_le (Real.exp_pos _).le)⟩
    · push Not at hinner
      have hre0 : Real.log ((17 / 20 : ℝ) * R₂) ≤ w₀.re :=
        (Real.log_lt_log (by positivity) (by linarith only [hR₂_pos])).le.trans hinner
      obtain ⟨hΨ_ev, hball_sub⟩ := hgerm_outer w₀ hw₀ hre0
      have hb0 := cm1_corII31_band_of_mid hkM hw₀.2.2.1 hw₀.2.2.2 (by simp : |w₀.im - w₀.im| < 1 / 100)
      have hsp0 := hφ_spec hb0.1 hb0.2
      have hup := cm1_horizontal_section_smooth_and_grad_of_chartTilt ctx isOpen_ball
        (hsp0.1.mono hball_sub) (fun z hz => (hsp0.2.2.1 z (hball_sub hz)).1)
        (fun z hz => (hsp0.2.2.1 z (hball_sub hz)).2.2.2)
      let v : ℂ → ℝ := fun z => regularLocusCartesian ctx.Q (φ_of w₀.im z) 2
      have hup0 := hup (Complex.exp w₀) (mem_ball_self (by positivity))
      have hu_ev : cm1CorII31UM ctx Ψ_g φ_of R₂ =ᶠ[𝓝 w₀] (fun w => v (Complex.exp w)) :=
        hΨ_ev.mono fun w hw => by unfold cm1CorII31UM; dsimp only [v]; rw [hw]
      have hexp_sm : ContDiffAt ℝ ∞ Complex.exp w₀ := Complex.contDiff_exp.contDiffAt
      have hu_sm : ContDiffAt ℝ ∞ (cm1CorII31UM ctx Ψ_g φ_of R₂) w₀ :=
        (hup0.2.2.1.comp w₀ hexp_sm).congr_of_eventuallyEq hu_ev
      have hlg_ev : logarithmicGraph (cm1CorII31UM ctx Ψ_g φ_of R₂) =ᶠ[𝓝 w₀] (euclideanGraph v ∘ Complex.exp) :=
        hu_ev.mono fun w hw => by ext j; fin_cases j <;> simp [logarithmicGraph, euclideanGraph, hw]
      have hmin : coordinateMeanCurvature (logarithmicGraph (cm1CorII31UM ctx Ψ_g φ_of R₂)) w₀ = 0 := by
        rw [coordinateMeanCurvature_congr hlg_ev]
        exact minimal_surface_reparametrization ((euclideanGraph_contDiffAt hup0.2.2.1).of_le (by norm_num))
          (hexp_sm.of_le (by norm_num))
          ((euclideanGraph_zero_mean_curvature_iff (hup0.2.2.1.of_le (by norm_num))).mpr hup0.2.2.2.1)
      have hgrad : fderiv ℝ (cm1CorII31UM ctx Ψ_g φ_of R₂) w₀ 1 ^ 2 +
          fderiv ℝ (cm1CorII31UM ctx Ψ_g φ_of R₂) w₀ I ^ 2 ≤ spacerKappaPrime ^ 2 * Real.exp (2 * w₀.re) := by
        rw [hu_ev.fderiv_eq]
        have hexp_has := (Complex.hasDerivAt_exp w₀).hasFDerivAt.restrictScalars ℝ
        have hfd : fderiv ℝ (v ∘ Complex.exp) w₀ =
            (fderiv ℝ v (Complex.exp w₀)).comp (fderiv ℝ Complex.exp w₀) :=
          ((hup0.2.2.1.differentiableAt (by simp)).hasFDerivAt.comp w₀
            hexp_has.differentiableAt.hasFDerivAt).fderiv
        have hexp_d : ∀ d : ℂ, fderiv ℝ Complex.exp w₀ d = d * Complex.exp w₀ := fun d => by
          rw [hexp_has.fderiv]; simp [smul_eq_mul]
        have h1 : fderiv ℝ (v ∘ Complex.exp) w₀ 1 =
            (Complex.exp w₀).re * fderiv ℝ v (Complex.exp w₀) 1 +
            (Complex.exp w₀).im * fderiv ℝ v (Complex.exp w₀) I := by
          have hexp_dec : (1 : ℂ) * Complex.exp w₀ =
              (Complex.exp w₀).re • (1 : ℂ) + (Complex.exp w₀).im • I := by
            rw [one_mul]; apply Complex.ext <;> simp
          rw [hfd, ContinuousLinearMap.comp_apply, hexp_d, hexp_dec,
            map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hI : fderiv ℝ (v ∘ Complex.exp) w₀ I =
            (-(Complex.exp w₀).im) * fderiv ℝ v (Complex.exp w₀) 1 +
            (Complex.exp w₀).re * fderiv ℝ v (Complex.exp w₀) I := by
          rw [hfd, ContinuousLinearMap.comp_apply, hexp_d,
            show I * Complex.exp w₀ = (-(Complex.exp w₀).im) • (1 : ℂ) + (Complex.exp w₀).re • I by
              apply Complex.ext <;> simp,
            map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hnorm_sq : (Complex.exp w₀).re ^ 2 + (Complex.exp w₀).im ^ 2 = Real.exp (2 * w₀.re) := by
          have h := Complex.normSq_eq_norm_sq (Complex.exp w₀)
          rw [Complex.normSq_apply, Complex.norm_exp, ← Real.exp_nat_mul] at h
          simpa [sq] using h
        change fderiv ℝ (v ∘ Complex.exp) w₀ 1 ^ 2 + fderiv ℝ (v ∘ Complex.exp) w₀ I ^ 2 ≤ _
        rw [h1, hI]
        have hid : ((Complex.exp w₀).re * fderiv ℝ v (Complex.exp w₀) 1 +
            (Complex.exp w₀).im * fderiv ℝ v (Complex.exp w₀) I) ^ 2 +
            (-(Complex.exp w₀).im * fderiv ℝ v (Complex.exp w₀) 1 +
            (Complex.exp w₀).re * fderiv ℝ v (Complex.exp w₀) I) ^ 2 =
            (fderiv ℝ v (Complex.exp w₀) 1 ^ 2 + fderiv ℝ v (Complex.exp w₀) I ^ 2) *
            ((Complex.exp w₀).re ^ 2 + (Complex.exp w₀).im ^ 2) := by ring
        rw [hid, hnorm_sq]
        exact mul_le_mul_of_nonneg_right hup0.2.2.2.2.1 (Real.exp_pos _).le
      have hΨ_cont : ContinuousAt (cm1CorII31PsiM ctx Ψ_g φ_of R₂) w₀ :=
        (((hsp0.1.mono hball_sub).continuousAt (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))).comp
          Complex.continuous_exp.continuousAt).congr hΨ_ev.symm
      exact ⟨hΨ_cont, hu_sm, hmin, hgrad⟩
  refine
    { orthogonal := fun _ _ => rfl
      continuous := fun w hw => (hcont_at w hw).1.continuousWithinAt
      graph := fun w hw_m => by
        change regularLocusCartesian ctx.Q (cm1CorII31PsiM ctx Ψ_g φ_of R₂ w) =
          logarithmicGraph (cm1CorII31UM ctx Ψ_g φ_of R₂) w
        by_cases hlt : w.re < Real.log ((17 / 20 : ℝ) * R₂)
        · have hw_in : w ∈ almostFlatLogRegion r₂ R₂ α_M m :=
            ⟨hw_m.1, hlt.trans (Real.log_lt_log (by positivity) (by linarith only [hR₂_pos])), hw_m.2.2.1, hw_m.2.2.2⟩
          rw [(hmatch_inner w hw_in).1]
          have hgr : regularLocusCartesian ctx.Q (Ψ_g w) = logarithmicGraph u_g w := by
            simpa using mg_g.graph w (hsub_g w hw_in)
          rw [hgr]
          ext j; fin_cases j <;> simp [logarithmicGraph, (hmatch_inner w hw_in).2]
        · push Not at hlt
          have hb := cm1_corII31_band_of_mid hkM hw_m.2.2.1 hw_m.2.2.2 (by simp : |w.im - w.im| < 1 / 100)
          have hsp := hφ_spec hb.1 hb.2
          have hexp_ge : (17 / 20 : ℝ) * R₂ ≤ Real.exp w.re := by
            have := Real.exp_le_exp.mpr hlt; rwa [Real.exp_log (by positivity)] at this
          have hexp_lt : Real.exp w.re < w_ext * R₂ := by
            have := Real.exp_lt_exp.mpr hw_m.2.1; rwa [Real.exp_log (by positivity)] at this
          have hexp_K : Complex.exp w ∈ cm1FatWedge R₂ w_ext w.im := by
            have heq : Complex.exp w = ((Real.exp w.re : ℝ) : ℂ) * Complex.exp ((w.im : ℂ) * I) := by
              rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
            rw [heq]
            exact cm1FatWedge_ray_closedBall_sub hR₂_pos hw hexp_ge hexp_lt.le (mem_closedBall_self (by positivity))
          have hΨ_eq : cm1CorII31PsiM ctx Ψ_g φ_of R₂ w = φ_of w.im (Complex.exp w) := by
            unfold cm1CorII31PsiM; exact ite_eq_right (not_lt.mpr hlt)
          have hpr := (hsp.2.2.1 (Complex.exp w) hexp_K).1
          rw [← hΨ_eq] at hpr
          ext j; fin_cases j
          · simpa [spatialGraphProjection, logarithmicGraph] using congrArg Complex.re hpr
          · simpa [spatialGraphProjection, logarithmicGraph] using congrArg Complex.im hpr
          · rfl
      smooth := fun w hw => (hcont_at w hw).2.1
      minimal := fun w hw => (hcont_at w hw).2.2.1
      gradient := fun w hw => (hcont_at w hw).2.2.2
      curvature := fun w hw => by
        have hk : (1 / 10 ^ 6 : ℝ) ≤ spacerKappaPrime := by unfold spacerKappaPrime; norm_num
        by_cases hlt : w.re < Real.log R₂
        · have hw_in : w ∈ almostFlatLogRegion r₂ R₂ α_M m := ⟨hw.1, hlt, hw.2.2.1, hw.2.2.2⟩
          rw [(hmatch_inner w hw_in).1]
          exact (mg_g.curvature w (hsub_g w hw_in)).trans (by linarith only [hτ1, hk])
        · push Not at hlt
          have hw_out : w ∈ almostFlatLogRegion ((9 / 10 : ℝ) * R₂) (w_ext * R₂) α_M m :=
            ⟨(Real.log_lt_log (by positivity) (by linarith only [hR₂_pos])).trans_le hlt,
             hw.2.1, hw.2.2.1, hw.2.2.2⟩
          exact (hcurv_sharp w hw_out).trans (by linarith only [hε_le, hk]) }

private theorem cm1_corII31_gap_and_height
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ_g : ℂ → barrierRegularLocus ctx.Q} {u_g u_lo u_hi : ℂ → ℝ}
    {θ_lo_of θ_hi_of : ℝ → ℝ} {r₂ R₂ w_ext α τ₁ ε C_H_pow δ : ℝ} {m m₀ k_M : ℕ}
    {φ_of : ℝ → ℂ → barrierRegularLocus ctx.Q}
    (hr₂ : 0 < r₂) (hr2R : 48 * r₂ < R₂) (hw : 8 < w_ext)
    (hτ1 : τ₁ ≤ 1 / 10 ^ 6) (hε : 0 < ε) (hε_le : ε ≤ 1 / 10 ^ 6)
    (hCH_pos : 0 < C_H_pow) (hδ_le_eps : δ ≤ ((ε / 10 ^ 8) ^ 2 * (1 / 2)) / C_H_pow)
    (hkM : 2 ≤ k_M) (hm₀_1 : 1 ≤ m₀) (hm₀_ge : k_M + m ≤ m₀)
    (mg_g : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r₂ R₂ α m₀ τ₁)
    (hord : ∀ w ∈ almostFlatLogRegion r₂ R₂ α m₀,
      w + logarithmicGraphStep ∈ almostFlatLogRegion r₂ R₂ α m₀ →
      u_g w < u_g (w + logarithmicGraphStep))
    (hheight : ∀ w ∈ almostFlatLogRegion r₂ R₂ α m₀, |u_g w| ≤ r₂ / 2 + τ₁ * Real.exp w.re)
    (hgap_all : ∀ t θ₀, r₂ < t → t < R₂ → α < θ₀ → θ₀ < α + 2 * Real.pi →
      u_g ((Real.log t : ℂ) + ((θ₀ + 2 * Real.pi * ((m₀ - 1 : ℕ) : ℝ) : ℝ) : ℂ) * I) -
        u_g ((Real.log t : ℂ) + (θ₀ : ℂ) * I) ≤ (1 / 6400 : ℝ) * t)
    (hθlo_per : ∀ θ : ℝ, θ_lo_of (θ + 2 * Real.pi) = θ_lo_of θ)
    (hθhi_per : ∀ θ : ℝ, θ_hi_of (θ + 2 * Real.pi) = θ_hi_of θ)
    (hφ_spec : ∀ {θ : ℝ},
      α + 2 * Real.pi * ((k_M - 1 : ℕ) : ℝ) < θ →
      θ < α + 2 * Real.pi * (((k_M - 1) + (m + 2) : ℕ) : ℝ) →
      CM1CorII31WedgeProp ctx Ψ_g u_lo u_hi θ_lo_of θ_hi_of R₂ w_ext ε C_H_pow δ φ_of θ)
    (hmatch_inner : ∀ w ∈ almostFlatLogRegion r₂ R₂ (α + 2 * Real.pi * (k_M : ℝ)) m,
      cm1CorII31PsiM ctx Ψ_g φ_of R₂ w = Ψ_g w ∧ cm1CorII31UM ctx Ψ_g φ_of R₂ w = u_g w)
    (hmg_M : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ))
      (cm1CorII31PsiM ctx Ψ_g φ_of R₂) (cm1CorII31UM ctx Ψ_g φ_of R₂)
      r₂ (w_ext * R₂) (α + 2 * Real.pi * (k_M : ℝ)) m spacerKappaPrime) :
    (∀ w ∈ almostFlatLogRegion r₂ (w_ext * R₂) (α + 2 * Real.pi * (k_M : ℝ)) m,
      w + logarithmicGraphStep ∈ almostFlatLogRegion r₂ (w_ext * R₂) (α + 2 * Real.pi * (k_M : ℝ)) m →
      |cm1CorII31UM ctx Ψ_g φ_of R₂ (w + logarithmicGraphStep) -
        cm1CorII31UM ctx Ψ_g φ_of R₂ w| ≤ (1 / 6400 : ℝ) * Real.exp w.re) ∧
    (∀ w ∈ almostFlatLogRegion r₂ (w_ext * R₂) (α + 2 * Real.pi * (k_M : ℝ)) m,
      |cm1CorII31UM ctx Ψ_g φ_of R₂ w| ≤ r₂ / 2 + spacerKappaPrime * Real.exp w.re) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hR₂_pos : 0 < R₂ := by linarith only [hr₂, hr2R]
  let α_M : ℝ := α + 2 * Real.pi * (k_M : ℝ)
  have hsub_g : ∀ w ∈ almostFlatLogRegion r₂ R₂ α_M m, w ∈ almostFlatLogRegion r₂ R₂ α m₀ := fun w hw => by
    have h1 : (0 : ℝ) ≤ (k_M : ℝ) := Nat.cast_nonneg k_M
    have h2 : (k_M : ℝ) + (m : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀_ge
    exact ⟨hw.1, hw.2.1, by nlinarith only [hw.2.2.1, h1, hpi], by nlinarith only [hw.2.2.2, h2, hpi]⟩
  constructor
  · intro w hw_m hw1
    by_cases hlt : w.re < Real.log R₂
    · have hw_in : w ∈ almostFlatLogRegion r₂ R₂ α_M m := ⟨hw_m.1, hlt, hw_m.2.2.1, hw_m.2.2.2⟩
      have hw1_in : w + logarithmicGraphStep ∈ almostFlatLogRegion r₂ R₂ α_M m :=
        ⟨hw1.1, by simpa [logarithmicGraphStep] using hlt, hw1.2.2.1, hw1.2.2.2⟩
      rw [(hmatch_inner w hw_in).2, (hmatch_inner _ hw1_in).2]
      have hpos : 0 < u_g (w + logarithmicGraphStep) - u_g w :=
        sub_pos.mpr (hord w (hsub_g w hw_in) (hsub_g _ hw1_in))
      rw [abs_of_pos hpos]
      have hr_lo : r₂ < Real.exp w.re := by
        have := Real.exp_lt_exp.mpr hw_m.1; rwa [Real.exp_log hr₂] at this
      have hr_hi : Real.exp w.re < R₂ := by
        have := Real.exp_lt_exp.mpr hlt; rwa [Real.exp_log hR₂_pos] at this
      have hw_eq : w = (Real.log (Real.exp w.re) : ℂ) + (w.im : ℂ) * I := by
        rw [Real.log_exp]; apply Complex.ext <;> simp
      have hw1_eq : w + logarithmicGraphStep =
          (Real.log (Real.exp w.re) : ℂ) + ((w.im + 2 * Real.pi : ℝ) : ℂ) * I := by
        rw [Real.log_exp]; unfold logarithmicGraphStep; apply Complex.ext <;> simp
      have hsp_bd := cm1_corII31_span_bound ctx hr₂ hm₀_1 mg_g hord
        (t := Real.exp w.re) (θ_a := w.im) (θ_b := w.im + 2 * Real.pi)
        hr_lo hr_hi (hsub_g w hw_in).2.2.1 (by linarith only [hpi])
        (by simpa [logarithmicGraphStep] using (hsub_g _ hw1_in).2.2.2)
        (by rw [show ((w.im + 2 * Real.pi : ℝ) : ℂ) * I = (w.im : ℂ) * I + 2 * Real.pi * I by push_cast; ring,
              Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one])
        (fun θ_0 h1 h2 => hgap_all (Real.exp w.re) θ_0 hr_lo hr_hi h1 h2)
      rwa [← hw1_eq, ← hw_eq] at hsp_bd
    · push Not at hlt
      have hre_ge : Real.log ((17 / 20 : ℝ) * R₂) ≤ w.re :=
        (Real.log_lt_log (by positivity) (by linarith only [hR₂_pos])).le.trans hlt
      have hre1_ge : Real.log ((17 / 20 : ℝ) * R₂) ≤ (w + logarithmicGraphStep).re := by
        simpa [logarithmicGraphStep] using hre_ge
      have him1 : (w + logarithmicGraphStep).im = w.im + 2 * Real.pi := by simp [logarithmicGraphStep]
      have hexp1 : Complex.exp (w + logarithmicGraphStep) = Complex.exp w := by
        unfold logarithmicGraphStep; rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      have hb0 := cm1_corII31_band_of_mid hkM hw_m.2.2.1 hw_m.2.2.2 (by simp : |w.im - w.im| < 1 / 100)
      have hb1 := cm1_corII31_band_of_mid hkM hw1.2.2.1 hw1.2.2.2 (by simp : |(w + logarithmicGraphStep).im - (w + logarithmicGraphStep).im| < 1 / 100)
      have hsp0 := hφ_spec hb0.1 hb0.2
      have hsp1 := hφ_spec hb1.1 hb1.2
      have hexp_ge : (17 / 20 : ℝ) * R₂ ≤ Real.exp w.re := by
        have := Real.exp_le_exp.mpr hre_ge; rwa [Real.exp_log (by positivity)] at this
      have hexp_lt : Real.exp w.re < w_ext * R₂ := by
        have := Real.exp_lt_exp.mpr hw_m.2.1; rwa [Real.exp_log (by positivity)] at this
      have hexp_K0 : Complex.exp w ∈ cm1FatWedge R₂ w_ext w.im := by
        have heq : Complex.exp w = ((Real.exp w.re : ℝ) : ℂ) * Complex.exp ((w.im : ℂ) * I) := by
          rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
        rw [heq]
        exact cm1FatWedge_ray_closedBall_sub hR₂_pos hw hexp_ge hexp_lt.le (mem_closedBall_self (by positivity))
      have hexp_K1 : Complex.exp (w + logarithmicGraphStep) ∈ cm1FatWedge R₂ w_ext (w + logarithmicGraphStep).im := by
        rw [hexp1, him1]
        have heq : Complex.exp w = ((Real.exp w.re : ℝ) : ℂ) * Complex.exp (((w.im + 2 * Real.pi : ℝ) : ℂ) * I) := by
          rw [show ((w.im + 2 * Real.pi : ℝ) : ℂ) * I = (w.im : ℂ) * I + 2 * Real.pi * I by push_cast; ring,
            Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
        rw [heq]
        exact cm1FatWedge_ray_closedBall_sub hR₂_pos hw hexp_ge hexp_lt.le (mem_closedBall_self (by positivity))
      have hbet0 := hsp0.2.2.1 (Complex.exp w) hexp_K0
      have hbet1 := hsp1.2.2.1 (Complex.exp (w + logarithmicGraphStep)) hexp_K1
      have hu0_eq : cm1CorII31UM ctx Ψ_g φ_of R₂ w =
          regularLocusCartesian ctx.Q (φ_of w.im (Complex.exp w)) 2 := by
        unfold cm1CorII31UM cm1CorII31PsiM; rw [ite_eq_right (not_lt.mpr hre_ge)]
      have hu1_eq : cm1CorII31UM ctx Ψ_g φ_of R₂ (w + logarithmicGraphStep) =
          regularLocusCartesian ctx.Q (φ_of (w + logarithmicGraphStep).im (Complex.exp (w + logarithmicGraphStep))) 2 := by
        unfold cm1CorII31UM cm1CorII31PsiM; rw [ite_eq_right (not_lt.mpr hre1_ge)]
      rw [him1, hexp1] at hu1_eq
      rw [him1, hθlo_per, hθhi_per, hexp1] at hbet1
      have hgap0 := hsp0.2.2.2.2.2 (Complex.exp w) hexp_K0
      have habs : |cm1CorII31UM ctx Ψ_g φ_of R₂ (w + logarithmicGraphStep) -
          cm1CorII31UM ctx Ψ_g φ_of R₂ w| ≤ C_H_pow * (δ * R₂) := by
        rw [hu1_eq, hu0_eq]
        exact abs_le.mpr ⟨by linarith only [hbet0.2.2.1, hbet1.2.1, hgap0],
          by linarith only [hbet0.2.1, hbet1.2.2.1, hgap0]⟩
      have hw0_small : C_H_pow * (δ * R₂) ≤ (1 / 6400 : ℝ) * Real.exp w.re := by
        have h1 : C_H_pow * δ ≤ (ε / 10 ^ 8) ^ 2 * (1 / 2) := by
          have := mul_le_mul_of_nonneg_left hδ_le_eps hCH_pos.le
          rwa [mul_div_cancel₀ _ hCH_pos.ne'] at this
        have h2 : (ε / 10 ^ 8) ^ 2 * (1 / 2) ≤ (1 / 6400 : ℝ) * (17 / 20 : ℝ) := by
          nlinarith only [hε, hε_le]
        rw [← mul_assoc]
        nlinarith only [h1, h2, hexp_ge, hR₂_pos]
      exact habs.trans hw0_small
  · intro w hw
    have hk : (1 / 10 ^ 6 : ℝ) ≤ spacerKappaPrime := by unfold spacerKappaPrime; norm_num
    by_cases hlt : w.re < Real.log R₂
    · have hw_in : w ∈ almostFlatLogRegion r₂ R₂ α_M m := ⟨hw.1, hlt, hw.2.2.1, hw.2.2.2⟩
      rw [(hmatch_inner w hw_in).2]
      have hh := hheight w (hsub_g w hw_in)
      nlinarith only [hh, hτ1, hk, Real.exp_pos w.re]
    · push Not at hlt
      set t₀ : ℝ := Real.log ((17 / 20 : ℝ) * R₂)
      have ht₀_le : t₀ ≤ w.re := (Real.log_lt_log (by positivity) (by linarith only [hR₂_pos])).le.trans hlt
      let f : ℝ → ℝ := fun t => cm1CorII31UM ctx Ψ_g φ_of R₂ ((t : ℂ) + (w.im : ℂ) * I)
      have hf_in : ∀ t ∈ Icc t₀ w.re, (t : ℂ) + (w.im : ℂ) * I ∈ almostFlatLogRegion r₂ (w_ext * R₂) α_M m :=
        fun t ht => ⟨by simpa [t₀] using (Real.log_lt_log hr₂ (by linarith only [hr₂, hr2R])).trans_le ht.1,
          by simpa using ht.2.trans_lt hw.2.1, by simpa using hw.2.2.1, by simpa using hw.2.2.2⟩
      have hf_d : ∀ t ∈ Icc t₀ w.re,
          HasDerivAt f (fderiv ℝ (cm1CorII31UM ctx Ψ_g φ_of R₂) ((t : ℂ) + (w.im : ℂ) * I) 1) t := fun t ht => by
        have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) + (w.im : ℂ) * I) 1 t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((w.im : ℂ) * I)
        simpa only [f, Function.comp_def] using
          ((hmg_M.smooth _ (hf_in t ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hlin
      have hbd : ∀ t ∈ Icc t₀ w.re,
          |fderiv ℝ (cm1CorII31UM ctx Ψ_g φ_of R₂) ((t : ℂ) + (w.im : ℂ) * I) 1| ≤
          spacerKappaPrime * Real.exp t := fun t ht => by
        have hgr := hmg_M.gradient _ (hf_in t ht)
        rw [show ((t : ℂ) + (w.im : ℂ) * I).re = t by simp,
          show 2 * t = t + t by ring, Real.exp_add] at hgr
        exact abs_le_of_sq_le_sq
          (by nlinarith only [hgr, sq_nonneg (fderiv ℝ (cm1CorII31UM ctx Ψ_g φ_of R₂) ((t : ℂ) + (w.im : ℂ) * I) I)])
          (mul_nonneg (by linarith only [hk]) (Real.exp_pos t).le)
      have hdiff_le : |f w.re - f t₀| ≤ spacerKappaPrime * (Real.exp w.re - Real.exp t₀) := by
        have h1 : (fun t => spacerKappaPrime * Real.exp t - f t) t₀ ≤
            (fun t => spacerKappaPrime * Real.exp t - f t) w.re :=
          monotoneOn_of_deriv_nonneg (convex_Icc t₀ w.re)
            (fun t ht => (((Real.hasDerivAt_exp t).const_mul spacerKappaPrime).sub (hf_d t ht)).continuousAt.continuousWithinAt)
            (fun t ht => (((Real.hasDerivAt_exp t).const_mul spacerKappaPrime).sub
              (hf_d t (interior_subset ht))).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              rw [(((Real.hasDerivAt_exp t).const_mul spacerKappaPrime).sub (hf_d t (interior_subset ht))).deriv]
              linarith only [(abs_le.mp (hbd t (interior_subset ht))).2])
            (left_mem_Icc.mpr ht₀_le) (right_mem_Icc.mpr ht₀_le) ht₀_le
        have h2 : (fun t => spacerKappaPrime * Real.exp t + f t) t₀ ≤
            (fun t => spacerKappaPrime * Real.exp t + f t) w.re :=
          monotoneOn_of_deriv_nonneg (convex_Icc t₀ w.re)
            (fun t ht => (((Real.hasDerivAt_exp t).const_mul spacerKappaPrime).add (hf_d t ht)).continuousAt.continuousWithinAt)
            (fun t ht => (((Real.hasDerivAt_exp t).const_mul spacerKappaPrime).add
              (hf_d t (interior_subset ht))).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              rw [(((Real.hasDerivAt_exp t).const_mul spacerKappaPrime).add (hf_d t (interior_subset ht))).deriv]
              linarith only [(abs_le.mp (hbd t (interior_subset ht))).1])
            (left_mem_Icc.mpr ht₀_le) (right_mem_Icc.mpr ht₀_le) ht₀_le
        dsimp only at h1 h2
        exact abs_le.mpr ⟨by linarith only [h2], by linarith only [h1]⟩
      have hft0_in : (t₀ : ℂ) + (w.im : ℂ) * I ∈ almostFlatLogRegion r₂ R₂ α_M m :=
        ⟨by simpa [t₀] using Real.log_lt_log hr₂ (by linarith only [hr₂, hr2R]),
         by simpa [t₀] using Real.log_lt_log (by positivity) (by linarith only [hR₂_pos]),
         by simpa using hw.2.2.1, by simpa using hw.2.2.2⟩
      have hft0_bd : |f t₀| ≤ r₂ / 2 + spacerKappaPrime * Real.exp t₀ := by
        dsimp only [f]; rw [(hmatch_inner _ hft0_in).2]
        have hh := hheight _ (hsub_g _ hft0_in)
        rw [show ((t₀ : ℂ) + (w.im : ℂ) * I).re = t₀ by simp] at hh
        nlinarith only [hh, hτ1, hk, Real.exp_pos t₀]
      have hfw : f w.re = cm1CorII31UM ctx Ψ_g φ_of R₂ w := by
        dsimp only [f]; congr 1; apply Complex.ext <;> simp
      have htri := abs_add_le (f w.re - f t₀) (f t₀)
      rw [sub_add_cancel, hfw] at htri
      rw [hfw] at hdiff_le
      linarith only [htri, hdiff_le, hft0_bd]

/-! ## 5. Main theorem: Node H5 (`CM1CorII31Step`) unconditionally discharged! -/

/-- **Node H5 (`cm1_spacer_corII31_step`)**: Unconditional proof of CM I Corollary II.3.1-R1
(`CM1CorII31Step`) on any immersed F6 Morrey spacer disk `ctx`. -/
theorem cm1_spacer_corII31_step : CM1CorII31Step := by
  intro w_ext ε m hw hm hε hε_le
  obtain ⟨m₁, B_w, Ω₁_cor, _, hBw20, hΩ12, hwall_builder⟩ :=
    cm1_spacer_horizontal_wall_from_band hw hε hε_le
  let Ω₁ : ℝ := 4 * Ω₁_cor
  let Mc : ℕ := Nat.ceil (20 * w_ext) + 4
  let k_M : ℕ := max (B_w + 4) (Mc + 3)
  let m₀ : ℕ := k_M + m + max B_w Mc + 6
  let C_H_pow : ℝ := minimalGraphSeparationHarnackConstant ^
    spacerCorII31HarnackSteps ((3 / 2 : ℝ) * w_ext)
  have hCH_pos : 0 < C_H_pow :=
    pow_pos (lt_of_lt_of_le one_pos sector_harnack_constant_one_le) _
  let δ : ℝ := min (spacerCorII31Delta w_ext)
    (min (1 / 10 ^ 8 : ℝ)
      (min ((1 / 2 : ℝ) * spacerCorII31Delta ((3 / 2 : ℝ) * w_ext))
        (((ε / 10 ^ 8) ^ 2 * (1 / 2)) / C_H_pow)))
  have hδ_pos : 0 < δ := lt_min (spacerCorII31Delta_pos w_ext)
    (lt_min (by positivity)
      (lt_min (mul_pos (by norm_num) (spacerCorII31Delta_pos _)) (div_pos (by positivity) hCH_pos)))
  have hδ_le_w : δ ≤ spacerCorII31Delta w_ext := min_le_left _ _
  have hδ_le_8 : δ ≤ 1 / 10 ^ 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_32 : δ ≤ (1 / 2 : ℝ) * spacerCorII31Delta ((3 / 2 : ℝ) * w_ext) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le_eps : δ ≤ ((ε / 10 ^ 8) ^ 2 * (1 / 2)) / C_H_pow :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨Ω₁, δ, m₀, k_M, by dsimp [Ω₁]; linarith only [hΩ12], hδ_pos, hδ_le_w,
    by dsimp [m₀]; omega, by dsimp [k_M]; omega, by dsimp [m₀, k_M]; omega, ?_⟩
  intro M _ _ _ ctx Ψ_g u_g r₂ r_E R₂ α τ₁ hr₂ hr2E hrER₂ h4ΩrE h4ΩRf ha_slab hτ0 hτ1
    mg_g hord hheight hgap_all hgap_outer hpres hesc
  dsimp only
  have hR₂_pos : 0 < R₂ := by nlinarith only [hr₂, hr2E, h4ΩrE, hΩ12]
  have h48rE : 48 * r_E < R₂ := by dsimp [Ω₁] at h4ΩrE; nlinarith only [h4ΩrE, hΩ12, hr₂, hr2E]
  have h48r2 : 48 * r₂ < R₂ := by linarith only [h48rE, hr2E, hr₂]
  have h48Rf : 48 * w_ext * R₂ < ctx.Rf := by
    have h1 : 48 * (w_ext * R₂) < 4 * Ω₁ * (w_ext * R₂) :=
      mul_lt_mul_of_pos_right (by dsimp [Ω₁]; linarith only [hΩ12]) (mul_pos (by linarith only [hw]) hR₂_pos)
    linarith only [h1, h4ΩRf]
  obtain ⟨Ψ_lo, u_lo, α_lo, k_lo, mg_lo1, mg_lo2, hcurv_lo, hcov_lo, hmatch_lo⟩ :=
    hwall_builder ctx hr₂ hr2E hrER₂ h4ΩrE h4ΩRf ha_slab hτ0 hτ1 (k_band := 1) le_rfl
      (by dsimp [m₀, k_M]; omega) mg_g hord hheight hesc
  obtain ⟨Ψ_hi, u_hi, α_hi, k_hi, mg_hi1, mg_hi2, _, hcov_hi, hmatch_hi⟩ :=
    hwall_builder ctx hr₂ hr2E hrER₂ h4ΩrE h4ΩRf ha_slab hτ0 hτ1 (k_band := m₀ - B_w - 1)
      (by dsimp [m₀, k_M]; omega) (by dsimp [m₀, k_M]; omega) mg_g hord hheight hesc
  let repAng : ℝ → ℝ := fun θ => Complex.arg (Complex.exp ((θ : ℂ) * I))
  have hrep_exp : ∀ θ : ℝ, Complex.exp ((repAng θ : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := fun θ => by
    dsimp only [repAng]
    have h1 := Complex.norm_mul_exp_arg_mul_I (Complex.exp ((θ : ℂ) * I))
    rwa [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul] at h1
  let θ_lo_of : ℝ → ℝ := fun θ => repAng θ + 2 * Real.pi * ((Classical.choose (hcov_lo (repAng θ)) : ℤ) : ℝ)
  let θ_hi_of : ℝ → ℝ := fun θ => repAng θ + 2 * Real.pi * ((Classical.choose (hcov_hi (repAng θ)) : ℤ) : ℝ)
  have hθlo_per : ∀ θ : ℝ, θ_lo_of (θ + 2 * Real.pi) = θ_lo_of θ := fun θ => by
    have he : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
      rw [show ((θ + 2 * Real.pi : ℝ) : ℂ) * I = (θ : ℂ) * I + 2 * Real.pi * I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [θ_lo_of, repAng, he]
  have hθhi_per : ∀ θ : ℝ, θ_hi_of (θ + 2 * Real.pi) = θ_hi_of θ := fun θ => by
    have he : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
      rw [show ((θ + 2 * Real.pi : ℝ) : ℂ) * I = (θ : ℂ) * I + 2 * Real.pi * I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [θ_hi_of, repAng, he]
  have hMc_ge : 20 * w_ext + 3 ≤ (Mc : ℝ) := by
    have h1 : 20 * w_ext ≤ (Nat.ceil (20 * w_ext) : ℝ) := Nat.le_ceil _
    dsimp only [Mc]; push_cast; linarith only [h1]
  have hext_ray : ∀ θ : ℝ,
      α + 2 * Real.pi * ((k_M - 1 : ℕ) : ℝ) < θ →
      θ < α + 2 * Real.pi * (((k_M - 1) + (m + 2) : ℕ) : ℝ) →
      ∃ φ : ℂ → barrierRegularLocus ctx.Q,
        CM1CorII31WedgeProp ctx Ψ_g u_lo u_hi θ_lo_of θ_hi_of R₂ w_ext ε C_H_pow δ (fun _ => φ) θ := by
    intro θ hθ1 hθ2
    have hθlo_e : Complex.exp ((θ_lo_of θ : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
      dsimp only [θ_lo_of]
      rw [show ((repAng θ + 2 * Real.pi * ((Classical.choose (hcov_lo (repAng θ)) : ℤ) : ℝ) : ℝ) : ℂ) * I =
        (repAng θ : ℂ) * I + ((Classical.choose (hcov_lo (repAng θ)) : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hrep_exp]
    have hθhi_e : Complex.exp ((θ_hi_of θ : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
      dsimp only [θ_hi_of]
      rw [show ((repAng θ + 2 * Real.pi * ((Classical.choose (hcov_hi (repAng θ)) : ℤ) : ℝ) : ℝ) : ℂ) * I =
        (repAng θ : ℂ) * I + ((Classical.choose (hcov_hi (repAng θ)) : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hrep_exp]
    exact cm1_spacer_extend_ray_wedge ctx hw hε hε_le hδ_pos hδ_le_8 hδ_le_32 hr₂ hr2E h48rE h48Rf
      ha_slab hτ0 hτ1 hMc_ge (by dsimp [Mc]; omega) (by dsimp [k_M]; omega) (by dsimp [k_M]; omega)
      (by dsimp [m₀]; omega) mg_g hord hheight hgap_all hgap_outer hpres hesc
      mg_lo1 mg_lo2 hcurv_lo hmatch_lo mg_hi1 mg_hi2 hmatch_hi hθ1 hθ2
      (Classical.choose_spec (hcov_lo (repAng θ))) (Classical.choose_spec (hcov_hi (repAng θ)))
      hθlo_e hθhi_e
  let φ_of : ℝ → ℂ → barrierRegularLocus ctx.Q := fun θ =>
    if h : α + 2 * Real.pi * ((k_M - 1 : ℕ) : ℝ) < θ ∧
        θ < α + 2 * Real.pi * (((k_M - 1) + (m + 2) : ℕ) : ℝ)
    then Classical.choose (hext_ray θ h.1 h.2)
    else fun _ => Ψ_g ((Real.log ((17 / 20 : ℝ) * R₂) : ℂ) + ((α + Real.pi : ℝ) : ℂ) * I)
  have hφ_spec : ∀ {θ : ℝ},
      α + 2 * Real.pi * ((k_M - 1 : ℕ) : ℝ) < θ →
      θ < α + 2 * Real.pi * (((k_M - 1) + (m + 2) : ℕ) : ℝ) →
      CM1CorII31WedgeProp ctx Ψ_g u_lo u_hi θ_lo_of θ_hi_of R₂ w_ext ε C_H_pow δ φ_of θ := by
    intro θ h1 h2
    have hdif : φ_of θ = Classical.choose (hext_ray θ h1 h2) := dite_eq_left ⟨h1, h2⟩
    simpa only [CM1CorII31WedgeProp, hdif] using Classical.choose_spec (hext_ray θ h1 h2)
  have hmatch_inner : ∀ w ∈ almostFlatLogRegion r₂ R₂ (α + 2 * Real.pi * (k_M : ℝ)) m,
      cm1CorII31PsiM ctx Ψ_g φ_of R₂ w = Ψ_g w ∧ cm1CorII31UM ctx Ψ_g φ_of R₂ w = u_g w :=
    fun w hw_m => cm1_corII31_match_inner ctx hr₂ h48r2 hw (by dsimp [k_M]; omega)
      (by dsimp [m₀]; omega) mg_g hφ_spec hw_m
  have hgerm_outer : ∀ w₀ ∈ almostFlatLogRegion r₂ (w_ext * R₂) (α + 2 * Real.pi * (k_M : ℝ)) m,
      Real.log ((17 / 20 : ℝ) * R₂) ≤ w₀.re →
      cm1CorII31PsiM ctx Ψ_g φ_of R₂ =ᶠ[𝓝 w₀] (fun w => φ_of w₀.im (Complex.exp w)) ∧
      ball (Complex.exp w₀) (R₂ / 40) ⊆ cm1FatWedge R₂ w_ext w₀.im :=
    fun w₀ hw₀ hre0 => cm1_corII31_germ_outer ctx hr₂ h48r2 hw (by dsimp [k_M]; omega)
      (by dsimp [m₀, k_M]; omega) mg_g hφ_spec hw₀ hre0
  have hcurv_sharp : ∀ w ∈ almostFlatLogRegion ((9 / 10 : ℝ) * R₂) (w_ext * R₂) (α + 2 * Real.pi * (k_M : ℝ)) m,
      Real.sqrt 2 * surfaceCurvatureScale (regularLocusCartesian ctx.Q)
        (cm1CorII31PsiM ctx Ψ_g φ_of R₂ w) * Real.exp w.re ≤ ε :=
    fun w hw_m => cm1_corII31_curv_sharp ctx hR₂_pos hw hε hε_le hCH_pos hδ_pos hδ_le_eps
      (by dsimp [k_M]; omega) hφ_spec hw_m
  have hmg_M := cm1_corII31_multigraph ctx hr₂ h48r2 hw hτ0 hτ1 hε_le (by dsimp [k_M]; omega)
    (by dsimp [m₀]; omega) mg_g hφ_spec hmatch_inner hgerm_outer hcurv_sharp
  obtain ⟨hgap_M, hheight_M⟩ := cm1_corII31_gap_and_height ctx hr₂ h48r2 hw hτ1 hε hε_le
    hCH_pos hδ_le_eps (by dsimp [k_M]; omega) (by dsimp [m₀]; omega) (by dsimp [m₀]; omega)
    mg_g hord hheight hgap_all hθlo_per hθhi_per hφ_spec hmatch_inner hmg_M
  exact ⟨cm1CorII31PsiM ctx Ψ_g φ_of R₂, cm1CorII31UM ctx Ψ_g φ_of R₂,
    hmg_M, hmatch_inner, hgap_M, hheight_M, hcurv_sharp⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_spacer_corII31_step
