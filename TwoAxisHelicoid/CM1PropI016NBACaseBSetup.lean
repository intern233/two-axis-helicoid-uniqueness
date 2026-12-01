import TwoAxisHelicoid.CM1PropI016NBACaseA
import TwoAxisHelicoid.OtherHalfPropII13a

/-!
# CM I Proposition I.0.16 `(NBA)` Case B Setup (Steps 1–5)

Splits the Case B geometric preparation (polar band graph `Φ_q`, inner-ball connecting path
`β_in`, active nodal endpoint `θ_end`, interior nodal path `σ_U`, and `leg4` disjointness) into
its own fast-compiling module, keeping `TwoAxisHelicoid.CM1PropI016NBA` small and well within the AutoDL
probe budget.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Filter Metric Topology InnerProductSpace Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- Helper for `cm1_nodal_avoids_between_sheets_caseB`: no point on the radial segment
`(r_u, θ_end)` of `Σ_g` (`θ_end ∈ {2π, (2N₁ + 10)π}`) can coincide in `ℝ³` with a strictly
between-sheets point `(r, φ, g(r, φ))` with `π ≤ φ ≤ (2N₁ + 9)π`. -/
lemma cm1_nba_caseB_leg4_miss
    {r₀ r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ} (hB : OtherHalfBand r₀ r_out φ_a φ_b u)
    {N₁ : ℕ}
    (hφa : φ_a = Real.pi / 2) (hφb : φ_b = (2 * (N₁ : ℝ) + 10) * Real.pi + Real.pi / 2)
    {r_u r φ θ_end g_val : ℝ} (hru_pos : 0 < r_u) (hr_pos : 0 < r)
    (hr_Icc : r ∈ Icc r₀ r_out) (hφ_lo : Real.pi ≤ φ) (hφ_hi : φ ≤ (2 * (N₁ : ℝ) + 9) * Real.pi)
    (hφ_gt_a : φ_a < φ)
    (hθend_eq : θ_end = 2 * Real.pi ∨ θ_end = (2 * (N₁ : ℝ) + 10) * Real.pi)
    (hY_eq : otherHalfBandMap (r_u, θ_end, u (r_u, θ_end)) = otherHalfBandMap (r, φ, g_val))
    (hg_lo : u (r, φ + 2 * Real.pi) < g_val) (hg_hi : g_val < u (r, φ)) : False := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hN15_cast : ((N₁ + 5 : ℕ) : ℝ) = (N₁ : ℝ) + 5 := by push_cast; ring
  have hπ_eq := congrArg (spatialGraphProjection 0 1) hY_eq
  rw [spatialGraphProjection_otherHalfBandMap, spatialGraphProjection_otherHalfBandMap] at hπ_eq
  have hr_eq : r_u = r := by
    have hnorm := congrArg norm hπ_eq
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hru_pos.le,
      Real.norm_of_nonneg hr_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one] at hnorm
    exact hnorm
  have hexp_eq : Complex.exp ((θ_end : ℂ) * I) = Complex.exp ((φ : ℂ) * I) := by
    rw [hr_eq] at hπ_eq
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne') hπ_eq
  have hcos_end : Real.cos θ_end = 1 := by
    rcases hθend_eq with rfl | rfl
    · exact Real.cos_two_pi
    · have h := Real.cos_nat_mul_two_pi (N₁ + 5)
      have heq : ((N₁ + 5 : ℕ) : ℝ) * (2 * Real.pi) = (2 * (N₁ : ℝ) + 10) * Real.pi := by
        rw [hN15_cast]; ring
      rwa [heq] at h
  have hsin_end : Real.sin θ_end = 0 := by
    rcases hθend_eq with rfl | rfl
    · exact Real.sin_two_pi
    · have h := Real.sin_add_nat_mul_two_pi 0 (N₁ + 5)
      rw [zero_add, Real.sin_zero] at h
      have heq : ((N₁ + 5 : ℕ) : ℝ) * (2 * Real.pi) = (2 * (N₁ : ℝ) + 10) * Real.pi := by
        rw [hN15_cast]; ring
      rwa [heq] at h
  have hexp1 : Complex.exp ((θ_end : ℂ) * I) = 1 := by
    apply Complex.ext
    · simp [Complex.exp_ofReal_mul_I_re, hcos_end]
    · simp [Complex.exp_ofReal_mul_I_im, hsin_end]
  rw [hexp1] at hexp_eq
  obtain ⟨m_z, hm_z⟩ := Complex.exp_eq_one_iff.mp hexp_eq.symm
  have hφ_2pi : φ = (m_z : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hm_z
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.mul_re, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
      mul_one, mul_zero, zero_mul, add_zero, sub_zero] at him
    linarith only [him]
  have hm_ge1 : (1 : ℤ) ≤ m_z := by
    by_contra hlt; push Not at hlt
    have hle0 : (m_z : ℝ) ≤ 0 := by exact_mod_cast Int.le_of_lt_add_one hlt
    nlinarith only [hφ_lo, hφ_2pi, hle0, hpi]
  have hm_le : m_z ≤ (N₁ + 4 : ℕ) := by
    by_contra hgt; push Not at hgt
    have hge5 : ((N₁ + 5 : ℕ) : ℝ) ≤ (m_z : ℝ) := by exact_mod_cast hgt
    rw [hN15_cast] at hge5
    nlinarith only [hφ_hi, hφ_2pi, hge5, hpi]
  lift m_z to ℕ using (by omega : 0 ≤ m_z)
  simp only [Int.cast_natCast] at hφ_2pi
  have hm_lo : 1 ≤ m_z := by exact_mod_cast hm_ge1
  have hm_hi : m_z ≤ N₁ + 4 := by exact_mod_cast hm_le
  have hht_eq : u (r, θ_end) = g_val := by
    have h2 : u (r_u, θ_end) = g_val := congrFun hY_eq 2
    rwa [hr_eq] at h2
  rcases hθend_eq with rfl | rfl
  · have hle_u : u (r, φ) ≤ u (r, 2 * Real.pi) := by
      by_cases hm1 : m_z = 1
      · rw [hφ_2pi, hm1]; simp
      · have hge2 : 1 ≤ m_z - 1 := by omega
        have h1 := hB.u_strictAnti_turns hr_Icc (φ := 2 * Real.pi)
          (by rw [hφa]; linarith only [hpi]) hge2
          (by rw [hφb]
              have hleN : ((m_z - 1 - 1 : ℕ) : ℝ) ≤ (N₁ : ℝ) + 4 := by
                exact_mod_cast (by omega : m_z - 1 - 1 ≤ N₁ + 4)
              nlinarith only [hleN, hpi])
        have heq : 2 * Real.pi + 2 * ((m_z - 1 : ℕ) : ℝ) * Real.pi = φ := by
          rw [hφ_2pi, Nat.cast_sub hm_lo, Nat.cast_one]; ring
        rw [heq] at h1; exact h1.le
    linarith only [hht_eq, hg_hi, hle_u]
  · have hle_u : u (r, (2 * (N₁ : ℝ) + 10) * Real.pi) ≤ u (r, φ + 2 * Real.pi) := by
      by_cases hmt : m_z = N₁ + 4
      · have heq : φ + 2 * Real.pi = (2 * (N₁ : ℝ) + 10) * Real.pi := by
          rw [hφ_2pi, hmt]; push_cast; ring
        rw [heq]
      · have hge1 : 1 ≤ (N₁ + 4) - m_z := by omega
        have h1 := hB.u_strictAnti_turns hr_Icc (φ := φ + 2 * Real.pi)
          (by linarith only [hφ_gt_a, hpi]) hge1
          (by rw [hφb]
              have hsub : ((N₁ + 4 - m_z - 1 : ℕ) : ℝ) = (N₁ : ℝ) + 3 - (m_z : ℝ) := by
                have hadd : N₁ + 4 - m_z - 1 + m_z = N₁ + 3 := by omega
                have hcast : ((N₁ + 4 - m_z - 1 + m_z : ℕ) : ℝ) = ((N₁ + 3 : ℕ) : ℝ) := by
                  exact_mod_cast hadd
                push_cast at hcast; linarith only [hcast]
              have hc : (φ + 2 * Real.pi) + 2 * ((N₁ + 4 - m_z - 1 : ℕ) : ℝ) * Real.pi =
                  (2 * (N₁ : ℝ) + 8) * Real.pi := by rw [hφ_2pi, hsub]; ring
              linarith only [hc, hpi])
        have heq : (φ + 2 * Real.pi) + 2 * ((N₁ + 4 - m_z : ℕ) : ℝ) * Real.pi =
            (2 * (N₁ : ℝ) + 10) * Real.pi := by
          rw [hφ_2pi]
          have hsub : ((N₁ + 4 - m_z : ℕ) : ℝ) = (N₁ : ℝ) + 4 - (m_z : ℝ) := by
            have hadd : N₁ + 4 - m_z + m_z = N₁ + 4 := by omega
            have hcast : ((N₁ + 4 - m_z + m_z : ℕ) : ℝ) = ((N₁ + 4 : ℕ) : ℝ) := by
              exact_mod_cast hadd
            push_cast at hcast; linarith only [hcast]
          rw [hsub]; ring
        rw [heq] at h1; exact h1.le
    linarith only [hht_eq, hg_lo, hle_u]

/-- **Case B Steps 1–5**: builds the polar band `hB`, global between-sheets polar graph `(g, Φ_q)`
containing `q = Φ_q (ρ_q, φ_q)`, inner-ball connecting path `β_in` in `U ∩ B_{r_conn}(0)`,
active endpoint `θ_end ∈ {2π, (2N₁ + 10)π}`, and interior nodal path `σ_U` in `U`. -/
theorem cm1_nba_caseB_setup
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {U : Set M} (hUopen : IsOpen U)
    (hUdisk : ∃ D : closedBall (0 : ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D z).1 ∈ U)
    {Ψ_g : ℂ → M} {u_g : ℂ → ℝ} {r_g_in r_g_out : ℝ} {N₁ : ℕ} {ε_g : ℝ}
    (hN₁ : 1 ≤ N₁) (hrg_pos : 0 < r_g_in) (hε_pos : 0 < ε_g) (hε_le : ε_g ≤ otherHalfEpsS)
    (mg : AlmostFlatMultigraph Y (surfaceCurvatureScale Y)
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r_g_in r_g_out (-Real.pi) (N₁ + 8) ε_g)
    (hΨ_U : ∀ w ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N₁ + 8), Ψ_g w ∈ U)
    (hdec : ∀ w ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N₁ + 8),
      w + logarithmicGraphStep ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N₁ + 8) →
      u_g (w + logarithmicGraphStep) < u_g w)
    {r₀ r_box x_P r_out : ℝ}
    (hr₀_in : r_g_in < r₀)
    (hr_conn_box : otherHalfCs * r₀ < r_box)
    (hx_P : r_box < x_P)
    (hrout : r_out < r_g_out)
    (hcone : ∀ w ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N₁ + 8), |u_g w| ≤ r₀)
    (haway : ∀ m ∈ frontier U, r_out + r₀ ≤ dist (coordinateToEuclidean (Y m)) 0)
    (hLoc :
      let u : ℝ × ℝ → ℝ := fun x => u_g ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)
      OtherHalfLocalHorizGraph Y U r₀ r_out (Real.pi / 2)
        ((2 * (N₁ : ℝ) + 10) * Real.pi + Real.pi / 2) u)
    {q : M}
    (hq_comp :
      let y_t := Ψ_g ((Real.log x_P : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I)
      let y_b := Ψ_g ((Real.log x_P : ℂ) + ((2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) * I)
      let N_x := {m ∈ closure U | Y m 0 = x_P}
      q ∈ connectedComponentIn N_x y_t ∪ connectedComponentIn N_x y_b)
    (hq_rad : ‖spatialGraphProjection 0 1 (Y q)‖ < r_out)
    {k : ℕ} (hk_lo : 1 ≤ k) (hk_hi : k ≤ N₁ + 4)
    (hq_lo : u_g ((Real.log ‖spatialGraphProjection 0 1 (Y q)‖ : ℂ) +
      ((2 * ((k + 1 : ℕ) : ℝ) * Real.pi + Complex.arg (spatialGraphProjection 0 1 (Y q)) : ℝ) : ℂ) * I) < Y q 2)
    (hq_hi : Y q 2 < u_g ((Real.log ‖spatialGraphProjection 0 1 (Y q)‖ : ℂ) +
      ((2 * (k : ℝ) * Real.pi + Complex.arg (spatialGraphProjection 0 1 (Y q)) : ℝ) : ℂ) * I)) :
    let u : ℝ × ℝ → ℝ := fun x => u_g ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)
    let Φ_g : ℝ × ℝ → M := fun x => Ψ_g ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)
    let φ_a : ℝ := Real.pi / 2
    let φ_b : ℝ := (2 * (N₁ : ℝ) + 10) * Real.pi + Real.pi / 2
    let φ_dest : ℝ := (2 * (N₁ : ℝ) + 10) * Real.pi
    let ρ_q : ℝ := ‖spatialGraphProjection 0 1 (Y q)‖
    let α_q : ℝ := Complex.arg (spatialGraphProjection 0 1 (Y q))
    let φ_q : ℝ := 2 * (k : ℝ) * Real.pi + α_q
    let S_strip : Set (ℝ × ℝ) := otherHalfBandStrip r₀ r_out φ_a φ_b
    OtherHalfBand r₀ r_out φ_a φ_b u ∧
    x_P ≤ ρ_q ∧ 0 < Real.cos α_q ∧ 3 * Real.pi / 2 < φ_q ∧
    φ_q < (2 * (N₁ : ℝ) + 8) * Real.pi + Real.pi / 2 ∧
    ∃ (g : ℝ × ℝ → ℝ) (Φ_q : ℝ × ℝ → M)
      (β_in : Path (Φ_g (2 * r₀, φ_dest)) (Φ_q (3 * r₀ / 2, φ_dest)))
      (θ_end : ℝ) (σ_U : Path (Φ_g (x_P, θ_end)) q),
      (∀ x ∈ S_strip, u (x.1, x.2 + 2 * Real.pi) < g x ∧ g x < u x) ∧
      (∀ x ∈ S_strip, Φ_q x ∈ U ∧ Y (Φ_q x) = otherHalfBandMap (x.1, x.2, g x) ∧
        (x.1, x.2, g x) ∈ otherHalfBandCoordSet r₀ r_out φ_a φ_b u) ∧
      ContinuousOn Φ_q S_strip ∧
      (∀ x ∈ S_strip, spatialGraphProjection 0 1 (Y (Φ_q x)) = (x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * I)) ∧
      InjOn Φ_q S_strip ∧
      q = Φ_q (ρ_q, φ_q) ∧
      (∀ t : unitInterval, β_in t ∈ U ∧ dist (coordinateToEuclidean (Y (β_in t))) 0 < otherHalfCs * r₀) ∧
      (θ_end = 2 * Real.pi ∨ θ_end = φ_dest) ∧
      Real.cos θ_end = 1 ∧
      (∀ t : unitInterval, σ_U t ∈ U ∧ x_P - (x_P - r_box) / 2 < Y (σ_U t) 0 ∧
        Y (σ_U t) 0 < x_P + (x_P - r_box) / 2) := by
  classical
  intro u Φ_g φ_a φ_b φ_dest ρ_q α_q φ_q S_strip
  have hpi : 0 < Real.pi := Real.pi_pos
  have hr₀_pos : 0 < r₀ := hrg_pos.trans hr₀_in
  have hCs_gt3 : 3 < otherHalfCs := by
    unfold otherHalfCs
    have hC := universalStableCurvatureConstant_ge_one; linarith only [hC]
  set r_conn : ℝ := otherHalfCs * r₀
  have hr_conn_gt3 : 3 * r₀ < r_conn := by dsimp [r_conn]; nlinarith only [hCs_gt3, hr₀_pos]
  have hr_box_pos : 0 < r_box := by linarith only [hr_conn_gt3, hr_conn_box, hr₀_pos]
  have hxP_pos : 0 < x_P := hr_box_pos.trans hx_P
  have hN1_r : (1 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN₁
  have hN18_cast : ((N₁ + 8 : ℕ) : ℝ) = (N₁ : ℝ) + 8 := by push_cast; ring
  have hN15_cast : ((N₁ + 5 : ℕ) : ℝ) = (N₁ : ℝ) + 5 := by push_cast; ring
  set wq : ℂ := spatialGraphProjection 0 1 (Y q)
  set N_x : Set M := {m ∈ closure U | Y m 0 = x_P}
  have hq_Nx : q ∈ N_x := by
    rcases hq_comp with h | h
    · exact connectedComponentIn_subset N_x _ h
    · exact connectedComponentIn_subset N_x _ h
  have hre_wq : wq.re = x_P := hq_Nx.2
  have hxP_le_ρq : x_P ≤ ρ_q := hre_wq ▸ Complex.re_le_norm wq
  have hρq_pos : 0 < ρ_q := hxP_pos.trans_le hxP_le_ρq
  have hr₀_lt_rout : r₀ < r_out := by linarith only [hr_conn_gt3, hr_conn_box, hx_P, hxP_le_ρq, hq_rad, hr₀_pos]
  have hcos_α : 0 < Real.cos α_q := by
    rw [Complex.cos_arg (norm_pos_iff.mp hρq_pos), hre_wq]; exact div_pos hxP_pos hρq_pos
  have hα_abs : |α_q| < Real.pi / 2 := by
    have hgt := Complex.neg_pi_lt_arg wq
    have hle := Complex.arg_le_pi wq
    rw [abs_lt]; constructor
    · by_contra h'; push Not at h'
      have hc := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -α_q) (by linarith only [h']) (by linarith only [hgt, hpi])
      rw [Real.cos_neg] at hc; linarith only [hc, hcos_α]
    · by_contra h'; push Not at h'
      have hc := Real.cos_nonpos_of_pi_div_two_le_of_le h' (by linarith only [hle, hpi])
      linarith only [hc, hcos_α]
  have hα_lo : -(Real.pi / 2) < α_q := (abs_lt.mp hα_abs).1
  have hα_hi : α_q < Real.pi / 2 := (abs_lt.mp hα_abs).2
  set θ_star : ℝ := (2 * (N₁ : ℝ) + 9) * Real.pi
  have hk_lo_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_lo
  have hk_hi_r : (k : ℝ) ≤ (N₁ : ℝ) + 4 := by exact_mod_cast hk_hi
  have hφq_lo : 3 * Real.pi / 2 < φ_q := by
    dsimp [φ_q] at *; nlinarith only [hk_lo_r, hα_lo, hpi]
  have hφq_hi : φ_q < (2 * (N₁ : ℝ) + 8) * Real.pi + Real.pi / 2 := by
    dsimp [φ_q] at *; nlinarith only [hk_hi_r, hα_hi, hpi]
  have hlog_mem_band : ∀ x ∈ Icc r₀ r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi),
      (Real.log x.1 : ℂ) + (x.2 : ℂ) * I ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N₁ + 8) := by
    intro x hx
    have hx1_pos : 0 < x.1 := hr₀_pos.trans_le hx.1.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      exact Real.log_lt_log hrg_pos (lt_of_lt_of_le hr₀_in hx.1.1)
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      exact Real.log_lt_log hx1_pos (lt_of_le_of_lt hx.1.2 hrout)
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
      dsimp [φ_a] at hx; linarith only [hx.2.1, hpi]
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
      dsimp [φ_b] at hx; rw [hN18_cast]; nlinarith only [hx.2.2, hpi]
  have hB : OtherHalfBand r₀ r_out φ_a φ_b u :=
    { r_in_pos := hr₀_pos
      radii := hr₀_lt_rout
      angles := by dsimp [φ_a, φ_b]; nlinarith only [hN1_r, hpi]
      continuousU := fun x hx => by
        have hcont : ContinuousAt u_g ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I) :=
          (mg.smooth _ (hlog_mem_band x hx)).continuousAt
        have hlog : ContinuousAt (fun p : ℝ × ℝ => (Real.log p.1 : ℂ) + (p.2 : ℂ) * I) x :=
          (Complex.continuous_ofReal.continuousAt.comp
            ((Real.continuousAt_log (hr₀_pos.trans_le hx.1.1).ne').comp continuous_fst.continuousAt)).add
            ((Complex.continuous_ofReal.continuousAt.comp continuous_snd.continuousAt).mul continuousAt_const)
        exact (ContinuousAt.comp (g := u_g)
          (f := fun p : ℝ × ℝ => (Real.log p.1 : ℂ) + (p.2 : ℂ) * I) hcont hlog).continuousWithinAt
      strictSep := fun ρ hρ φ hφ => by
        have hw := hlog_mem_band (ρ, φ) ⟨hρ, ⟨hφ.1, by linarith only [hφ.2, hpi]⟩⟩
        have hw2 := hlog_mem_band (ρ, φ + 2 * Real.pi) ⟨hρ, ⟨by linarith only [hφ.1, hpi], by linarith only [hφ.2]⟩⟩
        have hstep : ((Real.log ρ : ℂ) + (φ : ℂ) * I) + logarithmicGraphStep =
            (Real.log ρ : ℂ) + ((φ + 2 * Real.pi : ℝ) : ℂ) * I := by
          dsimp only [logarithmicGraphStep]; push_cast; ring
        have h := hdec _ hw (by rwa [hstep])
        rwa [hstep] at h }
  have hU_on_V : ∀ x ∈ Ioo r₀ r_out ×ˢ Ioo φ_a (φ_b + 2 * Real.pi),
      ∃ m ∈ U, Y m = otherHalfBandMap (x.1, x.2, u x) ∧
        LocallyInjectiveAt (fun p => spatialGraphProjection 0 1 (Y p)) m := by
    intro x hx
    have hx_cl : x ∈ Icc r₀ r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi) :=
      ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩
    have hw := hlog_mem_band x hx_cl
    have hx1_pos : 0 < x.1 := hr₀_pos.trans hx.1.1
    refine ⟨Φ_g x, hΨ_U _ hw, ?_, (cm1_nba_logGraph_nonvertical_and_locInj regular mg hw).2⟩
    have hgr : Y (Φ_g x) = logarithmicGraph u_g ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I) := by
      simpa [Φ_g] using mg.graph _ hw
    rw [hgr]
    have hexp : Complex.exp ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I) = (x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * I) := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hx1_pos]
    ext j; fin_cases j
    · change (Complex.exp ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)).re = x.1 * Real.cos x.2
      rw [hexp]; simp [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    · change (Complex.exp ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)).im = x.1 * Real.sin x.2
      rw [hexp]; simp [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    · rfl
  have hYq_band : Y q = otherHalfBandMap (ρ_q, φ_q, Y q 2) ∧
      (ρ_q, φ_q, Y q 2) ∈ otherHalfBandCoordSet r₀ r_out φ_a φ_b u := by
    have hcos_eq : Real.cos φ_q = Real.cos α_q := by
      dsimp [φ_q]; rw [add_comm]
      simpa only [mul_comm, mul_assoc, mul_left_comm] using Real.cos_add_nat_mul_two_pi α_q k
    have hsin_eq : Real.sin φ_q = Real.sin α_q := by
      dsimp [φ_q]; rw [add_comm]
      simpa only [mul_comm, mul_assoc, mul_left_comm] using Real.sin_add_nat_mul_two_pi α_q k
    refine ⟨?_, ⟨⟨by linarith only [hr_conn_gt3, hr_conn_box, hx_P, hxP_le_ρq, hr₀_pos], hq_rad⟩,
      ⟨by dsimp [φ_a]; linarith only [hφq_lo, hpi], by dsimp [φ_b]; linarith only [hφq_hi, hpi]⟩, ?_, ?_⟩⟩
    · ext j; fin_cases j
      · change Y q 0 = ρ_q * Real.cos φ_q
        rw [hcos_eq, Complex.cos_arg (norm_pos_iff.mp hρq_pos)]
        change Y q 0 = ρ_q * (Y q 0 / ρ_q); field_simp [hρq_pos.ne']
      · change Y q 1 = ρ_q * Real.sin φ_q
        rw [hsin_eq, Complex.sin_arg]
        change Y q 1 = ρ_q * (Y q 1 / ρ_q); field_simp [hρq_pos.ne']
      · rfl
    · have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      have harg : φ_q + 2 * Real.pi = 2 * ((k + 1 : ℕ) : ℝ) * Real.pi + α_q := by
        dsimp [φ_q]; rw [hcast]; ring
      change u_g ((Real.log ρ_q : ℂ) + ((φ_q + 2 * Real.pi : ℝ) : ℂ) * I) < Y q 2
      rw [harg]; exact hq_lo
    · exact hq_hi
  have hqU : q ∈ U := by
    by_contra hnotU
    have hq_fr : q ∈ frontier U := ⟨hq_Nx.1, by rwa [hUopen.interior_eq]⟩
    have hfr_ge : r_out + r₀ ≤ ‖coordinateToEuclidean (Y q)‖ := by
      simpa [dist_zero_right] using haway q hq_fr
    have hq_coord := hYq_band.2
    have hlo_mem := hlog_mem_band (ρ_q, φ_q + 2 * Real.pi)
      ⟨⟨hq_coord.1.1.le, hq_coord.1.2.le⟩, ⟨by linarith only [hq_coord.2.1.1, hpi], by linarith only [hq_coord.2.1.2]⟩⟩
    have hhi_mem := hlog_mem_band (ρ_q, φ_q)
      ⟨⟨hq_coord.1.1.le, hq_coord.1.2.le⟩, ⟨hq_coord.2.1.1.le, by linarith only [hq_coord.2.1.2, hpi]⟩⟩
    have hlo_bd := abs_le.mp (hcone _ hlo_mem)
    have hhi_bd := abs_le.mp (hcone _ hhi_mem)
    have hq2_abs : |Y q 2| ≤ r₀ := abs_le.mpr ⟨by linarith only [hlo_bd.1, hq_coord.2.2.1],
      by linarith only [hhi_bd.2, hq_coord.2.2.2]⟩
    have hsq : ‖coordinateToEuclidean (Y q)‖ ^ 2 = ρ_q ^ 2 + (Y q 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      have hρsq : ρ_q ^ 2 = (Y q 0) ^ 2 + (Y q 1) ^ 2 := by
        dsimp [ρ_q, wq]; rw [Complex.sq_norm, Complex.normSq_apply]
        simp [spatialGraphProjection, sq]
      change (Y q 0) ^ 2 + (Y q 1) ^ 2 + (Y q 2) ^ 2 = _
      linarith only [hρsq]
    have hq2_sq : (Y q 2) ^ 2 ≤ r₀ ^ 2 := by
      rw [← sq_abs (Y q 2)]; nlinarith only [hq2_abs, abs_nonneg (Y q 2), hr₀_pos]
    have hρ_sq : ρ_q ^ 2 < r_out ^ 2 := by nlinarith only [hq_rad, hρq_pos, hr₀_lt_rout, hr₀_pos]
    nlinarith only [hfr_ge, hsq, hq2_sq, hρ_sq, hr₀_pos, hr₀_lt_rout]
  have hYq_mem_EV : Y q ∈ otherHalfBandSpace r₀ r_out φ_a φ_b u ∩ Y '' U :=
    ⟨⟨(ρ_q, φ_q, Y q 2), hYq_band.2, hYq_band.1.symm⟩, q, hqU, rfl⟩
  obtain ⟨g, hg_cont, hg_bet, hcomp_eq⟩ :=
    otherHalf_propII13a_component_graph embedded hB hU_on_V hLoc (Y q) hYq_mem_EV
  let instNE : Nonempty M := ⟨q⟩
  let Φ_q : ℝ × ℝ → M := fun x => invFun Y (otherHalfBandMap (x.1, x.2, g x))
  have hΦq_spec : ∀ x ∈ S_strip,
      Φ_q x ∈ U ∧ Y (Φ_q x) = otherHalfBandMap (x.1, x.2, g x) ∧
      (x.1, x.2, g x) ∈ otherHalfBandCoordSet r₀ r_out φ_a φ_b u := by
    intro x hx
    have hmem_G : otherHalfBandMap (x.1, x.2, g x) ∈ otherHalfStripGraph r₀ r_out φ_a φ_b g :=
      ⟨x, hx, rfl⟩
    rw [← hcomp_eq] at hmem_G
    have hmem_EV := connectedComponentIn_subset _ _ hmem_G
    obtain ⟨m, hmU, hmY⟩ := hmem_EV.2
    have hEq : Φ_q x = m := embedded.injective ((invFun_eq ⟨m, hmY⟩).trans hmY.symm)
    refine ⟨hEq ▸ hmU, by rw [hEq]; exact hmY, ⟨hx.1, hx.2, hg_bet x hx⟩⟩
  have hΦq_cont : ContinuousOn Φ_q S_strip := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcomp : Continuous (Y ∘ fun x : S_strip => Φ_q x.1) := by
      have hEq : (Y ∘ fun x : S_strip => Φ_q x.1) = fun x : S_strip => otherHalfBandMap (x.1.1, x.1.2, g x.1) := by
        funext x; exact (hΦq_spec x.1 x.2).2.1
      rw [hEq]
      exact otherHalfBandMap_continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).prodMk
            (continuousOn_iff_continuous_domRestrict.mp hg_cont)))
    exact embedded.isEmbedding.continuous_iff.mpr hcomp
  have hΦq_proj : ∀ x ∈ S_strip,
      spatialGraphProjection 0 1 (Y (Φ_q x)) = (x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * I) := fun x hx => by
    rw [(hΦq_spec x hx).2.1, spatialGraphProjection_otherHalfBandMap]
  have hΦq_inj : InjOn Φ_q S_strip := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hYeq : otherHalfBandMap (x₁.1, x₁.2, g x₁) = otherHalfBandMap (x₂.1, x₂.2, g x₂) := by
      rw [← (hΦq_spec x₁ hx₁).2.1, ← (hΦq_spec x₂ hx₂).2.1, hEq]
    have hp := hB.map_injOn (hΦq_spec x₁ hx₁).2.2 (hΦq_spec x₂ hx₂).2.2 hYeq
    exact Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.1) hp) (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hp)
  have hq_strip : (ρ_q, φ_q) ∈ S_strip := ⟨hYq_band.2.1, hYq_band.2.2.1⟩
  have hq_eq_Φq : q = Φ_q (ρ_q, φ_q) := by
    have hYq_G : Y q ∈ otherHalfStripGraph r₀ r_out φ_a φ_b g :=
      hcomp_eq ▸ mem_connectedComponentIn hYq_mem_EV
    obtain ⟨x, hx, hxEq⟩ := hYq_G
    have hmap_eq : otherHalfBandMap (x.1, x.2, g x) = otherHalfBandMap (ρ_q, φ_q, Y q 2) :=
      hxEq.trans hYq_band.1
    have hp := hB.map_injOn (hΦq_spec x hx).2.2 hYq_band.2 hmap_eq
    have hx_eq : x = (ρ_q, φ_q) :=
      Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.1) hp) (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hp)
    apply embedded.injective
    rw [(hΦq_spec (ρ_q, φ_q) hq_strip).2.1, ← hx_eq]
    exact hxEq.symm
  have hG : OtherHalfTwoValuedGraph r₀ θ_star u :=
    cm1_nba_two_valued_graph_of_multigraph hrg_pos hε_pos hε_le mg hdec hr₀_in
      (by linarith only [hr_conn_gt3, hr_conn_box, hx_P, hxP_le_ρq, hq_rad, hrout])
      (by dsimp [θ_star]; nlinarith only [hN1_r, hpi])
      (by dsimp [θ_star]; rw [hN18_cast]; nlinarith only [hpi])
      hcone
  have hSd_in_U : otherHalfTwoValuedImage r₀ θ_star u ⊆ (coordinateToEuclidean ∘ Y) '' U := by
    rintro _ ⟨x, hx, rfl⟩
    have hx1_pos : 0 < x.1 := hr₀_pos.trans_le hx.1.1
    have hw : (Real.log x.1 : ℂ) + (x.2 : ℂ) * I ∈
        almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N₁ + 8) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        exact Real.log_lt_log hrg_pos (lt_of_lt_of_le hr₀_in hx.1.1)
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        exact Real.log_lt_log hx1_pos (by linarith only [hx.1.2, hr_conn_gt3, hr_conn_box, hx_P, hxP_le_ρq, hq_rad, hrout])
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
        dsimp [θ_star] at hx; nlinarith only [hx.2.1, hN1_r, hpi]
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
        dsimp [θ_star] at hx; rw [hN18_cast]; nlinarith only [hx.2.2, hpi]
    refine ⟨Φ_g x, hΨ_U _ hw, ?_⟩
    have hgr : Y (Φ_g x) = logarithmicGraph u_g ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I) := by
      simpa [Φ_g] using mg.graph _ hw
    change coordinateToEuclidean (Y (Φ_g x)) = _
    rw [hgr]; apply congrArg coordinateToEuclidean
    have hexp : Complex.exp ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I) = (x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * I) := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hx1_pos]
    ext j; fin_cases j
    · change (Complex.exp ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)).re = x.1 * Real.cos x.2
      rw [hexp]; simp [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    · change (Complex.exp ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)).im = x.1 * Real.sin x.2
      rw [hexp]; simp [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    · rfl
  let p_a : M := Φ_g (2 * r₀, φ_dest)
  have hpa_band : (2 * r₀, φ_dest) ∈ Icc r₀ r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi) :=
    ⟨⟨by linarith only [hr₀_pos], by linarith only [hr_conn_gt3, hr_conn_box, hx_P, hxP_le_ρq, hq_rad, hr₀_pos]⟩,
     ⟨by dsimp [φ_a, φ_dest]; nlinarith only [hN1_r, hpi], by dsimp [φ_b, φ_dest]; linarith only [hpi]⟩⟩
  have hpa_U : p_a ∈ U := hΨ_U _ (hlog_mem_band _ hpa_band)
  have hpa_Y : Y p_a = otherHalfBandMap (2 * r₀, φ_dest, u (2 * r₀, φ_dest)) := by
    have hw := hlog_mem_band _ hpa_band
    have hgr : Y p_a = logarithmicGraph u_g ((Real.log (2 * r₀) : ℂ) + (φ_dest : ℂ) * I) := by
      simpa [p_a, Φ_g] using mg.graph _ hw
    rw [hgr]
    have hexp : Complex.exp ((Real.log (2 * r₀) : ℂ) + (φ_dest : ℂ) * I) =
        ((2 * r₀ : ℝ) : ℂ) * Complex.exp ((φ_dest : ℂ) * I) := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by positivity)]
    ext j; fin_cases j
    · change (Complex.exp ((Real.log (2 * r₀) : ℂ) + (φ_dest : ℂ) * I)).re = 2 * r₀ * Real.cos φ_dest
      rw [hexp]; simp [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    · change (Complex.exp ((Real.log (2 * r₀) : ℂ) + (φ_dest : ℂ) * I)).im = 2 * r₀ * Real.sin φ_dest
      rw [hexp]; simp [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    · rfl
  have hpa_Sd : coordinateToEuclidean (Y p_a) ∈ otherHalfTwoValuedImage r₀ θ_star u :=
    ⟨(2 * r₀, φ_dest), ⟨⟨by linarith only [hr₀_pos], by linarith only [hr₀_pos]⟩,
      ⟨by dsimp [θ_star, φ_dest]; linarith only [hpi], by dsimp [θ_star, φ_dest]; linarith only [hpi]⟩⟩,
      by rw [hpa_Y]⟩
  have hy_in_strip : (3 * r₀ / 2, φ_dest) ∈ S_strip :=
    ⟨⟨by linarith only [hr₀_pos], by linarith only [hr_conn_gt3, hr_conn_box, hx_P, hxP_le_ρq, hq_rad, hr₀_pos]⟩,
     ⟨by dsimp [φ_a, φ_dest]; nlinarith only [hN1_r, hpi], by dsimp [φ_b, φ_dest]; linarith only [hpi]⟩⟩
  let y_inner : M := Φ_q (3 * r₀ / 2, φ_dest)
  have hy_in_U : y_inner ∈ U := (hΦq_spec _ hy_in_strip).1
  have hy_in_E0 : coordinateToEuclidean (Y y_inner) ∈ otherHalfInnerE0 r₀ θ_star u := by
    refine ⟨Y y_inner, ⟨(3 * r₀ / 2, φ_dest, g (3 * r₀ / 2, φ_dest)),
      ⟨⟨by linarith only [hr₀_pos], by linarith only [hr₀_pos]⟩,
       ⟨by dsimp [θ_star, φ_dest]; linarith only [hpi], by dsimp [θ_star, φ_dest]; linarith only [hpi]⟩,
       hg_bet _ hy_in_strip⟩, (hΦq_spec _ hy_in_strip).2.1.symm⟩, rfl⟩
  obtain ⟨D_U, hDU⟩ := hUdisk
  obtain ⟨β_in, hβ_in⟩ := cm1_nba_inner_ball_connected embedded regular minimal hUopen D_U hDU
    hG (fun m hm => lt_of_lt_of_le (by linarith only [hr_conn_box, hx_P, hxP_le_ρq, hq_rad, hr₀_pos]) (haway m hm))
    hSd_in_U hpa_U hpa_Sd y_inner hy_in_U hy_in_E0
  have hcos_dest : Real.cos φ_dest = 1 := by
    have h := Real.cos_nat_mul_two_pi (N₁ + 5)
    have heq : ((N₁ + 5 : ℕ) : ℝ) * (2 * Real.pi) = φ_dest := by dsimp [φ_dest]; push_cast; ring
    rwa [heq] at h
  have hθend_ex : ∃ θ_end : ℝ,
      (θ_end = 2 * Real.pi ∨ θ_end = φ_dest) ∧ Real.cos θ_end = 1 ∧
      q ∈ connectedComponentIn N_x (Φ_g (x_P, θ_end)) := by
    rcases hq_comp with hqt | hqb
    · exact ⟨2 * Real.pi, Or.inl rfl, Real.cos_two_pi, hqt⟩
    · have hcast : 2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi = φ_dest := by dsimp [φ_dest]; rw [hN15_cast]; ring
      refine ⟨φ_dest, Or.inr rfl, hcos_dest, ?_⟩
      change q ∈ connectedComponentIn N_x (Ψ_g ((Real.log x_P : ℂ) + (φ_dest : ℂ) * I))
      rw [← hcast]; exact hqb
  obtain ⟨θ_end, hθend_eq, hcos_end, hq_c⟩ := hθend_ex
  have hθend_lo : 2 * Real.pi ≤ θ_end := by
    rcases hθend_eq with rfl | rfl
    · exact le_rfl
    · dsimp [φ_dest]; nlinarith only [hN1_r, hpi]
  have hθend_hi : θ_end ≤ φ_dest := by
    rcases hθend_eq with rfl | rfl
    · dsimp [φ_dest]; nlinarith only [hN1_r, hpi]
    · exact le_rfl
  have hyend_band : (x_P, θ_end) ∈ Icc r₀ r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi) :=
    ⟨⟨by linarith only [hr_conn_gt3, hr_conn_box, hx_P, hr₀_pos], (hxP_le_ρq.trans_lt hq_rad).le⟩,
     ⟨by dsimp [φ_a]; linarith only [hθend_lo, hpi], by dsimp [φ_b, φ_dest] at hθend_hi ⊢; linarith only [hθend_hi, hpi]⟩⟩
  have hyend_U : Φ_g (x_P, θ_end) ∈ U := hΨ_U _ (hlog_mem_band _ hyend_band)
  let δ_nod : ℝ := (x_P - r_box) / 2
  have hδnod_pos : 0 < δ_nod := by dsimp [δ_nod]; linarith only [hx_P]
  obtain ⟨σ_U, hσU⟩ := cm1_nodal_component_path_in_interior embedded.continuous ⟨D_U, hDU⟩
    hδnod_pos hyend_U hqU hq_c
  exact ⟨hB, hxP_le_ρq, hcos_α, hφq_lo, hφq_hi, g, Φ_q, β_in, θ_end, σ_U,
    hg_bet, hΦq_spec, hΦq_cont, hΦq_proj, hΦq_inj, hq_eq_Φq, hβ_in, hθend_eq, hcos_end, hσU⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_nba_caseB_leg4_miss
#print axioms TwoAxisHelicoid.cm1_nba_caseB_setup
