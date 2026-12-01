import TwoAxisHelicoid.CM1Thm03P7LoopBase
import TwoAxisHelicoid.OrthogonalMeanCurvature

/-!
# CM I Theorem 0.3 P7 Rerouting Loop Contradiction (`CM1Thm03P7Loop`)

Completes the 8-sector P7 rerouting-loop contradiction (`spacer-route-constants.md` §4.2–§4.4),
bridging two `AlmostFlatMultigraph` wall families (primary `u_G` centered at `0` with slope
`≤ c₃ / 10⁶`, and secondary `u_S` centered at `z'` with `‖z'‖ = ζ` and slope `≤ 10⁻⁶`, both
avoided by `Y`) directly into `SpacerThm03.spacer_thm03_p7_rerouting_contradiction`:

1. `cm1_thm03_p7_rerouting_loop_normalized`: normalized geometry (`z' = (ζ : ℂ)`, `G₃` at `θ_top`,
   `G₂` at `θ_top + 2π`, `S` single-valued on `cm1P7WS c₃ ζ` via `cm1SectorLog θ_S (w - ζ)`).
2. `horizontalAxisRotation` & `cm1_thm03_p7_rerouting_loop`: arbitrary horizontal angle `φ₀`
   (`z' = ζ * exp (φ₀ I)`), reduced to the normalized theorem via rigid rotation around `x₃`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter Metric Topology InnerProductSpace Manifold Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace Matrix

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Factored radial and circular-arc `TrappedScale` helpers -/

private theorem cm1_p7_radial_scale_at
    {c₃ ζ d₃ r₀ r_G_in r_G_out α_G τ_G θ_top τ_S : ℝ} {m_G : ℕ} {u_G S : ℂ → ℝ}
    (hc₃pos : 0 < c₃) (hc₃le : c₃ ≤ 1) (hζ : 0 < ζ)
    (hinner : 15 * d₃ * r₀ < ζ)
    (hrGin : 0 < r_G_in) (hrGin_le : r_G_in ≤ 5 * d₃ * r₀) (hrGout : (11 / 10 : ℝ) * ζ ≤ r_G_out)
    (hτG0 : 0 ≤ τ_G) (hτG : τ_G ≤ c₃ / 10 ^ 6) (hτS0 : 0 ≤ τ_S) (hτS : τ_S ≤ 1 / 10 ^ 6)
    (hG_sm : ∀ w ∈ almostFlatLogRegion r_G_in r_G_out α_G m_G, ContDiffAt ℝ ∞ u_G w)
    (hG_gr : ∀ w ∈ almostFlatLogRegion r_G_in r_G_out α_G m_G,
      fderiv ℝ u_G w 1 ^ 2 + fderiv ℝ u_G w I ^ 2 ≤ τ_G ^ 2 * Real.exp (2 * w.re))
    (hθtop_exp : Complex.exp ((θ_top : ℂ) * I) = 1)
    (hθtop_lo : α_G + Real.pi / 3 ≤ θ_top)
    (hθtop_hi : θ_top + 2 * Real.pi + Real.pi / 3 ≤ α_G + 2 * Real.pi * (m_G : ℝ))
    (hp_log_top : cm1SectorLog θ_top ((ζ - c₃ * ζ / 24 : ℝ) : ℂ) =
      (Real.log (ζ - c₃ * ζ / 24) : ℂ) + (θ_top : ℂ) * I)
    (hp_log_bot : cm1SectorLog (θ_top + 2 * Real.pi) ((ζ - c₃ * ζ / 24 : ℝ) : ℂ) =
      (Real.log (ζ - c₃ * ζ / 24) : ℂ) + ((θ_top + 2 * Real.pi : ℝ) : ℂ) * I)
    (hS_gap_top : |u_G (cm1SectorLog θ_top ((ζ - c₃ * ζ / 24 : ℝ) : ℂ)) - S ((ζ - c₃ * ζ / 24 : ℝ) : ℂ)| ≤
      2 * Real.pi * ζ * τ_G)
    (hS_gap_bot : |u_G (cm1SectorLog (θ_top + 2 * Real.pi) ((ζ - c₃ * ζ / 24 : ℝ) : ℂ)) - S ((ζ - c₃ * ζ / 24 : ℝ) : ℂ)| ≤
      2 * Real.pi * ζ * τ_G)
    (hS_seg_lip : ∀ x ∈ cm1P7VRad c₃ ζ, |S x - S ((ζ - c₃ * ζ / 24 : ℝ) : ℂ)| ≤ τ_S * ((ζ - c₃ * ζ / 24) - x.re))
    {i : ℕ} (hi : i ≤ 7) (hend : i = 0 ∨ 7 ≤ i)
    {x : ℂ} (hx : x ∈ cm1P7V c₃ ζ i) :
    0 < spacerP7Scale ζ ‖x - (ζ : ℂ)‖ ∧
    closedBall x (8 * spacerP7Scale ζ ‖x - (ζ : ℂ)‖) ⊆ cm1P7U c₃ ζ d₃ r₀ i ∧
    |u_G (cm1SectorLog (cm1P7ThetaSec θ_top i) x) - S x| ≤ spacerP7Scale ζ ‖x - (ζ : ℂ)‖ / 100 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set p_re : ℝ := ζ - c₃ * ζ / 24
  have hp_re_pos : (23 / 24 : ℝ) * ζ ≤ p_re := by dsimp [p_re]; nlinarith only [hc₃le, hζ]
  have hp_re_lt : p_re < ζ := by dsimp [p_re]; nlinarith only [hc₃pos, hζ]
  have h410_lt_p : (4 / 10 : ℝ) * ζ < p_re := by linarith only [hp_re_pos, hζ]
  have h5d3_lt_third : 5 * d₃ * r₀ < ζ / 3 := by linarith only [hinner]
  obtain ⟨_, hrad_m, hthin_all⟩ := spacer_thm03_p7_margin_and_thin hc₃pos hc₃le hζ hinner hτG0 hτG hτS
  have hx_rad : x ∈ cm1P7VRad c₃ ζ := by simpa [cm1P7V, hend] using hx
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx_rad
  set r_x : ℝ := a * ((4 / 10 : ℝ) * ζ) + b * p_re
  have hrx_lo : (4 / 10 : ℝ) * ζ ≤ r_x := by
    have h1 : b * ((4 / 10 : ℝ) * ζ) ≤ b * p_re := mul_le_mul_of_nonneg_left h410_lt_p.le hb
    have h2 : (a + b) * ((4 / 10 : ℝ) * ζ) = (4 / 10 : ℝ) * ζ := by rw [hab, one_mul]
    dsimp only [r_x]; linarith only [h1, h2]
  have hrx_hi : r_x ≤ p_re := by
    have h1 : a * ((4 / 10 : ℝ) * ζ) ≤ a * p_re := mul_le_mul_of_nonneg_left h410_lt_p.le ha
    have h2 : (a + b) * p_re = p_re := by rw [hab, one_mul]
    dsimp only [r_x]; linarith only [h1, h2]
  have hx_eq : a • (((4 / 10 : ℝ) * ζ : ℝ) : ℂ) + b • (p_re : ℂ) = (r_x : ℂ) := by
    apply Complex.ext <;> simp [r_x, Complex.real_smul]
  rw [hx_eq]
  set d : ℝ := ζ - r_x
  have hd_eq : ‖(r_x : ℂ) - (ζ : ℂ)‖ = d := by
    rw [show (r_x : ℂ) - (ζ : ℂ) = ((r_x - ζ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonpos (by linarith only [hrx_hi, hp_re_lt])]
    dsimp [d]; ring
  have hd_ge : c₃ * ζ / 24 ≤ d := by dsimp [d, p_re] at hrx_hi ⊢; linarith only [hrx_hi]
  have hd_le : d ≤ (6 / 10 : ℝ) * ζ := by dsimp [d]; linarith only [hrx_lo]
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd_ge
  have hr_pos : 0 < spacerP7Scale ζ ‖(r_x : ℂ) - (ζ : ℂ)‖ := by
    dsimp [spacerP7Scale]; rw [hd_eq]; exact lt_min (by positivity) (by positivity)
  have h8r_1 : 8 * spacerP7Scale ζ ‖(r_x : ℂ) - (ζ : ℂ)‖ ≤ 8 * (ζ / 150) :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  obtain ⟨h8r_d, hd_sub⟩ := hrad_m d hd_ge
  rw [← hd_eq] at h8r_d hd_sub
  have hmarg : closedBall (r_x : ℂ) (8 * spacerP7Scale ζ ‖(r_x : ℂ) - (ζ : ℂ)‖) ⊆ cm1P7U c₃ ζ d₃ r₀ i := by
    rw [show cm1P7U c₃ ζ d₃ r₀ i = cm1P7URad c₃ ζ d₃ r₀ by simp only [cm1P7U, hend, ↓reduceIte]]
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have hre_diff : |w.re - r_x| ≤ 8 * spacerP7Scale ζ ‖(r_x : ℂ) - (ζ : ℂ)‖ := by
      have := Complex.abs_re_le_norm (w - (r_x : ℂ)); simpa using this.trans hw
    have him_le : |w.im| ≤ 8 * spacerP7Scale ζ ‖(r_x : ℂ) - (ζ : ℂ)‖ := by
      have := Complex.abs_im_le_norm (w - (r_x : ℂ)); simpa using this.trans hw
    have hw_re_lo : (26 / 75 : ℝ) * ζ ≤ w.re := by
      linarith only [(abs_le.mp hre_diff).1, hrx_lo, h8r_1]
    exact ⟨⟨by have h1 := Complex.re_le_norm w; linarith only [h1, hw_re_lo, h5d3_lt_third, hζ],
      by have htri := norm_add_le (w - (r_x : ℂ)) (r_x : ℂ)
         rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hrx_lo, hζ])] at htri
         linarith only [htri, hw, h8r_1, hrx_hi, hp_re_lt, hζ],
      by simp; linarith only [hw_re_lo, hζ],
      by simpa using cm1_p7_abs_arg_lt_pi_div_three (by linarith only [hw_re_lo, hζ])
           (by linarith only [him_le, h8r_1, hw_re_lo, hζ])⟩,
      by have hd_sub' : c₃ * ζ / 48 < d - 8 * spacerP7Scale ζ ‖(r_x : ℂ) - (ζ : ℂ)‖ := by
           rw [← hd_eq]; exact hd_sub
         dsimp only [d] at hd_sub'
         nlinarith only [(abs_le.mp hre_diff).2, hd_sub', hc₃pos, hζ],
      by have htri := norm_add_le (w - (r_x : ℂ)) ((r_x : ℂ) - (ζ : ℂ))
         rw [sub_add_sub_cancel, hd_eq] at htri
         linarith only [htri, hw, h8r_1, hd_le, hζ]⟩
  have hthin_x : |u_G (cm1SectorLog (cm1P7ThetaSec θ_top i) (r_x : ℂ)) - S (r_x : ℂ)| ≤
      spacerP7Scale ζ ‖(r_x : ℂ) - (ζ : ℂ)‖ / 100 := by
    have hrx_pos : 0 < r_x := by linarith only [hrx_lo, hζ]
    have hS_var : |S (r_x : ℂ) - S (p_re : ℂ)| ≤ τ_S * (p_re - r_x) := by
      have h := hS_seg_lip (r_x : ℂ) (hx_eq ▸ ⟨a, b, ha, hb, hab, rfl⟩)
      simpa only [ofReal_re] using h
    have hG_log_x : cm1SectorLog (cm1P7ThetaSec θ_top i) (r_x : ℂ) =
        (Real.log r_x : ℂ) + (cm1P7ThetaSec θ_top i : ℂ) * I := by
      have hexp_i : Complex.exp ((cm1P7ThetaSec θ_top i : ℂ) * I) = 1 := by
        rw [cm1_p7_thetaSec_exp hθtop_exp hi]; simp only [hend, ↓reduceIte]
      have hrot : (r_x : ℂ) * Complex.exp (-((cm1P7ThetaSec θ_top i : ℂ) * I)) = (r_x : ℂ) := by
        rw [Complex.exp_neg, hexp_i, inv_one, mul_one]
      unfold cm1SectorLog; rw [hrot, ← Complex.ofReal_log hrx_pos.le]
    have hG_log_p : cm1SectorLog (cm1P7ThetaSec θ_top i) (p_re : ℂ) =
        (Real.log p_re : ℂ) + (cm1P7ThetaSec θ_top i : ℂ) * I := by
      rcases hend with rfl | h7
      · simpa [cm1P7ThetaSec] using hp_log_top
      · have hnot0 : i ≠ 0 := by omega
        have hnot6 : ¬ i ≤ 6 := by omega
        simpa [cm1P7ThetaSec, hnot0, hnot6] using hp_log_bot
    have hG_var : |u_G (cm1SectorLog (cm1P7ThetaSec θ_top i) (r_x : ℂ)) -
        u_G (cm1SectorLog (cm1P7ThetaSec θ_top i) (p_re : ℂ))| ≤ τ_G * (p_re - r_x) := by
      rw [hG_log_x, hG_log_p, abs_sub_comm]
      have hθ_range : α_G < cm1P7ThetaSec θ_top i ∧ cm1P7ThetaSec θ_top i < α_G + 2 * Real.pi * (m_G : ℝ) := by
        rcases hend with rfl | h7
        · exact ⟨by simp [cm1P7ThetaSec]; linarith only [hθtop_lo, hpi],
            by simp [cm1P7ThetaSec]; linarith only [hθtop_hi, hpi]⟩
        · have hnot0 : i ≠ 0 := by omega
          have hnot6 : ¬ i ≤ 6 := by omega
          exact ⟨by simp [cm1P7ThetaSec, hnot0, hnot6]; linarith only [hθtop_lo, hpi],
            by simp [cm1P7ThetaSec, hnot0, hnot6]; linarith only [hθtop_hi, hpi]⟩
      exact cm1_p7_radial_log_variation hτG0 hG_sm hG_gr hrx_pos hrx_hi fun r hr_m =>
        ⟨by simpa using Real.log_lt_log hrGin (lt_of_le_of_lt hrGin_le (by linarith only [h5d3_lt_third, hrx_lo, hr_m.1, hζ])),
         by simpa using Real.log_lt_log (lt_of_lt_of_le hrx_pos hr_m.1) (lt_of_lt_of_le (by linarith only [hr_m.2, hp_re_lt, hζ]) hrGout),
         by simpa using hθ_range.1, by simpa using hθ_range.2⟩
    have hbase_p : |u_G (cm1SectorLog (cm1P7ThetaSec θ_top i) (p_re : ℂ)) - S (p_re : ℂ)| ≤ 2 * Real.pi * ζ * τ_G := by
      rcases hend with rfl | h7
      · simpa [cm1P7ThetaSec] using hS_gap_top
      · have hnot0 : i ≠ 0 := by omega
        have hnot6 : ¬ i ≤ 6 := by omega
        simpa [cm1P7ThetaSec, hnot0, hnot6] using hS_gap_bot
    have htri : |u_G (cm1SectorLog (cm1P7ThetaSec θ_top i) (r_x : ℂ)) - S (r_x : ℂ)| ≤
        |u_G (cm1SectorLog (cm1P7ThetaSec θ_top i) (r_x : ℂ)) - u_G (cm1SectorLog (cm1P7ThetaSec θ_top i) (p_re : ℂ))| +
        |u_G (cm1SectorLog (cm1P7ThetaSec θ_top i) (p_re : ℂ)) - S (p_re : ℂ)| +
        |S (r_x : ℂ) - S (p_re : ℂ)| := by
      have h1 := abs_sub_le (u_G (cm1SectorLog (cm1P7ThetaSec θ_top i) (r_x : ℂ)))
        (u_G (cm1SectorLog (cm1P7ThetaSec θ_top i) (p_re : ℂ))) (S (r_x : ℂ))
      have h2 := abs_sub_le (u_G (cm1SectorLog (cm1P7ThetaSec θ_top i) (p_re : ℂ)))
        (S (p_re : ℂ)) (S (r_x : ℂ))
      rw [abs_sub_comm (S (p_re : ℂ)) (S (r_x : ℂ))] at h2
      linarith only [h1, h2]
    have hcomb : |u_G (cm1SectorLog (cm1P7ThetaSec θ_top i) (r_x : ℂ)) - S (r_x : ℂ)| ≤
        2 * Real.pi * ζ * τ_G + (τ_G + τ_S) * d := by
      have hpr : p_re - r_x ≤ d := by dsimp [d, p_re]; nlinarith only [hc₃pos, hζ]
      nlinarith only [htri, hG_var, hS_var, hbase_p, hpr, hτG0, hτS0]
    have hth := hthin_all d d hd_ge hd_pos.le (fun _ => le_rfl) (by linarith only [hd_le, hζ])
    rw [hd_eq]; exact hcomb.trans hth
  exact ⟨hr_pos, hmarg, hthin_x⟩

private theorem cm1_p7_arc_scale_at
    {c₃ ζ d₃ r₀ r_G_in r_G_out α_G τ_G θ_top τ_S : ℝ} {m_G : ℕ} {u_G S : ℂ → ℝ}
    (hc₃pos : 0 < c₃) (hc₃le : c₃ ≤ 1) (hζ : 0 < ζ)
    (hinner : 15 * d₃ * r₀ < ζ)
    (hrGin : 0 < r_G_in) (hrGin_le : r_G_in ≤ 5 * d₃ * r₀) (hrGout : (11 / 10 : ℝ) * ζ ≤ r_G_out)
    (hτG0 : 0 ≤ τ_G) (hτG : τ_G ≤ c₃ / 10 ^ 6) (hτS0 : 0 ≤ τ_S) (hτS : τ_S ≤ 1 / 10 ^ 6)
    (hG_sm : ∀ w ∈ almostFlatLogRegion r_G_in r_G_out α_G m_G, ContDiffAt ℝ ∞ u_G w)
    (hG_gr : ∀ w ∈ almostFlatLogRegion r_G_in r_G_out α_G m_G,
      fderiv ℝ u_G w 1 ^ 2 + fderiv ℝ u_G w I ^ 2 ≤ τ_G ^ 2 * Real.exp (2 * w.re))
    (hθtop_exp : Complex.exp ((θ_top : ℂ) * I) = 1)
    (hθtop_lo : α_G + Real.pi / 3 ≤ θ_top)
    (hθtop_hi : θ_top + 2 * Real.pi + Real.pi / 3 ≤ α_G + 2 * Real.pi * (m_G : ℝ))
    (hp_log_top : cm1SectorLog θ_top ((ζ - c₃ * ζ / 24 : ℝ) : ℂ) =
      (Real.log (ζ - c₃ * ζ / 24) : ℂ) + (θ_top : ℂ) * I)
    (hp_log_bot : cm1SectorLog (θ_top + 2 * Real.pi) ((ζ - c₃ * ζ / 24 : ℝ) : ℂ) =
      (Real.log (ζ - c₃ * ζ / 24) : ℂ) + ((θ_top + 2 * Real.pi : ℝ) : ℂ) * I)
    (hS_gap_top : |u_G (cm1SectorLog θ_top ((ζ - c₃ * ζ / 24 : ℝ) : ℂ)) - S ((ζ - c₃ * ζ / 24 : ℝ) : ℂ)| ≤
      2 * Real.pi * ζ * τ_G)
    (hS_gap_bot : |u_G (cm1SectorLog (θ_top + 2 * Real.pi) ((ζ - c₃ * ζ / 24 : ℝ) : ℂ)) - S ((ζ - c₃ * ζ / 24 : ℝ) : ℂ)| ≤
      2 * Real.pi * ζ * τ_G)
    (hS_seg_lip : ∀ x ∈ cm1P7VRad c₃ ζ, |S x - S ((ζ - c₃ * ζ / 24 : ℝ) : ℂ)| ≤ τ_S * ((ζ - c₃ * ζ / 24) - x.re))
    (hS_circle_lip : ∀ t : ℝ,
      |S ((((4 / 10 : ℝ) * ζ : ℝ) : ℂ) * Complex.exp ((t : ℂ) * I)) - S (((4 / 10 : ℝ) * ζ : ℝ) : ℂ)| ≤
        τ_S * ((4 / 10 : ℝ) * ζ * min |t| |2 * Real.pi - t|))
    {i : ℕ} (hi : i ≤ 7) (hend : ¬ (i = 0 ∨ 7 ≤ i))
    {x : ℂ} (hx : x ∈ cm1P7V c₃ ζ i) :
    0 < spacerP7Scale ζ ‖x - (ζ : ℂ)‖ ∧
    closedBall x (8 * spacerP7Scale ζ ‖x - (ζ : ℂ)‖) ⊆ cm1P7U c₃ ζ d₃ r₀ i ∧
    |u_G (cm1SectorLog (cm1P7ThetaSec θ_top i) x) - S x| ≤ spacerP7Scale ζ ‖x - (ζ : ℂ)‖ / 100 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  set p_re : ℝ := ζ - c₃ * ζ / 24
  have hp_re_pos : (23 / 24 : ℝ) * ζ ≤ p_re := by dsimp [p_re]; nlinarith only [hc₃le, hζ]
  have hp_re_lt : p_re < ζ := by dsimp [p_re]; nlinarith only [hc₃pos, hζ]
  have h410_lt_p : (4 / 10 : ℝ) * ζ < p_re := by linarith only [hp_re_pos, hζ]
  have h5d3_lt_third : 5 * d₃ * r₀ < ζ / 3 := by linarith only [hinner]
  obtain ⟨_, _, hthin_all⟩ := spacer_thm03_p7_margin_and_thin hc₃pos hc₃le hζ hinner hτG0 hτG hτS
  have hnot0 : i ≠ 0 := fun h => hend (Or.inl h)
  have h6 : i ≤ 6 := by omega
  have hx_arc : x ∈ (fun t : ℝ => (((4 / 10 : ℝ) * ζ : ℝ) : ℂ) * Complex.exp ((t : ℂ) * I)) ''
      Icc (((i - 1 : ℕ) : ℝ) * (Real.pi / 3)) ((i : ℝ) * (Real.pi / 3)) := by
    simpa [cm1P7V, hend] using hx
  obtain ⟨t, ht, rfl⟩ := hx_arc
  set x_pt : ℂ := (((4 / 10 : ℝ) * ζ : ℝ) : ℂ) * Complex.exp ((t : ℂ) * I)
  have hx_norm : ‖x_pt‖ = (4 / 10 : ℝ) * ζ := by
    dsimp only [x_pt]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  set d : ℝ := ‖x_pt - (ζ : ℂ)‖
  have hd_ge : (6 / 10 : ℝ) * ζ ≤ d := by
    have htri := norm_sub_norm_le (ζ : ℂ) x_pt
    rw [Complex.norm_real, Real.norm_of_nonneg hζ.le, norm_sub_rev, hx_norm] at htri
    linarith only [htri]
  have hr_eq : spacerP7Scale ζ d = ζ / 150 := min_eq_left (by linarith only [hd_ge, hζ])
  have hr_pos : 0 < spacerP7Scale ζ d := by rw [hr_eq]; positivity
  set φ_c : ℝ := ((2 * (i - 1) + 1 : ℕ) : ℝ) * (Real.pi / 6)
  have ht_diff : |t - φ_c| ≤ Real.pi / 6 := by
    have hcast1 : ((2 * (i - 1) + 1 : ℕ) : ℝ) = 2 * ((i - 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have hcast2 : (i : ℝ) = ((i - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show i = (i - 1) + 1 by omega)
    have ht2' : t ≤ (((i - 1 : ℕ) : ℝ) + 1) * (Real.pi / 3) := by rw [← hcast2]; exact ht.2
    rw [abs_le]; constructor <;> (dsimp only [φ_c]; rw [hcast1]; linarith only [ht.1, ht2'])
  have hrot_x : x_pt * Complex.exp (-((φ_c : ℂ) * I)) =
      (((4 / 10 : ℝ) * ζ : ℝ) : ℂ) * Complex.exp (((t - φ_c : ℝ) : ℂ) * I) := by
    dsimp only [x_pt]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have harg_x : Complex.arg (x_pt * Complex.exp (-((φ_c : ℂ) * I))) = t - φ_c := by
    rw [hrot_x, Complex.arg_real_mul _ (by positivity), Complex.exp_mul_I,
      Complex.arg_cos_add_sin_mul_I ⟨by linarith only [(abs_le.mp ht_diff).1, hpi],
        by linarith only [(abs_le.mp ht_diff).2, hpi]⟩]
  have hmarg : closedBall x_pt (8 * spacerP7Scale ζ d) ⊆ cm1P7U c₃ ζ d₃ r₀ i := by
    rw [show cm1P7U c₃ ζ d₃ r₀ i = cm1PolarSector (5 * d₃ * r₀) ((46 / 100 : ℝ) * ζ) φ_c (Real.pi / 3) by
      simp only [cm1P7U, hend, ↓reduceIte, φ_c]]
    intro w hw
    rw [mem_closedBall, dist_eq_norm, hr_eq] at hw
    have hw_lo : 5 * d₃ * r₀ < ‖w‖ := by
      have htri := norm_sub_norm_le x_pt w; rw [norm_sub_rev, hx_norm] at htri
      linarith only [htri, hw, h5d3_lt_third, hζ]
    have hw_hi : ‖w‖ < (46 / 100 : ℝ) * ζ := by
      have htri := norm_add_le (w - x_pt) x_pt; rw [sub_add_cancel, hx_norm] at htri
      linarith only [htri, hw, hζ]
    set e_m : ℂ := Complex.exp (-((φ_c : ℂ) * I))
    have hrot_diff : ‖w * e_m - x_pt * e_m‖ ≤ 8 * (ζ / 150) := by
      rw [← sub_mul, norm_mul]
      have he1 : ‖e_m‖ = 1 := by
        dsimp only [e_m]; rw [show -((φ_c : ℂ) * I) = ((-φ_c : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [he1, mul_one]; exact hw
    have hcos_ge : (85 / 100 : ℝ) ≤ Real.cos (t - φ_c) := by
      have h1 : Real.cos (Real.pi / 6) ≤ Real.cos |t - φ_c| :=
        Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith only [ht_diff, hpi]⟩
          ⟨by positivity, by linarith only [hpi]⟩ ht_diff
      rw [Real.cos_abs, Real.cos_pi_div_six] at h1
      have hsq : (85 / 100 : ℝ) ^ 2 ≤ (Real.sqrt 3 / 2) ^ 2 := by
        rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have h85 : (85 / 100 : ℝ) ≤ Real.sqrt 3 / 2 := le_of_sq_le_sq hsq (by positivity)
      linarith only [h1, h85]
    have hsin_le : |Real.sin (t - φ_c)| ≤ 1 / 2 := by
      have h1 : Real.sin |t - φ_c| ≤ Real.sin (Real.pi / 6) :=
        Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith only [abs_nonneg (t - φ_c), hpi], by linarith only [ht_diff, hpi]⟩
          ⟨by linarith only [hpi], by linarith only [hpi]⟩ ht_diff
      rw [Real.sin_pi_div_six] at h1
      have habs : |Real.sin (t - φ_c)| = Real.sin |t - φ_c| := by
        rcases le_total 0 (t - φ_c) with hnn | hnp
        · rw [abs_of_nonneg hnn, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnn (by linarith only [(abs_le.mp ht_diff).2, hpi]))]
        · rw [abs_of_nonpos hnp, Real.sin_neg, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le hnp (by linarith only [(abs_le.mp ht_diff).1, hpi]))]
      rwa [habs]
    have hx_re : (34 / 100 : ℝ) * ζ ≤ (x_pt * e_m).re := by
      rw [hrot_x, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
      nlinarith only [hcos_ge, hζ]
    have hx_im : |(x_pt * e_m).im| ≤ (20 / 100 : ℝ) * ζ := by
      rw [hrot_x, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im, abs_mul, abs_of_pos (by positivity : 0 < (4 / 10 : ℝ) * ζ)]
      nlinarith only [hsin_le, hζ]
    have hre_diff : |(w * e_m).re - (x_pt * e_m).re| ≤ 8 * (ζ / 150) := by
      have := Complex.abs_re_le_norm (w * e_m - x_pt * e_m); simpa using this.trans hrot_diff
    have him_diff : |(w * e_m).im - (x_pt * e_m).im| ≤ 8 * (ζ / 150) := by
      have := Complex.abs_im_le_norm (w * e_m - x_pt * e_m); simpa using this.trans hrot_diff
    have hw_re_lo : (43 / 150 : ℝ) * ζ ≤ (w * e_m).re := by
      linarith only [(abs_le.mp hre_diff).1, hx_re]
    have hw_im_hi : |(w * e_m).im| ≤ (38 / 150 : ℝ) * ζ := by
      have h1 := abs_sub_le (w * e_m).im (x_pt * e_m).im 0
      simp only [sub_zero] at h1
      linarith only [h1, him_diff, hx_im]
    exact ⟨hw_lo, hw_hi, by linarith only [hw_re_lo, hζ],
      cm1_p7_abs_arg_lt_pi_div_three (by linarith only [hw_re_lo, hζ]) (by linarith only [hw_re_lo, hw_im_hi, hζ])⟩
  have hthin_x : |u_G (cm1SectorLog (cm1P7ThetaSec θ_top i) x_pt) - S x_pt| ≤ spacerP7Scale ζ d / 100 := by
    have hlog_x : cm1SectorLog (cm1P7ThetaSec θ_top i) x_pt =
        (Real.log ((4 / 10 : ℝ) * ζ) : ℂ) + ((θ_top + t : ℝ) : ℂ) * I := by
      have hθi_eq : cm1P7ThetaSec θ_top i = θ_top + φ_c := by simp [cm1P7ThetaSec, hnot0, h6, φ_c]
      have hexp_i : Complex.exp ((cm1P7ThetaSec θ_top i : ℂ) * I) = Complex.exp ((φ_c : ℂ) * I) := by
        rw [cm1_p7_thetaSec_exp hθtop_exp hi]; simp only [hend, ↓reduceIte, φ_c]
      have hrot_i : x_pt * Complex.exp (-((cm1P7ThetaSec θ_top i : ℂ) * I)) = x_pt * Complex.exp (-((φ_c : ℂ) * I)) := by
        rw [Complex.exp_neg, hexp_i, Complex.exp_neg]
      apply Complex.ext
      · rw [cm1_sectorLog_re, hx_norm]; simp
      · rw [cm1_sectorLog_im, hrot_i, harg_x, hθi_eq]; simp
    have h410_pos : 0 < (4 / 10 : ℝ) * ζ := by positivity
    have ht0 : 0 ≤ t := by
      have hnn : (0 : ℝ) ≤ ((i - 1 : ℕ) : ℝ) * (Real.pi / 3) := by positivity
      linarith only [ht.1, hnn]
    have ht2pi : t ≤ 2 * Real.pi := by
      have hle6 : (i : ℝ) ≤ 6 := by exact_mod_cast h6
      nlinarith only [ht.2, hle6, hpi]
    have hrad_S : |S (((4 / 10 : ℝ) * ζ : ℝ) : ℂ) - S (p_re : ℂ)| ≤ τ_S * (p_re - (4 / 10 : ℝ) * ζ) := by
      have h := hS_seg_lip (((4 / 10 : ℝ) * ζ : ℝ) : ℂ) (left_mem_segment ℝ _ _)
      simpa only [ofReal_re] using h
    have hcirc_S := hS_circle_lip t
    have hG_rad_in : ∀ θ_end : ℝ, α_G < θ_end → θ_end < α_G + 2 * Real.pi * (m_G : ℝ) →
        |u_G ((Real.log ((4 / 10 : ℝ) * ζ) : ℂ) + (θ_end : ℂ) * I) -
          u_G ((Real.log p_re : ℂ) + (θ_end : ℂ) * I)| ≤ τ_G * (p_re - (4 / 10 : ℝ) * ζ) := by
      intro θ_end hlo hhi
      rw [abs_sub_comm]
      exact cm1_p7_radial_log_variation hτG0 hG_sm hG_gr h410_pos h410_lt_p.le fun r hr_m =>
        ⟨by simpa using Real.log_lt_log hrGin (lt_of_le_of_lt hrGin_le (by linarith only [h5d3_lt_third, hr_m.1, hζ])),
         by simpa using Real.log_lt_log (lt_of_lt_of_le h410_pos hr_m.1) (lt_of_lt_of_le (by linarith only [hr_m.2, hp_re_lt, hζ]) hrGout),
         by simpa using hlo, by simpa using hhi⟩
    have hcomb : |u_G (cm1SectorLog (cm1P7ThetaSec θ_top i) x_pt) - S x_pt| ≤
        2 * Real.pi * ζ * τ_G + (τ_G + τ_S) * ((1857 / 1000 : ℝ) * ζ) := by
      rw [hlog_x]
      rcases le_or_gt t Real.pi with ht_le | ht_gt
      · have hG_arc : |u_G ((Real.log ((4 / 10 : ℝ) * ζ) : ℂ) + ((θ_top + t : ℝ) : ℂ) * I) -
            u_G ((Real.log ((4 / 10 : ℝ) * ζ) : ℂ) + (θ_top : ℂ) * I)| ≤ τ_G * ((4 / 10 : ℝ) * ζ) * t := by
          have hv := cm1_p7_vertical_log_variation hτG0 hG_sm hG_gr h410_pos
            (t₁ := θ_top) (t₂ := θ_top + t) (by linarith only [ht0]) fun s hs =>
              ⟨by simpa using Real.log_lt_log hrGin (lt_of_le_of_lt hrGin_le (by linarith only [h5d3_lt_third, hζ])),
               by simpa using Real.log_lt_log h410_pos (lt_of_lt_of_le (by linarith only [hζ]) hrGout),
               by simp; linarith only [hs.1, hθtop_lo, hpi],
               by simp; linarith only [hs.2, ht_le, hθtop_hi, hpi]⟩
          simpa only [add_sub_cancel_left] using hv
        have hG_rad := hG_rad_in θ_top (by linarith only [hθtop_lo, hpi]) (by linarith only [hθtop_hi, hpi])
        have hbase := hS_gap_top; rw [hp_log_top] at hbase
        have hS_c : |S x_pt - S (((4 / 10 : ℝ) * ζ : ℝ) : ℂ)| ≤ τ_S * ((4 / 10 : ℝ) * ζ * t) :=
          hcirc_S.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans_eq (abs_of_nonneg ht0)) (by positivity)) hτS0)
        have h1 := abs_sub_le (u_G ((Real.log ((4 / 10 : ℝ) * ζ) : ℂ) + ((θ_top + t : ℝ) : ℂ) * I))
          (u_G ((Real.log ((4 / 10 : ℝ) * ζ) : ℂ) + (θ_top : ℂ) * I)) (S x_pt)
        have h2 := abs_sub_le (u_G ((Real.log ((4 / 10 : ℝ) * ζ) : ℂ) + (θ_top : ℂ) * I))
          (u_G ((Real.log p_re : ℂ) + (θ_top : ℂ) * I)) (S x_pt)
        have h3 := abs_sub_le (u_G ((Real.log p_re : ℂ) + (θ_top : ℂ) * I)) (S (p_re : ℂ)) (S x_pt)
        have h4 := abs_sub_le (S (p_re : ℂ)) (S (((4 / 10 : ℝ) * ζ : ℝ) : ℂ)) (S x_pt)
        rw [abs_sub_comm (S (p_re : ℂ)) (S (((4 / 10 : ℝ) * ζ : ℝ) : ℂ)),
          abs_sub_comm (S (((4 / 10 : ℝ) * ζ : ℝ) : ℂ)) (S x_pt)] at h4
        have hlen : (p_re - (4 / 10 : ℝ) * ζ) + (4 / 10 : ℝ) * ζ * t ≤ (1857 / 1000 : ℝ) * ζ := by
          nlinarith only [hp_re_lt, ht_le, hpi_lt, hζ]
        nlinarith only [h1, h2, h3, h4, hG_arc, hG_rad, hbase, hrad_S, hS_c, hlen, hτG0, hτS0]
      · have hG_arc : |u_G ((Real.log ((4 / 10 : ℝ) * ζ) : ℂ) + ((θ_top + t : ℝ) : ℂ) * I) -
            u_G ((Real.log ((4 / 10 : ℝ) * ζ) : ℂ) + ((θ_top + 2 * Real.pi : ℝ) : ℂ) * I)| ≤
            τ_G * ((4 / 10 : ℝ) * ζ) * (2 * Real.pi - t) := by
          rw [abs_sub_comm]
          have hv := cm1_p7_vertical_log_variation hτG0 hG_sm hG_gr h410_pos
            (t₁ := θ_top + t) (t₂ := θ_top + 2 * Real.pi) (by linarith only [ht2pi]) fun s hs =>
              ⟨by simpa using Real.log_lt_log hrGin (lt_of_le_of_lt hrGin_le (by linarith only [h5d3_lt_third, hζ])),
               by simpa using Real.log_lt_log h410_pos (lt_of_lt_of_le (by linarith only [hζ]) hrGout),
               by simp; linarith only [hs.1, ht_gt, hθtop_lo, hpi],
               by simp; linarith only [hs.2, hθtop_hi, hpi]⟩
          have hsub : θ_top + 2 * Real.pi - (θ_top + t) = 2 * Real.pi - t := by ring
          rwa [hsub] at hv
        have hG_rad := hG_rad_in (θ_top + 2 * Real.pi) (by linarith only [hθtop_lo, hpi]) (by linarith only [hθtop_hi, hpi])
        have hbase := hS_gap_bot; rw [hp_log_bot] at hbase
        have hS_c : |S x_pt - S (((4 / 10 : ℝ) * ζ : ℝ) : ℂ)| ≤ τ_S * ((4 / 10 : ℝ) * ζ * (2 * Real.pi - t)) :=
          hcirc_S.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans_eq (abs_of_nonneg (by linarith only [ht2pi]))) (by positivity)) hτS0)
        have h1 := abs_sub_le (u_G ((Real.log ((4 / 10 : ℝ) * ζ) : ℂ) + ((θ_top + t : ℝ) : ℂ) * I))
          (u_G ((Real.log ((4 / 10 : ℝ) * ζ) : ℂ) + ((θ_top + 2 * Real.pi : ℝ) : ℂ) * I)) (S x_pt)
        have h2 := abs_sub_le (u_G ((Real.log ((4 / 10 : ℝ) * ζ) : ℂ) + ((θ_top + 2 * Real.pi : ℝ) : ℂ) * I))
          (u_G ((Real.log p_re : ℂ) + ((θ_top + 2 * Real.pi : ℝ) : ℂ) * I)) (S x_pt)
        have h3 := abs_sub_le (u_G ((Real.log p_re : ℂ) + ((θ_top + 2 * Real.pi : ℝ) : ℂ) * I)) (S (p_re : ℂ)) (S x_pt)
        have h4 := abs_sub_le (S (p_re : ℂ)) (S (((4 / 10 : ℝ) * ζ : ℝ) : ℂ)) (S x_pt)
        rw [abs_sub_comm (S (p_re : ℂ)) (S (((4 / 10 : ℝ) * ζ : ℝ) : ℂ)),
          abs_sub_comm (S (((4 / 10 : ℝ) * ζ : ℝ) : ℂ)) (S x_pt)] at h4
        have hlen : (p_re - (4 / 10 : ℝ) * ζ) + (4 / 10 : ℝ) * ζ * (2 * Real.pi - t) ≤ (1857 / 1000 : ℝ) * ζ := by
          nlinarith only [hp_re_lt, ht_gt, hpi_lt, hζ]
        nlinarith only [h1, h2, h3, h4, hG_arc, hG_rad, hbase, hrad_S, hS_c, hlen, hτG0, hτS0]
    have hth := hthin_all d ((1857 / 1000 : ℝ) * ζ)
      (by nlinarith only [hd_ge, hc₃le, hζ]) (by positivity)
      (fun hsmall => by exfalso; linarith only [hsmall, hd_ge, hζ]) le_rfl
    exact hcomb.trans hth
  exact ⟨hr_pos, hmarg, hthin_x⟩

/-! ## 2. Normalized P7 rerouting-loop contradiction (`z' = (ζ : ℂ)`) -/

/-- **Normalized P7 rerouting-loop contradiction (`spacer-route-constants.md` §4.2–§4.4).** -/
theorem cm1_thm03_p7_rerouting_loop_normalized
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ}
    (hcontY : Continuous Y)
    (hregY : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (hminY : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (hproper : ∀ (c : Fin 3 → ℝ) (ρ : ℝ),
      IsCompact (Y ⁻¹' {P | ‖coordinateToEuclidean (P - c)‖ ≤ ρ}))
    {c₃ ζ d₃ r₀ r_G_in r_G_out α_G τ_G θ_top r_S_in r_S_out α_S τ_S θ_S : ℝ}
    {m_G m_S : ℕ} {u_G u_S : ℂ → ℝ}
    (hc₃pos : 0 < c₃) (hc₃le : c₃ ≤ 1) (hζ : 0 < ζ) (hd₃r₀ : 0 < d₃ * r₀)
    (hinner : 15 * d₃ * r₀ < ζ)
    (hrGin : 0 < r_G_in) (hrGin_le : r_G_in ≤ 5 * d₃ * r₀) (hrGout : (11 / 10 : ℝ) * ζ ≤ r_G_out)
    (hτG0 : 0 ≤ τ_G) (hτG : τ_G ≤ c₃ / 10 ^ 6)
    (hG_sm : ∀ w ∈ almostFlatLogRegion r_G_in r_G_out α_G m_G, ContDiffAt ℝ ∞ u_G w)
    (hG_gr : ∀ w ∈ almostFlatLogRegion r_G_in r_G_out α_G m_G,
      fderiv ℝ u_G w 1 ^ 2 + fderiv ℝ u_G w I ^ 2 ≤ τ_G ^ 2 * Real.exp (2 * w.re))
    (hθtop_exp : Complex.exp ((θ_top : ℂ) * I) = 1)
    (hθtop_lo : α_G + Real.pi / 3 ≤ θ_top)
    (hθtop_hi : θ_top + 2 * Real.pi + Real.pi / 3 ≤ α_G + 2 * Real.pi * (m_G : ℝ))
    (hrSin : 0 < r_S_in) (hrSin_le : r_S_in ≤ c₃ * ζ / 96) (hrSout : (146 / 100 : ℝ) * ζ ≤ r_S_out)
    (hτS0 : 0 ≤ τ_S) (hτS : τ_S ≤ 1 / 10 ^ 6)
    (hS_sm : ∀ w ∈ almostFlatLogRegion r_S_in r_S_out α_S m_S, ContDiffAt ℝ ∞ u_S w)
    (hS_gr : ∀ w ∈ almostFlatLogRegion r_S_in r_S_out α_S m_S,
      fderiv ℝ u_S w 1 ^ 2 + fderiv ℝ u_S w I ^ 2 ≤ τ_S ^ 2 * Real.exp (2 * w.re))
    (hθS_exp : Complex.exp ((θ_S : ℂ) * I) = -1)
    (hθS_lo : α_S + Real.pi / 2 ≤ θ_S)
    (hθS_hi : θ_S + Real.pi / 2 ≤ α_S + 2 * Real.pi * (m_S : ℝ))
    (havoid_G : ∀ w ∈ almostFlatLogRegion r_G_in r_G_out α_G m_G, ∀ q : M,
      Y q ≠ logarithmicGraph u_G w)
    (havoid_S : ∀ w ∈ almostFlatLogRegion r_S_in r_S_out α_S m_S, ∀ q : M,
      Y q ≠ ![(ζ : ℝ), 0, 0] + logarithmicGraph u_S w)
    (hsandwich :
      let p : ℂ := ((ζ - c₃ * ζ / 24 : ℝ) : ℂ)
      u_G (cm1SectorLog (θ_top + 2 * Real.pi) p) < u_S (cm1SectorLog θ_S (p - (ζ : ℂ))) ∧
      u_S (cm1SectorLog θ_S (p - (ζ : ℂ))) < u_G (cm1SectorLog θ_top p))
    (hpresent :
      let p : ℂ := ((ζ - c₃ * ζ / 24 : ℝ) : ℂ)
      ∃ q : M, spatialGraphProjection 0 1 (Y q) = p ∧
        u_S (cm1SectorLog θ_S (p - (ζ : ℂ))) < Y q 2 ∧
        Y q 2 < u_G (cm1SectorLog θ_top p)) :
    False := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set p_re : ℝ := ζ - c₃ * ζ / 24
  set p : ℂ := (p_re : ℂ)
  have hp_re_pos : (23 / 24 : ℝ) * ζ ≤ p_re := by dsimp [p_re]; nlinarith only [hc₃le, hζ]
  have hp_re_lt : p_re < ζ := by dsimp [p_re]; nlinarith only [hc₃pos, hζ]
  have h5d3_lt_third : 5 * d₃ * r₀ < ζ / 3 := by linarith only [hinner]
  have hτG1 : τ_G ≤ 1 / 10 ^ 6 := hτG.trans (div_le_div_of_nonneg_right hc₃le (by norm_num))
  let S : ℂ → ℝ := fun w => u_S (cm1SectorLog θ_S (w - (ζ : ℂ)))
  obtain ⟨hS_re_pos, hS_mem, hS_smooth, hS_lip, hS_seg_lip, hS_circle_lip⟩ :=
    cm1_p7_S_domain_and_variation hc₃pos hc₃le hζ hrSin hrSin_le hrSout hτS0 hS_sm hS_gr hθS_exp hθS_lo hθS_hi
  have hS_avoid : ∀ w ∈ cm1P7WS c₃ ζ, ∀ q : M, Y q ≠ wallGraphPoint S w := fun w hw q => by
    have h1 := havoid_S _ (hS_mem w hw) q
    have hexp := cm1_sectorLog_exp (hS_re_pos w hw)
    have hpt : ![(ζ : ℝ), 0, 0] + logarithmicGraph u_S (cm1SectorLog θ_S (w - (ζ : ℂ))) = wallGraphPoint S w := by
      ext j; fin_cases j <;> simp [logarithmicGraph, wallGraphPoint, hexp, S]
    rwa [hpt] at h1
  let U : ℕ → Set ℂ := cm1P7U c₃ ζ d₃ r₀
  let V : ℕ → Set ℂ := cm1P7V c₃ ζ
  let u₁ : ℕ → ℂ → ℝ := fun _ => S
  let u₃ : ℕ → ℂ → ℝ := fun i w => u_G (cm1SectorLog (cm1P7ThetaSec θ_top i) w)
  let r_arr : ℕ → ℂ → ℝ := fun _ w => spacerP7Scale ζ ‖w - (ζ : ℂ)‖
  let δ_arr : ℕ → ℝ := fun _ => 1 / 10 ^ 6
  have hU_props : ∀ i ≤ 7, IsOpen (U i) ∧ U i ⊆ cm1P7WS c₃ ζ ∧
      (∀ w ∈ U i, 0 < (w * Complex.exp (-((cm1P7ThetaSec θ_top i : ℂ) * I))).re) ∧
      (∀ w ∈ U i, cm1SectorLog (cm1P7ThetaSec θ_top i) w ∈ almostFlatLogRegion r_G_in r_G_out α_G m_G) :=
    fun i hi => cm1_p7_sector_props hc₃le hζ hd₃r₀ hrGin hrGin_le hrGout hθtop_exp hθtop_lo hθtop_hi hi
  -- `TrappedWalls` on all 8 sectors
  have hwalls : ∀ i ≤ 7, TrappedWalls Y (U i) (u₁ i) (u₃ i) (δ_arr i) := fun i hi => by
    obtain ⟨hopen, hsubS, hreG, hmemG⟩ := hU_props i hi
    obtain ⟨hG_smooth_i, _, hG_lip_i⟩ :=
      cm1_p7_sectorLog_lip_and_smooth (c := 0) (θ_a := cm1P7ThetaSec θ_top i) hrGin hτG0 hG_sm hG_gr
        (fun w hw => by simpa only [sub_zero] using hreG w hw)
        (fun w hw => by simpa only [sub_zero] using hmemG w hw)
    have hcont1 : ContinuousOn (u₁ i) (U i) := fun w hw =>
      (hS_smooth w (hsubS hw)).continuousAt.continuousWithinAt
    have hcont3 : ContinuousOn (u₃ i) (U i) := fun w hw => by
      have h1 : (fun z => u_G (cm1SectorLog (cm1P7ThetaSec θ_top i) (z - 0))) = u₃ i := funext fun z => by simp [u₃]
      exact (h1 ▸ (hG_smooth_i w hw)).continuousAt.continuousWithinAt
    have hG_avoid_i : ∀ w ∈ U i, ∀ q : M, Y q ≠ wallGraphPoint (u₃ i) w := fun w hw q => by
      have h1 := havoid_G _ (hmemG w hw) q
      have hexp := cm1_sectorLog_exp (hreG w hw)
      have hpt : logarithmicGraph u_G (cm1SectorLog (cm1P7ThetaSec θ_top i) w) = wallGraphPoint (u₃ i) w := by
        ext j; fin_cases j <;> simp [logarithmicGraph, wallGraphPoint, u₃, hexp]
      rwa [hpt] at h1
    refine
      { continuousY := hcontY
        regular := hregY
        minimal := hminY
        openU := hopen
        continuous₁ := hcont1
        continuous₃ := hcont3
        trap := trappedRegion_trap_of_walls hcontY hopen hcont1 hcont3 (G := {P | ∀ q : M, Y q ≠ P})
          (fun w hw q => hS_avoid w (hsubS hw) q) (fun w hw q => hG_avoid_i w hw q) (fun q hmem => hmem q rfl)
        small := by dsimp [δ_arr]; norm_num
        lipschitz := fun x ρ hsub z hz => ?_ }
    have hl1 := hS_lip x ρ (hsub.trans hsubS) z hz
    have hl3 := hG_lip_i x ρ hsub z hz; simp only [sub_zero] at hl3
    exact ⟨hl1.trans (mul_le_mul_of_nonneg_right hτS (norm_nonneg _)),
      hl3.trans (mul_le_mul_of_nonneg_right hτG1 (norm_nonneg _))⟩
  -- Connectedness of every `V i`
  have hconn : ∀ i ≤ 7, IsPreconnected (V i) := fun i _ => by
    dsimp only [V, cm1P7V]
    split_ifs
    · exact (convex_segment _ _).isPreconnected
    · exact isPreconnected_Icc.image _
        (continuous_const.mul (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const))).continuousOn
  -- Gap at `p`
  have hp_log_top : cm1SectorLog θ_top p = (Real.log p_re : ℂ) + (θ_top : ℂ) * I := by
    have hrot : p * Complex.exp (-((θ_top : ℂ) * I)) = (p_re : ℂ) := by
      rw [Complex.exp_neg, hθtop_exp, inv_one, mul_one]
    unfold cm1SectorLog; rw [hrot, ← Complex.ofReal_log (by linarith only [hp_re_pos, hζ])]
  have hp_log_bot : cm1SectorLog (θ_top + 2 * Real.pi) p =
      (Real.log p_re : ℂ) + ((θ_top + 2 * Real.pi : ℝ) : ℂ) * I := by
    have hexp2 : Complex.exp (((θ_top + 2 * Real.pi : ℝ) : ℂ) * I) = 1 := by
      rw [show ((θ_top + 2 * Real.pi : ℝ) : ℂ) * I = (θ_top : ℂ) * I + 2 * Real.pi * I by push_cast; ring,
        Complex.exp_add, hθtop_exp, Complex.exp_two_pi_mul_I, mul_one]
    have hrot : p * Complex.exp (-(((θ_top + 2 * Real.pi : ℝ) : ℂ) * I)) = (p_re : ℂ) := by
      rw [Complex.exp_neg, hexp2, inv_one, mul_one]
    unfold cm1SectorLog; rw [hrot, ← Complex.ofReal_log (by linarith only [hp_re_pos, hζ])]
  have hG_gap_p : u_G (cm1SectorLog θ_top p) - u_G (cm1SectorLog (θ_top + 2 * Real.pi) p) ≤
      2 * Real.pi * ζ * τ_G := by
    have hp_pos : 0 < p_re := by linarith only [hp_re_pos, hζ]
    have hv := cm1_p7_vertical_log_variation hτG0 hG_sm hG_gr hp_pos (by linarith only [hpi])
      (r := p_re) (t₁ := θ_top) (t₂ := θ_top + 2 * Real.pi) fun t ht =>
        ⟨by simpa using Real.log_lt_log hrGin (lt_of_le_of_lt hrGin_le (by linarith only [h5d3_lt_third, hp_re_pos, hζ])),
         by simpa using Real.log_lt_log hp_pos (lt_of_lt_of_le (by linarith only [hp_re_lt, hζ]) hrGout),
         by simp; linarith only [ht.1, hθtop_lo, hpi],
         by simp; linarith only [ht.2, hθtop_hi, hpi]⟩
    rw [hp_log_top, hp_log_bot]
    have h1 := (abs_le.mp hv).1
    have h2 : τ_G * p_re * (θ_top + 2 * Real.pi - θ_top) ≤ 2 * Real.pi * ζ * τ_G := by
      calc τ_G * p_re * (θ_top + 2 * Real.pi - θ_top)
          = (2 * Real.pi * τ_G) * p_re := by ring
        _ ≤ (2 * Real.pi * τ_G) * ζ := mul_le_mul_of_nonneg_left hp_re_lt.le (by positivity)
        _ = 2 * Real.pi * ζ * τ_G := by ring
    linarith only [h1, h2]
  have hS_gap_top : |u_G (cm1SectorLog θ_top p) - S p| ≤ 2 * Real.pi * ζ * τ_G := by
    rw [abs_of_pos (sub_pos.mpr hsandwich.2)]; linarith only [hsandwich.1, hG_gap_p]
  have hS_gap_bot : |u_G (cm1SectorLog (θ_top + 2 * Real.pi) p) - S p| ≤ 2 * Real.pi * ζ * τ_G := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hsandwich.1)]; linarith only [hsandwich.2, hG_gap_p]
  -- `TrappedScale` on all 8 sectors using the factored radial & arc lemmas
  have hscale : ∀ i ≤ 7, TrappedScale Y (U i) (u₁ i) (u₃ i) (V i) (r_arr i) := fun i hi => by
    have hpmt : ∀ x ∈ V i, 0 < r_arr i x ∧ closedBall x (8 * r_arr i x) ⊆ U i ∧ |u₃ i x - u₁ i x| ≤ r_arr i x / 100 :=
      fun x hx => by
        by_cases hend : i = 0 ∨ 7 ≤ i
        · exact cm1_p7_radial_scale_at hc₃pos hc₃le hζ hinner hrGin hrGin_le hrGout hτG0 hτG hτS0 hτS
            hG_sm hG_gr hθtop_exp hθtop_lo hθtop_hi hp_log_top hp_log_bot hS_gap_top hS_gap_bot
            hS_seg_lip hi hend hx
        · exact cm1_p7_arc_scale_at hc₃pos hc₃le hζ hinner hrGin hrGin_le hrGout hτG0 hτG hτS0 hτS
            hG_sm hG_gr hθtop_exp hθtop_lo hθtop_hi hp_log_top hp_log_bot hS_gap_top hS_gap_bot
            hS_seg_lip hS_circle_lip hi hend hx
    exact
      { continuousR := (continuous_const.min (((continuous_id.sub continuous_const).norm).div_const 32)).continuousOn
        positive := fun x hx => (hpmt x hx).1
        margin := fun x hx => (hpmt x hx).2.1
        thin := fun x hx => (hpmt x hx).2.2
        proper := fun x _ => hproper (wallMidpoint (u₁ i) (u₃ i) x) (8 * r_arr i x) }
  -- Endpoints & initial presence at `p`
  have hp0 : p ∈ V 0 := by simp only [V, cm1P7V, true_or, ↓reduceIte]; exact right_mem_segment ℝ _ _
  have hp7 : p ∈ V 7 := by simp only [V, cm1P7V, le_rfl, or_true, ↓reduceIte]; exact right_mem_segment ℝ _ _
  have hpres0 : TrappedPresence Y (U 0) (u₁ 0) (u₃ 0) p (r_arr 0 p) := by
    obtain ⟨q, hq_proj, hq_lo, hq_hi⟩ := hpresent
    have hrp_pos := (hscale 0 (by omega)).positive p hp0
    have hp_in_U0 : p ∈ U 0 := (hscale 0 (by omega)).margin p hp0 (mem_closedBall_self (by linarith only [hrp_pos]))
    have hinside : Y q ∈ trappedRegion (U 0) (u₁ 0) (u₃ 0) :=
      ⟨hq_proj.symm ▸ hp_in_U0, by simpa [hq_proj, u₁] using hq_lo, by simpa [hq_proj, u₃, cm1P7ThetaSec] using hq_hi⟩
    have hthin0 := (hscale 0 (by omega)).thin p hp0
    have hdist_lt : ‖coordinateToEuclidean (Y q - wallMidpoint (u₁ 0) (u₃ 0) p)‖ < r_arr 0 p := by
      have h1 := physical_norm_le_radius_add_height (Y q - wallMidpoint (u₁ 0) (u₃ 0) p)
      have hrad0 : catenoidSpatialRadius (Y q - wallMidpoint (u₁ 0) (u₃ 0) p) = 0 := by
        change ‖spatialGraphProjection 0 1 (Y q - wallMidpoint (u₁ 0) (u₃ 0) p)‖ = 0
        rw [spatialGraphProjection_sub_wallMidpoint, hq_proj, sub_self, norm_zero]
      have hht : |(Y q - wallMidpoint (u₁ 0) (u₃ 0) p) 2| ≤ |u₃ 0 p - u₁ 0 p| / 2 := by
        rw [Pi.sub_apply, wallMidpoint_height]
        have hlo' : u₁ 0 p < Y q 2 := by simpa [u₁] using hq_lo
        have hhi' : Y q 2 < u₃ 0 p := by simpa [u₃, cm1P7ThetaSec] using hq_hi
        rw [abs_of_pos (sub_pos.mpr (hlo'.trans hhi')), abs_le]
        constructor <;> linarith only [hlo', hhi']
      rw [hrad0, zero_add] at h1; linarith only [h1, hht, hthin0, hrp_pos]
    exact ⟨q, hinside, hdist_lt⟩
  -- Seven overlap handoffs on `|z| = 0.4ζ`
  let x_ho : ℕ → ℂ := fun i => (((4 / 10 : ℝ) * ζ : ℝ) : ℂ) * Complex.exp ((((i : ℝ) * (Real.pi / 3) : ℝ) : ℂ) * I)
  let ρ_ho : ℕ → ℝ := fun _ => ζ / 150
  have hhandoff : ∀ i < 7, x_ho i ∈ V i ∧ x_ho i ∈ V (i + 1) ∧
      r_arr i (x_ho i) ≤ ρ_ho i ∧ r_arr i (x_ho i) ≤ 2 * r_arr (i + 1) (x_ho i) ∧
      ∀ z ∈ ball (x_ho i) (ρ_ho i), z ∈ U (i + 1) ∧ u₁ i z = u₁ (i + 1) z ∧ u₃ i z = u₃ (i + 1) z := by
    intro i hi
    have hx_in_Vi : x_ho i ∈ V i := by
      by_cases h0 : i = 0
      · subst h0; simp only [V, cm1P7V, x_ho, true_or, ↓reduceIte, Nat.cast_zero, zero_mul, Complex.ofReal_zero,
          Complex.exp_zero, mul_one]; exact left_mem_segment ℝ _ _
      · have hnot7 : ¬ 7 ≤ i := by omega
        simp only [V, cm1P7V, h0, hnot7, or_self, ↓reduceIte]
        exact ⟨(i : ℝ) * (Real.pi / 3),
          ⟨by have : ((i - 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast (show i - 1 ≤ i by omega)
              nlinarith only [this, hpi], le_rfl⟩, rfl⟩
    have hx_in_Vi1 : x_ho i ∈ V (i + 1) := by
      by_cases h6 : i = 6
      · subst h6; simp only [V, cm1P7V, show 7 ≤ 6 + 1 by omega, or_true, ↓reduceIte]
        have heq : x_ho 6 = (((4 / 10 : ℝ) * ζ : ℝ) : ℂ) := by
          simp only [x_ho, Nat.cast_ofNat]
          rw [show (((6 : ℝ) * (Real.pi / 3) : ℝ) : ℂ) * I = 2 * Real.pi * I by push_cast; ring,
            Complex.exp_two_pi_mul_I, mul_one]
        rw [heq]; exact left_mem_segment ℝ _ _
      · have hnot0 : i + 1 ≠ 0 := by omega
        have hnot7 : ¬ 7 ≤ i + 1 := by omega
        simp only [V, cm1P7V, hnot0, hnot7, or_self, ↓reduceIte]
        exact ⟨(i : ℝ) * (Real.pi / 3), ⟨by simp, by push_cast; linarith only [hpi]⟩, rfl⟩
    have hrx_le : r_arr i (x_ho i) ≤ ρ_ho i := min_le_left _ _
    have hrx_pos : 0 < r_arr i (x_ho i) := (hscale i (by omega)).positive (x_ho i) hx_in_Vi
    have hrx_eq : r_arr i (x_ho i) = ζ / 150 := by
      have hx_n : ‖x_ho i‖ = (4 / 10 : ℝ) * ζ := by
        dsimp only [x_ho]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hd : (6 / 10 : ℝ) * ζ ≤ ‖x_ho i - (ζ : ℂ)‖ := by
        have htri := norm_sub_norm_le (ζ : ℂ) (x_ho i)
        rw [Complex.norm_real, Real.norm_of_nonneg hζ.le, norm_sub_rev, hx_n] at htri
        linarith only [htri]
      exact min_eq_left (by linarith only [hd, hζ])
    have hθ_close : |cm1P7ThetaSec θ_top (i + 1) - cm1P7ThetaSec θ_top i| < Real.pi := by
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [cm1P7ThetaSec]; norm_num; rw [abs_lt]; constructor <;> linarith only [hpi])
    refine ⟨hx_in_Vi, hx_in_Vi1, hrx_le, by dsimp [r_arr]; linarith only [hrx_pos], fun z hz => ?_⟩
    have hz_in_i : z ∈ U i := (hscale i (by omega)).margin (x_ho i) hx_in_Vi
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by dsimp [ρ_ho]; rw [hrx_eq]; linarith only [hζ])) hz)
    have hz_in_i1 : z ∈ U (i + 1) := (hscale (i + 1) (by omega)).margin (x_ho i) hx_in_Vi1
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by dsimp [ρ_ho]; rw [hrx_eq]; linarith only [hζ])) hz)
    have hlog_eq := cm1_p7_sectorLog_eq_of_close
      ((hU_props i (by omega)).2.2.1 z hz_in_i)
      ((hU_props (i + 1) (by omega)).2.2.1 z hz_in_i1) hθ_close
    exact ⟨hz_in_i1, rfl, by dsimp only [u₃]; rw [hlog_eq]⟩
  exact spacer_thm03_p7_rerouting_contradiction
    (S := S)
    (G₃ := fun w => u_G (cm1SectorLog θ_top w))
    (G₂ := fun w => u_G (cm1SectorLog (θ_top + 2 * Real.pi) w))
    hwalls hscale hconn hp0 hp7
    ⟨rfl, by simp [u₃, cm1P7ThetaSec]⟩
    ⟨rfl, by simp [u₃, cm1P7ThetaSec]⟩
    hsandwich hpres0 x_ho ρ_ho hhandoff

/-! ## 3. General horizontal angle P7 rerouting-loop contradiction -/

/-- Horizontal rotation by `e : ℂ` (`‖e‖ = 1`) around the `x₃`-axis as a continuous linear equiv on `ℝ³`. -/
def horizontalAxisRotation (e : ℂ) (he : ‖e‖ = 1) : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => ![e.re * v 0 - e.im * v 1, e.im * v 0 + e.re * v 1, v 2]
      invFun := fun v => ![e.re * v 0 + e.im * v 1, -e.im * v 0 + e.re * v 1, v 2]
      map_add' := fun u v => by ext j; fin_cases j <;> simp <;> ring
      map_smul' := fun c v => by ext j; fin_cases j <;> simp <;> ring
      left_inv := fun v => by
        have h1 : e.re ^ 2 + e.im ^ 2 = 1 := by
          have := Complex.normSq_eq_norm_sq e
          rw [Complex.normSq_apply, he, one_pow] at this; nlinarith only [this]
        ext j; fin_cases j
        · simp; linear_combination v 0 * h1
        · simp; linear_combination v 1 * h1
        · simp
      right_inv := fun v => by
        have h1 : e.re ^ 2 + e.im ^ 2 = 1 := by
          have := Complex.normSq_eq_norm_sq e
          rw [Complex.normSq_apply, he, one_pow] at this; nlinarith only [this]
        ext j; fin_cases j
        · simp; linear_combination v 0 * h1
        · simp; linear_combination v 1 * h1
        · simp }

private theorem horizontalAxisRotation_apply {e : ℂ} (he : ‖e‖ = 1) (v : Fin 3 → ℝ) :
    horizontalAxisRotation e he v = ![e.re * v 0 - e.im * v 1, e.im * v 0 + e.re * v 1, v 2] :=
  rfl

private theorem horizontalAxisRotation_orth {e : ℂ} (he : ‖e‖ = 1) (u v : Fin 3 → ℝ) :
    horizontalAxisRotation e he u ⬝ᵥ horizontalAxisRotation e he v = u ⬝ᵥ v := by
  have h1 : e.re ^ 2 + e.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq e
    rw [Complex.normSq_apply, he, one_pow] at this; nlinarith only [this]
  rw [horizontalAxisRotation_apply, horizontalAxisRotation_apply]
  simp only [dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (u 0 * v 0 + u 1 * v 1) * h1

private theorem horizontalAxisRotation_proj {e : ℂ} (he : ‖e‖ = 1) (v : Fin 3 → ℝ) :
    spatialGraphProjection 0 1 (horizontalAxisRotation e he v) = e * spatialGraphProjection 0 1 v := by
  rw [horizontalAxisRotation_apply]
  apply Complex.ext
  · simp [spatialGraphProjection, Complex.mul_re]
  · simp [spatialGraphProjection, Complex.mul_im, add_comm]

private theorem horizontalAxisRotation_z {e : ℂ} (he : ‖e‖ = 1) (v : Fin 3 → ℝ) :
    horizontalAxisRotation e he v 2 = v 2 := by
  rw [horizontalAxisRotation_apply]; rfl

/-- **General P7 rerouting-loop contradiction (`CM1Thm03P7Loop`).** -/
theorem cm1_thm03_p7_rerouting_loop
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ}
    (hclosed : IsClosedEmbedding Y)
    (hregY : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (hminY : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {c₃ ζ φ₀ d₃ r₀ r_G_in r_G_out α_G τ_G θ_top r_S_in r_S_out α_S τ_S θ_S : ℝ}
    {m_G m_S : ℕ} {u_G u_S : ℂ → ℝ}
    (hc₃pos : 0 < c₃) (hc₃le : c₃ ≤ 1) (hζ : 0 < ζ) (hd₃r₀ : 0 < d₃ * r₀)
    (hinner : 15 * d₃ * r₀ < ζ)
    (hrGin : 0 < r_G_in) (hrGin_le : r_G_in ≤ 5 * d₃ * r₀) (hrGout : (11 / 10 : ℝ) * ζ ≤ r_G_out)
    (hτG0 : 0 ≤ τ_G) (hτG : τ_G ≤ c₃ / 10 ^ 6)
    (hG_sm : ∀ w ∈ almostFlatLogRegion r_G_in r_G_out α_G m_G, ContDiffAt ℝ ∞ u_G w)
    (hG_gr : ∀ w ∈ almostFlatLogRegion r_G_in r_G_out α_G m_G,
      fderiv ℝ u_G w 1 ^ 2 + fderiv ℝ u_G w I ^ 2 ≤ τ_G ^ 2 * Real.exp (2 * w.re))
    (hθtop_exp : Complex.exp ((θ_top : ℂ) * I) = Complex.exp ((φ₀ : ℂ) * I))
    (hθtop_lo : α_G + Real.pi / 3 ≤ θ_top)
    (hθtop_hi : θ_top + 2 * Real.pi + Real.pi / 3 ≤ α_G + 2 * Real.pi * (m_G : ℝ))
    (hrSin : 0 < r_S_in) (hrSin_le : r_S_in ≤ c₃ * ζ / 96) (hrSout : (146 / 100 : ℝ) * ζ ≤ r_S_out)
    (hτS0 : 0 ≤ τ_S) (hτS : τ_S ≤ 1 / 10 ^ 6)
    (hS_sm : ∀ w ∈ almostFlatLogRegion r_S_in r_S_out α_S m_S, ContDiffAt ℝ ∞ u_S w)
    (hS_gr : ∀ w ∈ almostFlatLogRegion r_S_in r_S_out α_S m_S,
      fderiv ℝ u_S w 1 ^ 2 + fderiv ℝ u_S w I ^ 2 ≤ τ_S ^ 2 * Real.exp (2 * w.re))
    (hθS_exp : Complex.exp ((θ_S : ℂ) * I) = -Complex.exp ((φ₀ : ℂ) * I))
    (hθS_lo : α_S + Real.pi / 2 ≤ θ_S)
    (hθS_hi : θ_S + Real.pi / 2 ≤ α_S + 2 * Real.pi * (m_S : ℝ))
    (havoid_G : ∀ w ∈ almostFlatLogRegion r_G_in r_G_out α_G m_G, ∀ q : M,
      Y q ≠ logarithmicGraph u_G w)
    (havoid_S : ∀ w ∈ almostFlatLogRegion r_S_in r_S_out α_S m_S, ∀ q : M,
      let z' : ℂ := (ζ : ℂ) * Complex.exp ((φ₀ : ℂ) * I)
      Y q ≠ ![z'.re, z'.im, 0] + logarithmicGraph u_S w)
    (hsandwich :
      let z' : ℂ := (ζ : ℂ) * Complex.exp ((φ₀ : ℂ) * I)
      let p : ℂ := ((ζ - c₃ * ζ / 24 : ℝ) : ℂ) * Complex.exp ((φ₀ : ℂ) * I)
      u_G (cm1SectorLog (θ_top + 2 * Real.pi) p) < u_S (cm1SectorLog θ_S (p - z')) ∧
      u_S (cm1SectorLog θ_S (p - z')) < u_G (cm1SectorLog θ_top p))
    (hpresent :
      let z' : ℂ := (ζ : ℂ) * Complex.exp ((φ₀ : ℂ) * I)
      let p : ℂ := ((ζ - c₃ * ζ / 24 : ℝ) : ℂ) * Complex.exp ((φ₀ : ℂ) * I)
      ∃ q : M, spatialGraphProjection 0 1 (Y q) = p ∧
        u_S (cm1SectorLog θ_S (p - z')) < Y q 2 ∧
        Y q 2 < u_G (cm1SectorLog θ_top p)) :
    False := by
  set e : ℂ := Complex.exp (((-φ₀ : ℝ) : ℂ) * I)
  have he_norm : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I (-φ₀)
  let L := horizontalAxisRotation e he_norm
  let Y' : M → Fin 3 → ℝ := fun q => L (Y q)
  have hclosed' : IsClosedEmbedding Y' := L.toHomeomorph.isClosedEmbedding.comp hclosed
  have hregY' : ∀ q, RegularImmersionChart Y' (chartAt ℂ q) := fun q z hz => by
    obtain ⟨hsm, hinj⟩ := hregY q z hz
    have hfun : Y' ∘ (chartAt ℂ q).symm = L ∘ (Y ∘ (chartAt ℂ q).symm) := rfl
    refine ⟨by rw [hfun]; exact L.contDiff.contDiffAt.comp z hsm, ?_⟩
    have hfd : fderiv ℝ (Y' ∘ (chartAt ℂ q).symm) z =
        L.toContinuousLinearMap.comp (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) z) := by
      rw [hfun]
      exact (L.hasFDerivAt.comp z (hsm.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hfd]
    exact L.injective.comp hinj
  have hminY' : ∀ q, coordinateMeanCurvature (Y' ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0 := fun q => by
    have hfun : Y' ∘ (chartAt ℂ q).symm = fun w => (0 : Fin 3 → ℝ) + L ((Y ∘ (chartAt ℂ q).symm) w) :=
      funext fun w => (zero_add _).symm
    rw [hfun]
    exact coordinate_minimal_orthogonal_affine L (horizontalAxisRotation_orth he_norm) 0 (hminY q)
  have hproper' : ∀ (c : Fin 3 → ℝ) (ρ : ℝ),
      IsCompact (Y' ⁻¹' {P | ‖coordinateToEuclidean (P - c)‖ ≤ ρ}) := fun c ρ => by
    have heq : Y' ⁻¹' {P | ‖coordinateToEuclidean (P - c)‖ ≤ ρ} =
        ((surfaceCartesianEquiv.symm : (Fin 3 → ℝ) → 𝔼) ∘ Y') ⁻¹' closedBall (coordinateToEuclidean c) ρ := by
      ext q; simp [mem_closedBall, dist_eq_norm, map_sub]; rfl
    rw [heq]
    exact (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp hclosed').isCompact_preimage
      (isCompact_closedBall (coordinateToEuclidean c) ρ)
  let u_G' : ℂ → ℝ := fun w => u_G (w + (φ₀ : ℂ) * I)
  let u_S' : ℂ → ℝ := fun w => u_S (w + (φ₀ : ℂ) * I)
  have hshift_G : ∀ w ∈ almostFlatLogRegion r_G_in r_G_out (α_G - φ₀) m_G,
      w + (φ₀ : ℂ) * I ∈ almostFlatLogRegion r_G_in r_G_out α_G m_G := fun w hw =>
    ⟨by simpa using hw.1, by simpa using hw.2.1,
     by simp; linarith only [hw.2.2.1], by simp; linarith only [hw.2.2.2]⟩
  have hshift_S : ∀ w ∈ almostFlatLogRegion r_S_in r_S_out (α_S - φ₀) m_S,
      w + (φ₀ : ℂ) * I ∈ almostFlatLogRegion r_S_in r_S_out α_S m_S := fun w hw =>
    ⟨by simpa using hw.1, by simpa using hw.2.1,
     by simp; linarith only [hw.2.2.1], by simp; linarith only [hw.2.2.2]⟩
  have hG'_sm : ∀ w ∈ almostFlatLogRegion r_G_in r_G_out (α_G - φ₀) m_G, ContDiffAt ℝ ∞ u_G' w :=
    fun w hw => (hG_sm _ (hshift_G w hw)).comp w (contDiff_id.add contDiff_const |>.contDiffAt)
  have hS'_sm : ∀ w ∈ almostFlatLogRegion r_S_in r_S_out (α_S - φ₀) m_S, ContDiffAt ℝ ∞ u_S' w :=
    fun w hw => (hS_sm _ (hshift_S w hw)).comp w (contDiff_id.add contDiff_const |>.contDiffAt)
  have hG'_gr : ∀ w ∈ almostFlatLogRegion r_G_in r_G_out (α_G - φ₀) m_G,
      fderiv ℝ u_G' w 1 ^ 2 + fderiv ℝ u_G' w I ^ 2 ≤ τ_G ^ 2 * Real.exp (2 * w.re) := fun w hw => by
    have hfd : fderiv ℝ u_G' w = fderiv ℝ u_G (w + (φ₀ : ℂ) * I) := by
      have h1 := ((hG_sm _ (hshift_G w hw)).differentiableAt (by simp)).hasFDerivAt.comp w
        ((hasFDerivAt_id w).add_const ((φ₀ : ℂ) * I))
      simpa only [u_G', Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using h1.fderiv
    rw [hfd]
    simpa only [add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero] using
      hG_gr _ (hshift_G w hw)
  have hS'_gr : ∀ w ∈ almostFlatLogRegion r_S_in r_S_out (α_S - φ₀) m_S,
      fderiv ℝ u_S' w 1 ^ 2 + fderiv ℝ u_S' w I ^ 2 ≤ τ_S ^ 2 * Real.exp (2 * w.re) := fun w hw => by
    have hfd : fderiv ℝ u_S' w = fderiv ℝ u_S (w + (φ₀ : ℂ) * I) := by
      have h1 := ((hS_sm _ (hshift_S w hw)).differentiableAt (by simp)).hasFDerivAt.comp w
        ((hasFDerivAt_id w).add_const ((φ₀ : ℂ) * I))
      simpa only [u_S', Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using h1.fderiv
    rw [hfd]
    simpa only [add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero] using
      hS_gr _ (hshift_S w hw)
  have hrot_exp : ∀ w : ℂ, e * Complex.exp (w + (φ₀ : ℂ) * I) = Complex.exp w := fun w => by
    dsimp only [e]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have havoid_G' : ∀ w ∈ almostFlatLogRegion r_G_in r_G_out (α_G - φ₀) m_G, ∀ q : M,
      Y' q ≠ logarithmicGraph u_G' w := by
    intro w hw q heq
    apply havoid_G (w + (φ₀ : ℂ) * I) (hshift_G w hw) q
    apply L.injective
    change Y' q = L (logarithmicGraph u_G (w + (φ₀ : ℂ) * I))
    rw [heq]
    have hproj : spatialGraphProjection 0 1 (L (logarithmicGraph u_G (w + (φ₀ : ℂ) * I))) = Complex.exp w := by
      rw [horizontalAxisRotation_proj, show spatialGraphProjection 0 1 (logarithmicGraph u_G (w + (φ₀ : ℂ) * I)) =
        Complex.exp (w + (φ₀ : ℂ) * I) by apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph],
        hrot_exp]
    ext j; fin_cases j
    · simpa [spatialGraphProjection, logarithmicGraph] using (congrArg Complex.re hproj).symm
    · simpa [spatialGraphProjection, logarithmicGraph] using (congrArg Complex.im hproj).symm
    · change logarithmicGraph u_G' w 2 = L (logarithmicGraph u_G (w + (φ₀ : ℂ) * I)) 2
      dsimp only [L]; rw [horizontalAxisRotation_z]
      simp only [logarithmicGraph, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, u_G']
  have havoid_S' : ∀ w ∈ almostFlatLogRegion r_S_in r_S_out (α_S - φ₀) m_S, ∀ q : M,
      Y' q ≠ ![(ζ : ℝ), 0, 0] + logarithmicGraph u_S' w := by
    intro w hw q heq
    apply havoid_S (w + (φ₀ : ℂ) * I) (hshift_S w hw) q
    apply L.injective
    change Y' q = L (![((ζ : ℂ) * Complex.exp ((φ₀ : ℂ) * I)).re,
      ((ζ : ℂ) * Complex.exp ((φ₀ : ℂ) * I)).im, 0] + logarithmicGraph u_S (w + (φ₀ : ℂ) * I))
    rw [heq]
    have hproj : spatialGraphProjection 0 1 (L (![((ζ : ℂ) * Complex.exp ((φ₀ : ℂ) * I)).re,
        ((ζ : ℂ) * Complex.exp ((φ₀ : ℂ) * I)).im, 0] + logarithmicGraph u_S (w + (φ₀ : ℂ) * I))) =
        (ζ : ℂ) + Complex.exp w := by
      rw [horizontalAxisRotation_proj, map_add, mul_add]
      have hp1 : spatialGraphProjection 0 1 ![((ζ : ℂ) * Complex.exp ((φ₀ : ℂ) * I)).re,
          ((ζ : ℂ) * Complex.exp ((φ₀ : ℂ) * I)).im, 0] = (ζ : ℂ) * Complex.exp ((φ₀ : ℂ) * I) := by
        apply Complex.ext <;> simp [spatialGraphProjection]
      have hp2 : spatialGraphProjection 0 1 (logarithmicGraph u_S (w + (φ₀ : ℂ) * I)) =
          Complex.exp (w + (φ₀ : ℂ) * I) := by
        apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
      rw [hp1, hp2, hrot_exp]
      have hez : e * ((ζ : ℂ) * Complex.exp ((φ₀ : ℂ) * I)) = (ζ : ℂ) := by
        dsimp only [e]; rw [mul_left_comm, ← Complex.exp_add]; push_cast
        rw [show -(φ₀ : ℂ) * I + (φ₀ : ℂ) * I = 0 by ring, Complex.exp_zero, mul_one]
      rw [hez]
    ext j; fin_cases j
    · simpa [spatialGraphProjection, logarithmicGraph] using (congrArg Complex.re hproj).symm
    · simpa [spatialGraphProjection, logarithmicGraph] using (congrArg Complex.im hproj).symm
    · change (![(ζ : ℝ), 0, 0] + logarithmicGraph u_S' w) 2 =
        L (![((ζ : ℂ) * Complex.exp ((φ₀ : ℂ) * I)).re,
          ((ζ : ℂ) * Complex.exp ((φ₀ : ℂ) * I)).im, 0] + logarithmicGraph u_S (w + (φ₀ : ℂ) * I)) 2
      dsimp only [L]; rw [horizontalAxisRotation_z]
      simp only [Pi.add_apply, logarithmicGraph, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, u_S']
  have hlog_shift : ∀ (θ : ℝ) (z : ℂ),
      cm1SectorLog (θ - φ₀) z + (φ₀ : ℂ) * I = cm1SectorLog θ (z * Complex.exp ((φ₀ : ℂ) * I)) := fun θ z => by
    unfold cm1SectorLog
    have h1 : z * Complex.exp ((φ₀ : ℂ) * I) * Complex.exp (-((θ : ℂ) * I)) =
        z * Complex.exp (-(((θ - φ₀ : ℝ) : ℂ) * I)) := by
      rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [h1]; push_cast; ring
  have hθtop'_exp : Complex.exp (((θ_top - φ₀ : ℝ) : ℂ) * I) = 1 := by
    rw [show ((θ_top - φ₀ : ℝ) : ℂ) * I = (θ_top : ℂ) * I - (φ₀ : ℂ) * I by push_cast; ring,
      Complex.exp_sub, hθtop_exp, div_self (Complex.exp_ne_zero _)]
  have hθS'_exp : Complex.exp (((θ_S - φ₀ : ℝ) : ℂ) * I) = -1 := by
    rw [show ((θ_S - φ₀ : ℝ) : ℂ) * I = (θ_S : ℂ) * I - (φ₀ : ℂ) * I by push_cast; ring,
      Complex.exp_sub, hθS_exp, neg_div, div_self (Complex.exp_ne_zero _)]
  have hsand' :
      let p' : ℂ := ((ζ - c₃ * ζ / 24 : ℝ) : ℂ)
      u_G' (cm1SectorLog ((θ_top - φ₀) + 2 * Real.pi) p') < u_S' (cm1SectorLog (θ_S - φ₀) (p' - (ζ : ℂ))) ∧
      u_S' (cm1SectorLog (θ_S - φ₀) (p' - (ζ : ℂ))) < u_G' (cm1SectorLog (θ_top - φ₀) p') := by
    dsimp only [u_G', u_S']
    have h1 : (θ_top - φ₀) + 2 * Real.pi = (θ_top + 2 * Real.pi) - φ₀ := by ring
    rw [h1, hlog_shift, hlog_shift, hlog_shift, sub_mul]
    exact hsandwich
  have hpres' :
      let p' : ℂ := ((ζ - c₃ * ζ / 24 : ℝ) : ℂ)
      ∃ q : M, spatialGraphProjection 0 1 (Y' q) = p' ∧
        u_S' (cm1SectorLog (θ_S - φ₀) (p' - (ζ : ℂ))) < Y' q 2 ∧
        Y' q 2 < u_G' (cm1SectorLog (θ_top - φ₀) p') := by
    obtain ⟨q, hq_proj, hq_lo, hq_hi⟩ := hpresent
    refine ⟨q, ?_, ?_, ?_⟩
    · dsimp only [Y']; rw [horizontalAxisRotation_proj, hq_proj]
      dsimp only [e]; rw [mul_left_comm, ← Complex.exp_add]; push_cast
      rw [show -(φ₀ : ℂ) * I + (φ₀ : ℂ) * I = 0 by ring, Complex.exp_zero, mul_one]
    · dsimp only [u_S', Y']; rw [horizontalAxisRotation_z, hlog_shift, sub_mul]; exact hq_lo
    · dsimp only [u_G', Y']; rw [horizontalAxisRotation_z, hlog_shift]; exact hq_hi
  exact cm1_thm03_p7_rerouting_loop_normalized hclosed'.continuous hregY' hminY' hproper'
    hc₃pos hc₃le hζ hd₃r₀ hinner hrGin hrGin_le hrGout hτG0 hτG hG'_sm hG'_gr
    hθtop'_exp (by linarith only [hθtop_lo]) (by linarith only [hθtop_hi])
    hrSin hrSin_le hrSout hτS0 hτS hS'_sm hS'_gr
    hθS'_exp (by linarith only [hθS_lo]) (by linarith only [hθS_hi])
    havoid_G' havoid_S' hsand' hpres'

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_thm03_p7_rerouting_loop_normalized
#print axioms TwoAxisHelicoid.cm1_thm03_p7_rerouting_loop
