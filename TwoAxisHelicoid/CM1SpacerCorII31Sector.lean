import TwoAxisHelicoid.CM1SpacerCorII37
import TwoAxisHelicoid.TubeTrappedHandoff
import TwoAxisHelicoid.ImmersedParameterCurvatureScale
import TwoAxisHelicoid.CM1GraphCurvature

/-!
# Node H5 Sector Walls, Pinch-Free Handoff, Harnack Gap & ChartTilt Upgrade (`CM1SpacerCorII31Sector`)

Provides the sector-level analytic and geometric engine for `CM1SpacerCorII31`:

1. Public polar-sector / ray-strip geometry (`cm1_sectorLog_*`, `cm1_polarSector_*`, `cm1RayStrip`).
2. `cm1_horizontal_section_smooth_and_grad_of_chartTilt`: upgrades any continuous horizontal
   section `φ` on an open set `W` with `ChartTilt ... spacerKappa` to `C^∞` smoothness,
   `MinimalGraphEquation`, gradient norm `≤ spacerKappaPrime`, and `chartCurvatureScale = surfaceCurvatureScale`.
3. `cm1_spacer_two_walls_harnack_on_sector`: extracts single-valued lower/upper wall functions
   `(u₁, u₃)` on `cm1PolarSector (R₂ / 4) (2 * w_ext * R₂) θ_mid (π / 3)`, propagates
   `TrappedPresence` from `(r₂, r_E)` to `k₀ = (17/20) * R₂ * e^{i θ_mid}` via `f6_walls_pinch_free`
   and `f6_walls_pinch_free_handoff`, and applies `spacer_corII31_walls_harnack_gap` at
   `R₂_h = (4/5) * R₂`, `w_h = (3/2) * w_ext` to bound `u₃ - u₁` across `[(16/25) R₂, (3/2) w_ext R₂]`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter MeasureTheory Metric Topology Manifold Bundle InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
  DifferentialGeometry.Topology Riemannian
open scoped ContDiff Topology Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Polar-sector helpers and the rotated convex ray strip `cm1RayStrip` -/

theorem cm1_norm_rot (θ₀ : ℝ) (z : ℂ) :
    ‖z * Complex.exp (-((θ₀ : ℂ) * I))‖ = ‖z‖ := by
  rw [norm_mul, show -((θ₀ : ℂ) * I) = ((-θ₀ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

theorem cm1_sectorLog_re (θ₀ : ℝ) (z : ℂ) :
    (cm1SectorLog θ₀ z).re = Real.log ‖z‖ := by
  unfold cm1SectorLog
  rw [add_re, Complex.log_re, cm1_norm_rot]; simp

theorem cm1_sectorLog_im (θ₀ : ℝ) (z : ℂ) :
    (cm1SectorLog θ₀ z).im = θ₀ + Complex.arg (z * Complex.exp (-((θ₀ : ℂ) * I))) := by
  unfold cm1SectorLog
  rw [add_im, Complex.log_im]; simp [add_comm]

theorem cm1_sectorLog_exp {θ₀ : ℝ} {z : ℂ}
    (hre : 0 < (z * Complex.exp (-((θ₀ : ℂ) * I))).re) :
    Complex.exp (cm1SectorLog θ₀ z) = z := by
  have hne : z * Complex.exp (-((θ₀ : ℂ) * I)) ≠ 0 := fun h0 => by
    rw [h0, zero_re] at hre; exact lt_irrefl 0 hre
  unfold cm1SectorLog
  rw [Complex.exp_add, Complex.exp_log hne, mul_assoc, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, mul_one]

theorem cm1_sectorLog_hasFDerivAt {θ₀ : ℝ} {z : ℂ}
    (hre : 0 < (z * Complex.exp (-((θ₀ : ℂ) * I))).re) :
    HasFDerivAt (cm1SectorLog θ₀)
      ((ContinuousLinearMap.toSpanSingleton ℂ z⁻¹).restrictScalars ℝ) z := by
  let e : ℂ := Complex.exp (-((θ₀ : ℂ) * I))
  have he_ne : e ≠ 0 := Complex.exp_ne_zero _
  have hslit : z * e ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  have hlog : HasFDerivAt Complex.log
      ((ContinuousLinearMap.toSpanSingleton ℂ (z * e)⁻¹).restrictScalars ℝ) (z * e) :=
    (Complex.hasDerivAt_log hslit).hasFDerivAt.restrictScalars ℝ
  let L_e : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.toSpanSingleton ℂ e).restrictScalars ℝ
  have hcomp := (hlog.comp z L_e.hasFDerivAt).add_const ((θ₀ : ℂ) * I)
  have hL : (ContinuousLinearMap.toSpanSingleton ℂ z⁻¹).restrictScalars ℝ =
      ((ContinuousLinearMap.toSpanSingleton ℂ (z * e)⁻¹).restrictScalars ℝ).comp L_e := by
    ext d; change d * z⁻¹ = (d * e) * (z * e)⁻¹; field_simp [he_ne]
  rw [hL]; exact hcomp

theorem cm1_sectorLog_contDiffAt {θ₀ : ℝ} {z : ℂ}
    (hre : 0 < (z * Complex.exp (-((θ₀ : ℂ) * I))).re) :
    ContDiffAt ℝ ∞ (cm1SectorLog θ₀) z := by
  let e : ℂ := Complex.exp (-((θ₀ : ℂ) * I))
  have hslit : z * e ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  have hlog : ContDiffAt ℝ ∞ Complex.log (z * e) :=
    ((analyticAt_id (𝕜 := ℂ) (z := z * e)).clog hslit).contDiffAt.restrict_scalars ℝ
  exact (hlog.comp z (contDiffAt_id.mul contDiffAt_const)).add contDiffAt_const

theorem cm1_polarSector_isOpen (r_lo r_hi θ₀ β : ℝ) :
    IsOpen (cm1PolarSector r_lo r_hi θ₀ β) := by
  rw [Metric.isOpen_iff]
  intro z hz
  have hre_open : IsOpen {w : ℂ | 0 < (w * Complex.exp (-((θ₀ : ℂ) * I))).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.mul continuous_const))
  have hnorm_open : IsOpen {w : ℂ | r_lo < ‖w‖ ∧ ‖w‖ < r_hi} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hslit : z * Complex.exp (-((θ₀ : ℂ) * I)) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hz.2.2.1)
  have hrot_cont : ContinuousAt (fun w : ℂ => w * Complex.exp (-((θ₀ : ℂ) * I))) z :=
    (continuous_id.mul continuous_const).continuousAt
  have harg_cont : ContinuousAt (fun w : ℂ => |Complex.arg (w * Complex.exp (-((θ₀ : ℂ) * I)))|) z :=
    continuous_abs.continuousAt.comp
      ((Complex.continuousAt_arg hslit).comp (f := fun w : ℂ => w * Complex.exp (-((θ₀ : ℂ) * I))) hrot_cont)
  have hnhds : cm1PolarSector r_lo r_hi θ₀ β ∈ 𝓝 z := by
    have h1 := hnorm_open.mem_nhds ⟨hz.1, hz.2.1⟩
    have h2 := hre_open.mem_nhds hz.2.2.1
    have h3 : {w : ℂ | |Complex.arg (w * Complex.exp (-((θ₀ : ℂ) * I)))| < β} ∈ 𝓝 z :=
      harg_cont.preimage_mem_nhds ((isOpen_lt continuous_id continuous_const).mem_nhds hz.2.2.2)
    filter_upwards [h1, h2, h3] with w hw1 hw2 hw3
    exact ⟨hw1.1, hw1.2, hw2, hw3⟩
  exact Metric.mem_nhds_iff.mp hnhds

theorem cm1_polarSector_isPreconnected {r_lo r_hi θ₀ β : ℝ}
    (hr_lo : 0 < r_lo) (hβ_pos : 0 < β) (hβ_le : β ≤ Real.pi / 2) :
    IsPreconnected (cm1PolarSector r_lo r_hi θ₀ β) := by
  let R : Set (ℝ × ℝ) := Ioo (Real.log r_lo) (Real.log r_hi) ×ˢ Ioo (-β) β
  let f : ℝ × ℝ → ℂ := fun p => Complex.exp ((p.1 : ℂ) + ((θ₀ + p.2 : ℝ) : ℂ) * I)
  have hconv : Convex ℝ R := (convex_Ioo _ _).prod (convex_Ioo _ _)
  have hcont : Continuous f := Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp (continuous_const.add continuous_snd)).mul continuous_const))
  by_cases hlt : r_lo < r_hi
  · have hr_hi : 0 < r_hi := hr_lo.trans hlt
    have himg' : f '' R = cm1PolarSector r_lo r_hi θ₀ β := by
      ext z; constructor
      · rintro ⟨⟨t, φ⟩, ⟨⟨ht1, ht2⟩, ⟨hφ1, hφ2⟩⟩, rfl⟩
        have hnorm : ‖f (t, φ)‖ = Real.exp t := by dsimp only [f]; rw [Complex.norm_exp]; simp
        have hrot : f (t, φ) * Complex.exp (-((θ₀ : ℂ) * I)) =
            ((Real.exp t : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * I) := by
          dsimp only [f]; rw [← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
          congr 1; push_cast; ring
        have hre : (f (t, φ) * Complex.exp (-((θ₀ : ℂ) * I))).re = Real.exp t * Real.cos φ := by
          rw [hrot, mul_re, ofReal_re, ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
        have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        have harg : Complex.arg (f (t, φ) * Complex.exp (-((θ₀ : ℂ) * I))) = φ := by
          rw [hrot, Complex.arg_real_mul _ (Real.exp_pos t), Complex.exp_mul_I,
            Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
        exact ⟨by rw [hnorm]; exact (Real.exp_log hr_lo).symm ▸ Real.exp_lt_exp.mpr ht1,
          by rw [hnorm]; exact (Real.exp_log hr_hi).symm ▸ Real.exp_lt_exp.mpr ht2,
          by rw [hre]; exact mul_pos (Real.exp_pos t) hcos,
          by rw [harg, abs_lt]; exact ⟨hφ1, hφ2⟩⟩
      · intro hz
        have hz_pos : 0 < ‖z‖ := hr_lo.trans hz.1
        refine ⟨(Real.log ‖z‖, Complex.arg (z * Complex.exp (-((θ₀ : ℂ) * I)))),
          ⟨⟨Real.log_lt_log hr_lo hz.1, Real.log_lt_log hz_pos hz.2.1⟩, abs_lt.mp hz.2.2.2⟩, ?_⟩
        have hEq : ((Real.log ‖z‖ : ℝ) : ℂ) +
            ((θ₀ + Complex.arg (z * Complex.exp (-((θ₀ : ℂ) * I))) : ℝ) : ℂ) * I =
            cm1SectorLog θ₀ z := by
          apply Complex.ext <;> simp [cm1_sectorLog_re, cm1_sectorLog_im]
        dsimp only [f]; rw [hEq, cm1_sectorLog_exp hz.2.2.1]
    rw [← himg']; exact hconv.isPreconnected.image f hcont.continuousOn
  · have hempty : cm1PolarSector r_lo r_hi θ₀ β = ∅ := by
      ext z; simp only [mem_empty_iff_false, iff_false]; intro hz; linarith [hz.1, hz.2.1]
    rw [hempty]; exact isPreconnected_empty

theorem cm1_polarSector_closedBall_subset {r_lo r_hi θ₀ β_in β_out c : ℝ}
    (hc0 : 0 ≤ c) (hc : c ≤ 1 / 8) (hβ_hi : β_in + 2 * c ≤ β_out) (hβ_pi : β_out ≤ Real.pi / 2)
    {z : ℂ} (hz : z ∈ cm1PolarSector (r_lo / (1 - c)) (r_hi / (1 + c)) θ₀ β_in) :
    closedBall z (c * ‖z‖) ⊆ cm1PolarSector r_lo r_hi θ₀ β_out := by
  intro w hw
  rw [mem_closedBall, dist_eq_norm] at hw
  have h1mc : 0 < 1 - c := by linarith
  have h1pc : 0 < 1 + c := by linarith
  have hw_lo : r_lo < ‖w‖ := by
    have htri := norm_sub_norm_le z w; rw [norm_sub_rev] at htri
    have hz_lo : r_lo < (1 - c) * ‖z‖ := by have := (div_lt_iff₀ h1mc).mp hz.1; linarith
    linarith
  have hw_hi : ‖w‖ < r_hi := by
    have htri := norm_sub_norm_le w z
    have hz_hi : (1 + c) * ‖z‖ < r_hi := by have := (lt_div_iff₀ h1pc).mp hz.2.1; linarith
    linarith
  -- Angle shift for `w' = w * e^{-iθ₀}` relative to `z' = z * e^{-iθ₀}`.
  let z' : ℂ := z * Complex.exp (-((θ₀ : ℂ) * I))
  let w' : ℂ := w * Complex.exp (-((θ₀ : ℂ) * I))
  have hz'_ne : z' ≠ 0 := fun h0 => by have := hz.2.2.1; rw [show z * Complex.exp (-((θ₀ : ℂ) * I)) = 0 from h0, zero_re] at this; exact lt_irrefl 0 this
  have hz'_pos : 0 < ‖z'‖ := norm_pos_iff.mpr hz'_ne
  have hdist' : ‖w' - z'‖ ≤ c * ‖z'‖ := by
    have hsub : w' - z' = (w - z) * Complex.exp (-((θ₀ : ℂ) * I)) := by dsimp [w', z']; ring
    rw [hsub, cm1_norm_rot, show ‖z'‖ = ‖z‖ from cm1_norm_rot θ₀ z]; exact hw
  set q : ℂ := w' / z'
  have hq_sub : ‖q - 1‖ ≤ c := by
    have heq : q - 1 = (w' - z') / z' := by dsimp only [q]; field_simp [hz'_ne]
    rw [heq, norm_div, div_le_iff₀ hz'_pos]; exact hdist'
  have hq_re : 1 - c ≤ q.re := by
    have h1 := (abs_le.mp ((abs_re_le_norm (q - 1)).trans hq_sub)).1
    simp only [sub_re, one_re] at h1; linarith
  have hq_re_pos : 0 < q.re := by linarith
  have hq_ne : q ≠ 0 := fun h0 => by rw [h0, zero_re] at hq_re_pos; exact lt_irrefl 0 hq_re_pos
  have hq_norm : 1 - c ≤ ‖q‖ := hq_re.trans (Complex.re_le_norm q)
  have hq_im : |q.im| ≤ c := by
    have h1 := (abs_im_le_norm (q - 1)).trans hq_sub
    simpa only [sub_im, one_im, sub_zero] using h1
  have hq_arg_lt : |Complex.arg q| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hq_re_pos)
  have hsin_q : Real.sin |Complex.arg q| ≤ c / (1 - c) := by
    have hsin_eq : Real.sin |Complex.arg q| = |q.im| / ‖q‖ := by
      have h1 : |Real.sin (Complex.arg q)| = |q.im| / ‖q‖ := by
        rw [Complex.sin_arg, abs_div, abs_of_pos (norm_pos_iff.mpr hq_ne)]
      rw [← h1]
      rcases le_total 0 (Complex.arg q) with hge | hle
      · rw [abs_of_nonneg hge,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hge
            (by linarith [(abs_lt.mp hq_arg_lt).2, Real.pi_pos]))]
      · rw [abs_of_nonpos hle, Real.sin_neg,
          abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le hle
            (by linarith [(abs_lt.mp hq_arg_lt).1, Real.pi_pos]))]
    rw [hsin_eq]; exact div_le_div₀ hc0 hq_im h1mc hq_norm
  have hq_arg_le : |Complex.arg q| ≤ 2 * c := by
    by_cases hc_zero : c = 0
    · subst hc_zero; have hq1 : q = 1 := sub_eq_zero.mp (norm_le_zero_iff.mp hq_sub)
      rw [hq1, Complex.arg_one, abs_zero]; norm_num
    have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_zero)
    have hsin_2c : c / (1 - c) < Real.sin (2 * c) := by
      have h1 := Real.sin_gt_sub_cube (by linarith : 0 < 2 * c)
      have hsq : c ^ 2 ≤ c / 8 := by nlinarith only [hc_pos, hc]
      have hcube : (2 * c) ^ 3 ≤ c / 8 := by
        have : (2 * c) ^ 3 = 8 * c * c ^ 2 := by ring
        nlinarith only [this, hsq, hc_pos, hc]
      have h2 : c / (1 - c) < 2 * c - (2 * c) ^ 3 / 6 := by
        rw [div_lt_iff₀ h1mc]; nlinarith only [hc_pos, hc, hcube]
      linarith only [h1, h2]
    by_contra hgt; push Not at hgt
    have hmono := Real.strictMonoOn_sin
      (⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩ :
        2 * c ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
      ⟨by linarith [abs_nonneg (Complex.arg q), Real.pi_pos], hq_arg_lt.le⟩ hgt
    linarith only [hmono, hsin_2c, hsin_q]
  have hw'_eq : w' = q * z' := by dsimp only [q]; field_simp [hz'_ne]
  have hsum_lt : |Complex.arg q + Complex.arg z'| < β_in + 2 * c :=
    (abs_add_le _ _).trans_lt (by linarith [hz.2.2.2])
  have hsum_Ioc : Complex.arg q + Complex.arg z' ∈ Ioc (-Real.pi) Real.pi := by
    obtain ⟨h1, h2⟩ := abs_lt.mp hsum_lt
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have harg_w' : Complex.arg w' = Complex.arg q + Complex.arg z' := by
    rw [hw'_eq]; exact Complex.arg_mul hq_ne hz'_ne hsum_Ioc
  have hw'_arg_lt : |Complex.arg w'| < β_out := by rw [harg_w']; exact hsum_lt.trans_le hβ_hi
  have hw'_re_pos : 0 < w'.re := by
    have hw'_ne : w' ≠ 0 := by rw [hw'_eq]; exact mul_ne_zero hq_ne hz'_ne
    have hcos : 0 < Real.cos (Complex.arg w') := Real.cos_pos_of_mem_Ioo (abs_lt.mp (hw'_arg_lt.trans_le hβ_pi))
    have h2 : w'.re = ‖w'‖ * Real.cos (Complex.arg w') := by
      rw [Complex.cos_arg hw'_ne, mul_div_cancel₀ _ (norm_pos_iff.mpr hw'_ne).ne']
    rw [h2]; exact mul_pos (norm_pos_iff.mpr hw'_ne) hcos
  exact ⟨hw_lo, hw_hi, hw'_re_pos, hw'_arg_lt⟩

/-- Rotated compact convex strip around ray `θ₀` covering radii `[(41/50) R₂, (4/3) w_ext R₂]`
with transverse half-width `R₂ / 8`. -/
def cm1RayStrip (R₂ w_ext θ₀ : ℝ) : Set ℂ :=
  (fun p : ℝ × ℝ => ((p.1 : ℂ) + (p.2 : ℂ) * I) * Complex.exp ((θ₀ : ℂ) * I)) ''
    (Icc ((41 / 50 : ℝ) * R₂) ((4 / 3 : ℝ) * w_ext * R₂) ×ˢ Icc (-(R₂ / 8)) (R₂ / 8))

theorem cm1RayStrip_mem_iff {R₂ w_ext θ₀ : ℝ} {z : ℂ} :
    z ∈ cm1RayStrip R₂ w_ext θ₀ ↔
      (z * Complex.exp (-((θ₀ : ℂ) * I))).re ∈ Icc ((41 / 50 : ℝ) * R₂) ((4 / 3 : ℝ) * w_ext * R₂) ∧
      (z * Complex.exp (-((θ₀ : ℂ) * I))).im ∈ Icc (-(R₂ / 8)) (R₂ / 8) := by
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    have hrot : (((x : ℂ) + (y : ℂ) * I) * Complex.exp ((θ₀ : ℂ) * I)) *
        Complex.exp (-((θ₀ : ℂ) * I)) = (x : ℂ) + (y : ℂ) * I := by
      rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    rw [hrot]; simpa using And.intro hx hy
  · intro ⟨hre, him⟩
    set w := z * Complex.exp (-((θ₀ : ℂ) * I))
    refine ⟨(w.re, w.im), ⟨hre, him⟩, ?_⟩
    dsimp only
    rw [Complex.re_add_im w]; dsimp only [w]
    rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

theorem cm1RayStrip_convex (R₂ w_ext θ₀ : ℝ) : Convex ℝ (cm1RayStrip R₂ w_ext θ₀) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [cm1RayStrip_mem_iff] at hz₁ hz₂ ⊢
  have hmul : (a • z₁ + b • z₂) * Complex.exp (-((θ₀ : ℂ) * I)) =
      a • (z₁ * Complex.exp (-((θ₀ : ℂ) * I))) + b • (z₂ * Complex.exp (-((θ₀ : ℂ) * I))) := by
    simp only [Complex.real_smul]; ring
  rw [hmul]
  have hre_eq : (a • (z₁ * Complex.exp (-((θ₀ : ℂ) * I))) + b • (z₂ * Complex.exp (-((θ₀ : ℂ) * I)))).re =
      a • (z₁ * Complex.exp (-((θ₀ : ℂ) * I))).re + b • (z₂ * Complex.exp (-((θ₀ : ℂ) * I))).re := by
    simp [Complex.real_smul]
  have him_eq : (a • (z₁ * Complex.exp (-((θ₀ : ℂ) * I))) + b • (z₂ * Complex.exp (-((θ₀ : ℂ) * I)))).im =
      a • (z₁ * Complex.exp (-((θ₀ : ℂ) * I))).im + b • (z₂ * Complex.exp (-((θ₀ : ℂ) * I))).im := by
    simp [Complex.real_smul]
  rw [hre_eq, him_eq]
  exact ⟨(convex_Icc _ _) hz₁.1 hz₂.1 ha hb hab, (convex_Icc _ _) hz₁.2 hz₂.2 ha hb hab⟩

theorem cm1RayStrip_isBounded (R₂ w_ext θ₀ : ℝ) : Bornology.IsBounded (cm1RayStrip R₂ w_ext θ₀) := by
  have hcomp : IsCompact (cm1RayStrip R₂ w_ext θ₀) :=
    (isCompact_Icc.prod isCompact_Icc).image
      (((Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).mul continuous_const)
  exact hcomp.isBounded

theorem cm1RayStrip_anchor_ball_sub {R₂ w_ext θ₀ : ℝ} (hR₂ : 0 < R₂) (hw : 8 < w_ext) :
    closedBall (((17 / 20 : ℝ) * R₂ : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) (R₂ / 40) ⊆
      cm1RayStrip R₂ w_ext θ₀ := by
  intro z hz
  rw [mem_closedBall, dist_eq_norm] at hz
  rw [cm1RayStrip_mem_iff]
  set w := z * Complex.exp (-((θ₀ : ℂ) * I))
  have hsub : w - ((17 / 20 : ℝ) * R₂ : ℂ) =
      (z - ((17 / 20 : ℝ) * R₂ : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) * Complex.exp (-((θ₀ : ℂ) * I)) := by
    dsimp only [w]; rw [sub_mul, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hnorm : ‖w - ((17 / 20 : ℝ) * R₂ : ℂ)‖ ≤ R₂ / 40 := by
    rw [hsub, cm1_norm_rot]; exact hz
  have hre := abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm)
  have him := abs_le.mp ((Complex.abs_im_le_norm _).trans hnorm)
  have hcre : (((17 / 20 : ℝ) * R₂ : ℂ)).re = (17 / 20 : ℝ) * R₂ := by norm_cast
  have hcim : (((17 / 20 : ℝ) * R₂ : ℂ)).im = 0 := by norm_cast
  rw [sub_re, hcre] at hre
  rw [sub_im, hcim, sub_zero] at him
  exact ⟨⟨by linarith, by nlinarith⟩, ⟨by linarith, by linarith⟩⟩

theorem cm1RayStrip_thickening_sub_sector {R₂ w_ext θ₀ : ℝ} (hR₂ : 0 < R₂) (hw : 8 < w_ext) :
    thickening (spacerRS (R₂ / 15)) (cm1RayStrip R₂ w_ext θ₀) ⊆
      cm1PolarSector ((4 / 5 : ℝ) * R₂) ((3 / 2 : ℝ) * w_ext * R₂) θ₀ (Real.pi / 6) := by
  have hrs_le : spacerRS (R₂ / 15) < R₂ / 1000 := by
    have hC : 1 ≤ universalStableCurvatureConstant := universalStableCurvatureConstant_ge_one
    unfold spacerRS spacerRho
    have h1 : R₂ / 15 / universalStableCurvatureConstant ≤ R₂ / 15 :=
      div_le_self (by positivity) hC
    nlinarith
  intro z hz
  obtain ⟨y, hy_strip, hzy⟩ := Metric.mem_thickening_iff.mp hz
  rw [cm1RayStrip_mem_iff] at hy_strip
  set w := z * Complex.exp (-((θ₀ : ℂ) * I))
  set wy := y * Complex.exp (-((θ₀ : ℂ) * I))
  have hdiff : ‖w - wy‖ < R₂ / 1000 := by
    have h1 : w - wy = (z - y) * Complex.exp (-((θ₀ : ℂ) * I)) := by dsimp [w, wy]; ring
    rw [h1, cm1_norm_rot]; exact (dist_eq_norm z y ▸ hzy).trans hrs_le
  have hre_d := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hdiff)
  have him_d := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hdiff)
  simp only [sub_re, sub_im] at hre_d him_d
  have hw_re_lo : (4 / 5 : ℝ) * R₂ < w.re := by linarith [hy_strip.1.1, hre_d.1]
  have hw_re_hi : w.re < (4 / 3 : ℝ) * w_ext * R₂ + R₂ / 1000 := by linarith [hy_strip.1.2, hre_d.2]
  have hw_im_le : |w.im| ≤ R₂ / 8 + R₂ / 1000 := abs_le.mpr ⟨by linarith [hy_strip.2.1, him_d.1], by linarith [hy_strip.2.2, him_d.2]⟩
  have hw_norm_eq : ‖w‖ = ‖z‖ := cm1_norm_rot θ₀ z
  have hz_lo : (4 / 5 : ℝ) * R₂ < ‖z‖ := by
    rw [← hw_norm_eq]; exact hw_re_lo.trans_le (Complex.re_le_norm w)
  have hz_hi : ‖z‖ < (3 / 2 : ℝ) * w_ext * R₂ := by
    rw [← hw_norm_eq]
    have h1 : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
    rw [abs_of_pos (by linarith)] at h1
    nlinarith only [h1, hw_re_hi, hw_im_le, hw, hR₂]
  have hw_re_pos : 0 < w.re := by linarith
  have hw_ne : w ≠ 0 := fun h0 => by rw [h0, zero_re] at hw_re_pos; exact lt_irrefl 0 hw_re_pos
  have hw_arg_lt : |Complex.arg w| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re_pos)
  have hsin_lt : Real.sin |Complex.arg w| < Real.sin (Real.pi / 6) := by
    have hsin_eq : Real.sin |Complex.arg w| = |w.im| / ‖w‖ := by
      have h1 : |Real.sin (Complex.arg w)| = |w.im| / ‖w‖ := by
        rw [Complex.sin_arg, abs_div, abs_of_pos (norm_pos_iff.mpr hw_ne)]
      rw [← h1]
      rcases le_total 0 (Complex.arg w) with hge | hle
      · rw [abs_of_nonneg hge,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hge (by linarith [(abs_lt.mp hw_arg_lt).2, Real.pi_pos]))]
      · rw [abs_of_nonpos hle, Real.sin_neg,
          abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (by linarith [(abs_lt.mp hw_arg_lt).1, Real.pi_pos]))]
    rw [hsin_eq, Real.sin_pi_div_six, div_lt_iff₀ (norm_pos_iff.mpr hw_ne)]
    have hnorm_ge : (4 / 5 : ℝ) * R₂ < ‖w‖ := by rw [hw_norm_eq]; exact hz_lo
    linarith
  have hw_arg_pi6 : |Complex.arg w| < Real.pi / 6 := by
    by_contra hge; push Not at hge
    have hmono := Real.strictMonoOn_sin.monotoneOn
      (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ : Real.pi / 6 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
      ⟨by linarith [abs_nonneg (Complex.arg w), Real.pi_pos], hw_arg_lt.le⟩ hge
    linarith
  exact ⟨hz_lo, hz_hi, hw_re_pos, hw_arg_pi6⟩

/-! ## 2. Smoothness, minimality, `spacerKappaPrime` gradient, and curvature from `ChartTilt` -/

/-- Germ invariance of `chartCurvatureScale` for minimal regular immersions on an open set `W`. -/
theorem cm1_chartCurvatureScale_congr {X₁ X₂ : ℂ → Fin 3 → ℝ} {W : Set ℂ} {z : ℂ}
    (hW : IsOpen W) (hz : z ∈ W) (hgerm : X₁ =ᶠ[𝓝 z] X₂)
    (hreg₁ : ∀ w ∈ W, ContDiffAt ℝ ∞ X₁ w ∧ Function.Injective (fderiv ℝ X₁ w))
    (hreg₂ : ∀ w ∈ W, ContDiffAt ℝ ∞ X₂ w ∧ Function.Injective (fderiv ℝ X₂ w))
    (hmin₁ : coordinateMeanCurvature X₁ z = 0)
    (hmin₂ : coordinateMeanCurvature X₂ z = 0) :
    chartCurvatureScale X₁ z = chartCurvatureScale X₂ z := by
  have h1 := local_minimal_normal_derivative_length hW hreg₁ hz hmin₁ (1 : ℂ)
  have h2 := local_minimal_normal_derivative_length hW hreg₂ hz hmin₂ (1 : ℂ)
  have hnorm : ‖fderiv ℝ (euclideanUnitChartNormal X₁) z 1‖ =
      ‖fderiv ℝ (euclideanUnitChartNormal X₂) z 1‖ := by
    have hch := chart_normal_derivative_length_of_change (k := id) hgerm contDiffAt_id
      (by filter_upwards [hW.mem_nhds hz] with w hw; exact ⟨(hreg₁ w hw).1.of_le (by norm_num), (hreg₁ w hw).2⟩)
      (by filter_upwards [hW.mem_nhds hz] with w hw; exact ⟨(hreg₂ w hw).1.of_le (by norm_num), (hreg₂ w hw).2⟩)
      (1 : ℂ)
    simpa [fderiv_id] using hch
  have hfd : fderiv ℝ X₁ z 1 = fderiv ℝ X₂ z 1 :=
    congrArg (fun L : ℂ →L[ℝ] (Fin 3 → ℝ) => L (1 : ℂ)) (hgerm.fderiv_eq (𝕜 := ℝ))
  have hnz : ‖coordinateToEuclidean (fderiv ℝ X₁ z 1)‖ ≠ 0 := by
    intro h0
    have hz' : coordinateToEuclidean (fderiv ℝ X₁ z 1) = 0 := norm_eq_zero.mp h0
    have h10 : fderiv ℝ X₁ z 1 = fderiv ℝ X₁ z 0 := by
      have hr := congrArg surfaceCartesianEquiv hz'
      rw [surfaceCartesian_toEuclidean, map_zero] at hr
      simpa only [map_zero] using hr
    exact one_ne_zero ((hreg₁ z hz).2 h10)
  have hmul : chartCurvatureScale X₁ z * ‖coordinateToEuclidean (fderiv ℝ X₁ z 1)‖ =
      chartCurvatureScale X₂ z * ‖coordinateToEuclidean (fderiv ℝ X₁ z 1)‖ := by
    rw [← h1, hnorm, h2, hfd]
  exact mul_right_cancel₀ hnz hmul

/-- Any continuous horizontal section `φ : ℂ → barrierRegularLocus ctx.Q` on an open set `W`
with `ChartTilt ... spacerKappa` is automatically `C^∞`, minimal, satisfies
`‖∇u‖ ≤ spacerKappaPrime`, and has `chartCurvatureScale (euclideanGraph u) = surfaceCurvatureScale`. -/
theorem cm1_horizontal_section_smooth_and_grad_of_chartTilt
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {W : Set ℂ} (hW : IsOpen W) {φ : ℂ → barrierRegularLocus ctx.Q}
    (hcont : ContinuousOn φ W)
    (hproj : ∀ z ∈ W, spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (φ z)) = z)
    (htilt : ∀ z ∈ W, ChartTilt (regularLocusCartesian ctx.Q) verticalUnit spacerKappa (φ z)) :
    let u : ℂ → ℝ := fun z => regularLocusCartesian ctx.Q (φ z) 2
    ∀ z ∈ W,
      ContDiffAt ℝ ∞ (fun w => (φ w : ℂ)) z ∧
      ContDiffAt ℝ ∞ (fun w => regularLocusCartesian ctx.Q (φ w)) z ∧
      ContDiffAt ℝ ∞ u z ∧
      MinimalGraphEquation u z ∧
      fderiv ℝ u z 1 ^ 2 + fderiv ℝ u z I ^ 2 ≤ spacerKappaPrime ^ 2 ∧
      chartCurvatureScale (euclideanGraph u) z =
        surfaceCurvatureScale (regularLocusCartesian ctx.Q) (φ z) := by
  obtain ⟨_, _, reg, minimal, _, _⟩ :=
    canonical_domain_regular_stable_immersion ctx.hδ ctx.U ctx.hU ctx.flat ctx.hq ctx.hQ
      ctx.core ctx.harmonic (barrierRegularLocus ctx.Q)
      (barrierRegularLocus_inside ctx.Q) (barrierRegularLocus_regular ctx.Q)
  intro u
  let pr : ℂ → ℂ := fun q => spatialGraphProjection 0 1 (surfaceCartesianEquiv (ctx.Q q : 𝔼))
  -- First prove smoothness of `w ↦ (φ w : ℂ)` and `w ↦ regularLocusCartesian ctx.Q (φ w)` at every `z ∈ W`.
  have hsm_all : ∀ z ∈ W, ContDiffAt ℝ ∞ (fun w => (φ w : ℂ)) z ∧
      ContDiffAt ℝ ∞ (fun w => regularLocusCartesian ctx.Q (φ w)) z := by
    intro z hz
    let p := φ z
    obtain ⟨_, O, hO_open, hO_sub, hQ_sm⟩ := ctx.hQ
    have hp_O : (p : ℂ) ∈ O := hO_sub (ball_subset_closedBall (barrierRegularLocus_inside ctx.Q p.2))
    have hQ_at : ContDiffAt ℝ ∞ (fun q : ℂ => (ctx.Q q : 𝔼)) (p : ℂ) :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiff_subtype_val.comp_contMDiffOn hQ_sm).contMDiffAt (hO_open.mem_nhds hp_O))
    have hF_at : ContDiffAt ℝ ∞ (fun q : ℂ => surfaceCartesianEquiv (ctx.Q q : 𝔼)) (p : ℂ) :=
      surfaceCartesianEquiv.contDiff.contDiffAt.comp (p : ℂ) hQ_at
    have hpr_at : ContDiffAt ℝ ∞ pr (p : ℂ) :=
      (spatialGraphProjection 0 1).contDiff.contDiffAt.comp (p : ℂ) hF_at
    -- `fderiv ℝ pr (p : ℂ)` is injective by `ChartTilt ... spacerKappa` and regularity.
    have hinj_pr : Function.Injective (fderiv ℝ pr (p : ℂ)) := by
      let e := chartAt ℂ p
      have hp_src : p ∈ e.source := mem_chart_source ℂ p
      have hreg_p := reg p (e p) (e.map_source hp_src)
      have he_eq : (regularLocusCartesian ctx.Q ∘ e.symm) =ᶠ[𝓝 (e p)]
          (fun q : ℂ => surfaceCartesianEquiv (ctx.Q q : 𝔼)) := by
        filter_upwards [e.open_target.mem_nhds (e.map_source hp_src)] with q hq
        have hinv : (e.symm q : ℂ) = q := e.right_inv hq
        change surfaceCartesianEquiv (ctx.Q (e.symm q : ℂ) : 𝔼) = surfaceCartesianEquiv (ctx.Q q : 𝔼)
        rw [hinv]
      have hpr_fd : ∀ v : ℂ, fderiv ℝ pr (p : ℂ) v =
          spatialGraphProjection 0 1 (fderiv ℝ (fun q => surfaceCartesianEquiv (ctx.Q q : 𝔼)) (p : ℂ) v) := by
        intro v
        have hcomp := ((spatialGraphProjection 0 1).hasFDerivAt.comp (p : ℂ)
          (hF_at.differentiableAt (by simp)).hasFDerivAt).fderiv
        exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hcomp
      have hF_fd_eq : fderiv ℝ (fun q => surfaceCartesianEquiv (ctx.Q q : 𝔼)) (p : ℂ) =
          fderiv ℝ (regularLocusCartesian ctx.Q ∘ e.symm) (e p) := by
        have h1 : (p : ℂ) = e p := rfl
        rw [h1]; exact he_eq.fderiv_eq.symm
      intro v₁ v₂ hv
      have hsub0 : fderiv ℝ pr (p : ℂ) (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
      rw [hpr_fd, hF_fd_eq] at hsub0
      set Tvec := fderiv ℝ (regularLocusCartesian ctx.Q ∘ e.symm) (e p) (v₁ - v₂)
      have hT0 : Tvec 0 = 0 := by simpa [spatialGraphProjection] using congrArg Complex.re hsub0
      have hT1 : Tvec 1 = 0 := by simpa [spatialGraphProjection] using congrArg Complex.im hsub0
      have hT_tilt := htilt z hz (v₁ - v₂)
      rw [cartesian_vertical_physical_inner] at hT_tilt
      have hT_norm : ‖coordinateToEuclidean Tvec‖ = |Tvec 2| := by
        apply le_antisymm
        · apply le_of_sq_le_sq _ (abs_nonneg _)
          rw [sq_abs, ← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply,
            EuclideanSpace.inner_toLp_toLp, star_trivial]
          simp only [dotProduct, Fin.sum_univ_three, hT0, hT1]; ring_nf; exact le_rfl
        · have := PiLp.norm_apply_le (coordinateToEuclidean Tvec) (2 : Fin 3)
          simpa [coordinateToEuclidean_apply, Real.norm_eq_abs] using this
      rw [hT_norm] at hT_tilt
      have hT2 : Tvec 2 = 0 := by
        have hk : spacerKappa < 1 := by norm_num [spacerKappa]
        have habs : |Tvec 2| = 0 := by nlinarith only [hT_tilt, hk, abs_nonneg (Tvec 2)]
        exact abs_eq_zero.mp habs
      have hTzero : Tvec = 0 := by ext i; fin_cases i <;> simp [hT0, hT1, hT2]
      have hv0 : v₁ - v₂ = 0 := hreg_p.2 (by simpa [Tvec] using hTzero)
      exact sub_eq_zero.mp hv0
    have hbij_pr : Function.Bijective (fderiv ℝ pr (p : ℂ)) :=
      ⟨hinj_pr, LinearMap.injective_iff_surjective.mp hinj_pr⟩
    let L_eq : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (fderiv ℝ pr (p : ℂ)).toLinearMap hbij_pr).toContinuousLinearEquiv
    have hstrict : HasStrictFDerivAt pr (L_eq : ℂ →L[ℝ] ℂ) (p : ℂ) := by
      have h1 : (L_eq : ℂ →L[ℝ] ℂ) = fderiv ℝ pr (p : ℂ) := by ext v; rfl
      rw [h1]; exact hpr_at.hasStrictFDerivAt (by simp)
    let e_pr := hpr_at.toOpenPartialHomeomorph pr hstrict.hasFDerivAt (by simp)
    have hp_src : (p : ℂ) ∈ e_pr.source := hpr_at.mem_toOpenPartialHomeomorph_source hstrict.hasFDerivAt (by simp)
    have hpr_p : e_pr (p : ℂ) = z := hproj z hz
    have hsymm_sm : ContDiffAt ℝ ∞ e_pr.symm z := by
      rw [← hpr_p]
      exact hpr_at.to_localInverse hstrict.hasFDerivAt (by simp)
    have hφ_ev : (fun w => (φ w : ℂ)) =ᶠ[𝓝 z] e_pr.symm := by
      have hφ_cont_at : ContinuousAt (fun w => (φ w : ℂ)) z :=
        continuous_subtype_val.continuousAt.comp ((hcont z hz).continuousAt (hW.mem_nhds hz))
      filter_upwards [hW.mem_nhds hz, hφ_cont_at.eventually (e_pr.open_source.mem_nhds hp_src)] with w hwW hwsrc
      have h1 : e_pr (φ w : ℂ) = w := hproj w hwW
      conv_rhs => rw [← h1]
      exact (e_pr.left_inv hwsrc).symm
    have hφ_sm : ContDiffAt ℝ ∞ (fun w => (φ w : ℂ)) z := hsymm_sm.congr_of_eventuallyEq hφ_ev
    have hFφ_sm : ContDiffAt ℝ ∞ (fun w => regularLocusCartesian ctx.Q (φ w)) z :=
      hF_at.comp (g := fun q => surfaceCartesianEquiv (ctx.Q q : 𝔼)) (f := fun w => (φ w : ℂ)) z hφ_sm
    exact ⟨hφ_sm, hFφ_sm⟩
  have hsec := section_height_minimal_graph reg minimal hW
    (fun w hw => (hcont w hw).continuousAt (hW.mem_nhds hw))
    (fun w hw => (hsm_all w hw).2) hproj
  intro z hz
  obtain ⟨hφ_sm, hFφ_sm⟩ := hsm_all z hz
  obtain ⟨hgraph_z, hu_sm, hu_min⟩ := hsec z hz
  -- Gradient bound `fderiv u 1 ^ 2 + fderiv u I ^ 2 ≤ spacerKappaPrime ^ 2` from `ChartTilt`.
  have hgrad_le : fderiv ℝ u z 1 ^ 2 + fderiv ℝ u z I ^ 2 ≤ spacerKappaPrime ^ 2 := by
    let g_vec : ℂ := ⟨fderiv ℝ u z 1, fderiv ℝ u z I⟩
    let p := φ z
    let e := chartAt ℂ p
    have hp_src : p ∈ e.source := mem_chart_source ℂ p
    have hcomp_ev : (regularLocusCartesian ctx.Q ∘ φ) =ᶠ[𝓝 z]
        (regularLocusCartesian ctx.Q ∘ e.symm) ∘ (e ∘ φ) := by
      filter_upwards [((hcont z hz).continuousAt (hW.mem_nhds hz)).eventually (e.open_source.mem_nhds hp_src)] with w hw
      exact (congrArg (regularLocusCartesian ctx.Q) (e.left_inv hw)).symm
    have hchain : fderiv ℝ (regularLocusCartesian ctx.Q ∘ φ) z =
        (fderiv ℝ (regularLocusCartesian ctx.Q ∘ e.symm) (e p)).comp (fderiv ℝ (e ∘ φ) z) := by
      rw [hcomp_ev.fderiv_eq]
      have h1 := (reg p (e p) (e.map_source hp_src)).1.differentiableAt (by simp)
      have h2 : ContDiffAt ℝ ∞ (e ∘ φ) z := hφ_sm
      exact fderiv_comp z h1 (h2.differentiableAt (by simp))
    set w_ch : ℂ := fderiv ℝ (e ∘ φ) z g_vec
    have hT_eq : fderiv ℝ (regularLocusCartesian ctx.Q ∘ e.symm) (e p) w_ch =
        fderiv ℝ (regularLocusCartesian ctx.Q ∘ φ) z g_vec := by
      rw [hchain]; rfl
    have hgraph_ev : (regularLocusCartesian ctx.Q ∘ φ) =ᶠ[𝓝 z] euclideanGraph u := by
      filter_upwards [hW.mem_nhds hz] with w hw; exact (hsec w hw).1
    have hfd_eucl : fderiv ℝ (regularLocusCartesian ctx.Q ∘ φ) z g_vec =
        ![g_vec.re, g_vec.im, fderiv ℝ u z g_vec] := by
      rw [hgraph_ev.fderiv_eq]
      have h0 : HasFDerivAt (fun w : ℂ => w.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
      have h1 : HasFDerivAt (fun w : ℂ => w.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
      have h2 : HasFDerivAt u (fderiv ℝ u z) z := (hu_sm.differentiableAt (by simp)).hasFDerivAt
      ext i; fin_cases i
      · have hc := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt.comp z
            ((euclideanGraph_contDiffAt hu_sm).differentiableAt (by simp)).hasFDerivAt
        have huniq := hc.unique h0
        simpa using congrArg (fun L : ℂ →L[ℝ] ℝ => L g_vec) huniq
      · have hc := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt.comp z
            ((euclideanGraph_contDiffAt hu_sm).differentiableAt (by simp)).hasFDerivAt
        have huniq := hc.unique h1
        simpa using congrArg (fun L : ℂ →L[ℝ] ℝ => L g_vec) huniq
      · have hc := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt.comp z
            ((euclideanGraph_contDiffAt hu_sm).differentiableAt (by simp)).hasFDerivAt
        have huniq := hc.unique h2
        simpa using congrArg (fun L : ℂ →L[ℝ] ℝ => L g_vec) huniq
    have hdu_g : fderiv ℝ u z g_vec = fderiv ℝ u z 1 ^ 2 + fderiv ℝ u z I ^ 2 := by
      have hexp := real_linear_complex_expansion (fderiv ℝ u z) g_vec
      simp only [smul_eq_mul, g_vec] at hexp; rw [hexp]; ring
    have ht := htilt z hz w_ch
    rw [hT_eq, hfd_eucl, cartesian_vertical_physical_inner] at ht
    have hsq := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [mul_pow, sq_abs, ← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply,
      EuclideanSpace.inner_toLp_toLp, star_trivial] at hsq
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hdu_g, g_vec] at hsq
    set G : ℝ := fderiv ℝ u z 1 ^ 2 + fderiv ℝ u z I ^ 2
    have hG_nn : 0 ≤ G := by dsimp [G]; positivity
    have hsq' : G ^ 2 ≤ spacerKappa ^ 2 * (G + G ^ 2) := by
      have : fderiv ℝ u z 1 * fderiv ℝ u z 1 + fderiv ℝ u z I * fderiv ℝ u z I + G * G = G + G ^ 2 := by
        dsimp [G]; ring
      nlinarith only [hsq, this]
    by_cases hG0 : G = 0
    · rw [hG0]; positivity
    · have hGpos : 0 < G := lt_of_le_of_ne hG_nn (Ne.symm hG0)
      have hdiv : G ≤ spacerKappa ^ 2 * (1 + G) := by nlinarith only [hsq', hGpos]
      have hnum : spacerKappa ^ 2 ≤ (1 - spacerKappa ^ 2) * spacerKappaPrime ^ 2 := by
        norm_num [spacerKappa, spacerKappaPrime]
      have h1mk : 0 < 1 - spacerKappa ^ 2 := by norm_num [spacerKappa]
      nlinarith only [hdiv, hnum, h1mk]
  -- Curvature equality via `continuous_minimal_parameter_curvature_scale`.
  have hcurv_eq : chartCurvatureScale (euclideanGraph u) z =
      surfaceCurvatureScale (regularLocusCartesian ctx.Q) (φ z) := by
    have hdata : ∀ w ∈ W, ContDiffAt ℝ ∞ (regularLocusCartesian ctx.Q ∘ φ) w ∧
        Function.Injective (fderiv ℝ (regularLocusCartesian ctx.Q ∘ φ) w) := fun w hw => by
      refine ⟨(hsm_all w hw).2, ?_⟩
      intro v₁ v₂ hv
      have hgraph_ev : (regularLocusCartesian ctx.Q ∘ φ) =ᶠ[𝓝 w] euclideanGraph u := by
        filter_upwards [hW.mem_nhds hw] with y hy; exact (hsec y hy).1
      have hcomp := (spatialGraphProjection 0 1).hasFDerivAt.comp w
        ((hsm_all w hw).2.differentiableAt (by simp)).hasFDerivAt
      have hid_ev : (fun y => spatialGraphProjection 0 1 ((regularLocusCartesian ctx.Q ∘ φ) y)) =ᶠ[𝓝 w] id := by
        filter_upwards [hW.mem_nhds hw] with y hy; exact hproj y hy
      have hpr_eq : (spatialGraphProjection 0 1).comp (fderiv ℝ (regularLocusCartesian ctx.Q ∘ φ) w) =
          ContinuousLinearMap.id ℝ ℂ :=
        hcomp.unique ((hasFDerivAt_id w).congr_of_eventuallyEq hid_ev)
      have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v₁) hpr_eq
      have h2 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v₂) hpr_eq
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, ← h2, hv]
    have h1 := continuous_minimal_parameter_curvature_scale reg minimal hW hz
      ((hcont z hz).continuousAt (hW.mem_nhds hz)) hdata
    have hgerm : euclideanGraph u =ᶠ[𝓝 z] (regularLocusCartesian ctx.Q ∘ φ) := by
      filter_upwards [hW.mem_nhds hz] with w hw; exact (hsec w hw).1.symm
    have hreg_eucl : ∀ w ∈ W, ContDiffAt ℝ ∞ (euclideanGraph u) w ∧ Function.Injective (fderiv ℝ (euclideanGraph u) w) := fun w hw => by
      have hgw : euclideanGraph u =ᶠ[𝓝 w] (regularLocusCartesian ctx.Q ∘ φ) := by
        filter_upwards [hW.mem_nhds hw] with y hy; exact (hsec y hy).1.symm
      exact ⟨(hdata w hw).1.congr_of_eventuallyEq hgw, by rw [hgw.fderiv_eq]; exact (hdata w hw).2⟩
    have hmin_eucl : coordinateMeanCurvature (euclideanGraph u) z = 0 :=
      (euclideanGraph_zero_mean_curvature_iff (hu_sm.of_le (by norm_num))).mpr hu_min
    have hmin_comp : coordinateMeanCurvature (regularLocusCartesian ctx.Q ∘ φ) z = 0 := by
      rw [coordinateMeanCurvature_congr hgerm.symm]; exact hmin_eucl
    exact (cm1_chartCurvatureScale_congr hW hz hgerm hreg_eucl hdata hmin_eucl hmin_comp).trans h1
  exact ⟨hφ_sm, hFφ_sm, hu_sm, hu_min, hgrad_le, hcurv_eq⟩

/-! ## 3. Sector-level `TrappedWalls` / `TrappedScale` for any pair of horizontal multigraph sheets -/

/-- Packages `TrappedWalls`, `TrappedScale`, `C^∞` smoothness, `MinimalGraphEquation`, and
`‖∇‖² ≤ 1/4` for ANY two horizontal graph sheets `(Ψ₁, u₁)` and `(Ψ₂, u₂)` over a polar sector
`cm1PolarSector r_lo r_hi θ₀ (π / 3)`, with explicit slope `≤ δ_w`, height bound, and thin gap. -/
theorem cm1_spacer_two_sheets_trapped_walls
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ₁ Ψ₂ : ℂ → barrierRegularLocus ctx.Q} {u₁_log u₂_log : ℂ → ℝ}
    {r_lo r_hi α₁ α₂ τ₁ τ₂ δ_w : ℝ} {m₁ m₂ : ℕ}
    (hr_lo : 0 < r_lo) (hδ0 : 0 ≤ δ_w) (hδ : δ_w ≤ 1 / 1600)
    (hτ₁0 : 0 ≤ τ₁) (hτ₁ : τ₁ ≤ δ_w) (hτ₂0 : 0 ≤ τ₂) (hτ₂ : τ₂ ≤ δ_w)
    (mg₁ : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ₁ u₁_log r_lo r_hi α₁ m₁ τ₁)
    (mg₂ : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ₂ u₂_log r_lo r_hi α₂ m₂ τ₂)
    {θ₀ θ₁ θ₂ : ℝ} (hθ₁_eq : Complex.exp ((θ₁ : ℂ) * I) = Complex.exp ((θ₀ : ℂ) * I))
    (hθ₂_eq : Complex.exp ((θ₂ : ℂ) * I) = Complex.exp ((θ₀ : ℂ) * I))
    (hθ₁_lo : α₁ + Real.pi / 3 ≤ θ₁) (hθ₁_hi : θ₁ + Real.pi / 3 ≤ α₁ + 2 * Real.pi * (m₁ : ℝ))
    (hθ₂_lo : α₂ + Real.pi / 3 ≤ θ₂) (hθ₂_hi : θ₂ + Real.pi / 3 ≤ α₂ + 2 * Real.pi * (m₂ : ℝ))
    {r_in r_out : ℝ} (hr_in : (8 / 7 : ℝ) * r_lo ≤ r_in) (hr_out : r_out ≤ (8 / 9 : ℝ) * r_hi)
    (hthin : ∀ z ∈ cm1PolarSector r_in r_out θ₀ (Real.pi / 4),
      |u₂_log (cm1SectorLog θ₂ z) - u₁_log (cm1SectorLog θ₁ z)| ≤ ‖z‖ / 6400)
    (hroom : ∀ z ∈ cm1PolarSector r_in r_out θ₀ (Real.pi / 4),
      ‖z‖ + |u₁_log (cm1SectorLog θ₁ z)| + |u₂_log (cm1SectorLog θ₂ z)| + ‖z‖ / 8 < ctx.Rf) :
    let U_sec := cm1PolarSector r_lo r_hi θ₀ (Real.pi / 3)
    let V_sec := cm1PolarSector r_in r_out θ₀ (Real.pi / 4)
    let v₁ : ℂ → ℝ := fun z => u₁_log (cm1SectorLog θ₁ z)
    let v₂ : ℂ → ℝ := fun z => u₂_log (cm1SectorLog θ₂ z)
    TrappedWalls ctx.Y U_sec v₁ v₂ δ_w ∧
    TrappedScale ctx.Y U_sec v₁ v₂ V_sec (fun z => ‖z‖ / 64) ∧
    (∀ z ∈ U_sec, ContDiffAt ℝ ∞ v₁ z ∧ ContDiffAt ℝ ∞ v₂ z) ∧
    (∀ z ∈ U_sec, MinimalGraphEquation v₁ z ∧ MinimalGraphEquation v₂ z) ∧
    (∀ z ∈ U_sec, fderiv ℝ v₁ z 1 ^ 2 + fderiv ℝ v₁ z I ^ 2 ≤ 1 / 4 ∧
      fderiv ℝ v₂ z 1 ^ 2 + fderiv ℝ v₂ z I ^ 2 ≤ 1 / 4) ∧
    (∀ z ∈ U_sec, ∃ a ∈ ball (0 : ℂ) 1, ctx.F a = wallGraphPoint v₁ z) ∧
    (∀ z ∈ U_sec, ∃ a ∈ ball (0 : ℂ) 1, ctx.F a = wallGraphPoint v₂ z) := by
  intro U_sec V_sec v₁ v₂
  have hrot_eq : ∀ θ_a : ℝ, Complex.exp ((θ_a : ℂ) * I) = Complex.exp ((θ₀ : ℂ) * I) →
      ∀ z : ℂ, z * Complex.exp (-((θ_a : ℂ) * I)) = z * Complex.exp (-((θ₀ : ℂ) * I)) := fun θ_a h z => by
    rw [Complex.exp_neg, Complex.exp_neg, h]
  have hsheet_props : ∀ (Ψ : ℂ → barrierRegularLocus ctx.Q) (u_log : ℂ → ℝ) (α τ : ℝ) (m : ℕ),
      0 ≤ τ → τ ≤ δ_w →
      AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
        (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
        (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ u_log r_lo r_hi α m τ →
      ∀ θ_a : ℝ, Complex.exp ((θ_a : ℂ) * I) = Complex.exp ((θ₀ : ℂ) * I) →
      α + Real.pi / 3 ≤ θ_a → θ_a + Real.pi / 3 ≤ α + 2 * Real.pi * (m : ℝ) →
      let v : ℂ → ℝ := fun z => u_log (cm1SectorLog θ_a z)
      (∀ z ∈ U_sec, ContDiffAt ℝ ∞ v z) ∧
      (∀ z ∈ U_sec, MinimalGraphEquation v z) ∧
      (∀ z ∈ U_sec, ∀ d : ℂ, |fderiv ℝ v z d| ≤ δ_w * ‖d‖) ∧
      (∀ z ∈ U_sec, fderiv ℝ v z 1 ^ 2 + fderiv ℝ v z I ^ 2 ≤ 1 / 4) ∧
      (∀ z ∈ U_sec, ∃ a ∈ ball (0 : ℂ) 1, ctx.F a = wallGraphPoint v z) := by
    intro Ψ u_log α τ m hτ0 hτ mg θ_a hθa hlo hhi v
    have hmem : ∀ z ∈ U_sec, cm1SectorLog θ_a z ∈ almostFlatLogRegion r_lo r_hi α m := fun z hz => by
      have hz_pos : 0 < ‖z‖ := hr_lo.trans hz.1
      have hre_a : (z * Complex.exp (-((θ_a : ℂ) * I))).re = (z * Complex.exp (-((θ₀ : ℂ) * I))).re := by
        rw [hrot_eq θ_a hθa z]
      have harg_a : Complex.arg (z * Complex.exp (-((θ_a : ℂ) * I))) =
          Complex.arg (z * Complex.exp (-((θ₀ : ℂ) * I))) := by rw [hrot_eq θ_a hθa z]
      obtain ⟨ha1, ha2⟩ := abs_lt.mp (harg_a ▸ hz.2.2.2)
      exact ⟨by rw [cm1_sectorLog_re]; exact Real.log_lt_log hr_lo hz.1,
        by rw [cm1_sectorLog_re]; exact Real.log_lt_log hz_pos hz.2.1,
        by rw [cm1_sectorLog_im]; linarith,
        by rw [cm1_sectorLog_im]; linarith⟩
    have hre_pos : ∀ z ∈ U_sec, 0 < (z * Complex.exp (-((θ_a : ℂ) * I))).re := fun z hz => by
      rw [hrot_eq θ_a hθa z]; exact hz.2.2.1
    have hsm : ∀ z ∈ U_sec, ContDiffAt ℝ ∞ v z := fun z hz =>
      (mg.smooth _ (hmem z hz)).comp z (cm1_sectorLog_contDiffAt (hre_pos z hz))
    have hmin : ∀ z ∈ U_sec, MinimalGraphEquation v z := fun z hz => by
      have hopen := cm1_polarSector_isOpen r_lo r_hi θ₀ (Real.pi / 3)
      have hgerm : euclideanGraph v =ᶠ[𝓝 z] (logarithmicGraph u_log) ∘ cm1SectorLog θ_a := by
        filter_upwards [hopen.mem_nhds hz] with z' hz'
        have hexp := cm1_sectorLog_exp (hre_pos z' hz')
        ext j; fin_cases j <;> simp [euclideanGraph, logarithmicGraph, v, hexp]
      have hre := minimal_surface_reparametrization (f := cm1SectorLog θ_a)
        ((logarithmicGraph_contDiffAt (mg.smooth _ (hmem z hz))).of_le (by norm_num))
        ((cm1_sectorLog_contDiffAt (hre_pos z hz)).of_le (by norm_num)) (mg.minimal _ (hmem z hz))
      exact (euclideanGraph_zero_mean_curvature_iff ((hsm z hz).of_le (by norm_num))).mp
        (by rw [coordinateMeanCurvature_congr hgerm]; exact hre)
    have hdir : ∀ z ∈ U_sec, ∀ d : ℂ, |fderiv ℝ v z d| ≤ δ_w * ‖d‖ := fun z hz d => by
      set w := cm1SectorLog θ_a z
      have hw := hmem z hz
      have hz_pos : 0 < ‖z‖ := hr_lo.trans hz.1
      have hdu := (mg.smooth w hw).differentiableAt (by simp)
      have hfd_eq : fderiv ℝ v z d = fderiv ℝ u_log w (d * z⁻¹) := by
        have hcomp := (hdu.hasFDerivAt.comp z (cm1_sectorLog_hasFDerivAt (hre_pos z hz))).fderiv
        have := congrArg (fun L : ℂ →L[ℝ] ℝ => L d) hcomp
        simpa only [v, Function.comp_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
          smul_eq_mul] using this
      have hg := mg.gradient w hw
      have hexp_sq : Real.exp (2 * w.re) = ‖z‖ ^ 2 := by
        rw [cm1_sectorLog_re, show 2 * Real.log ‖z‖ = Real.log ‖z‖ + Real.log ‖z‖ by ring,
          Real.exp_add, Real.exp_log hz_pos, sq]
      rw [hexp_sq] at hg
      rw [hfd_eq]
      set k : ℂ := d * z⁻¹
      have hexp := real_linear_complex_expansion (fderiv ℝ u_log w) k
      simp only [smul_eq_mul] at hexp; rw [hexp]
      apply abs_le_of_sq_le_sq _ (by positivity)
      have hksq : k.re ^ 2 + k.im ^ 2 = ‖k‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hknorm : ‖k‖ * ‖z‖ = ‖d‖ := by
        dsimp only [k]; rw [norm_mul, norm_inv, mul_assoc, inv_mul_cancel₀ hz_pos.ne', mul_one]
      have hcs : (k.re * fderiv ℝ u_log w 1 + k.im * fderiv ℝ u_log w I) ^ 2 ≤
          ‖k‖ ^ 2 * (fderiv ℝ u_log w 1 ^ 2 + fderiv ℝ u_log w I ^ 2) := by
        rw [← hksq]; nlinarith only [sq_nonneg (k.re * fderiv ℝ u_log w I - k.im * fderiv ℝ u_log w 1)]
      have hτ_sq : τ ^ 2 ≤ δ_w ^ 2 := pow_le_pow_left₀ hτ0 hτ 2
      have hmul : ‖k‖ ^ 2 * (fderiv ℝ u_log w 1 ^ 2 + fderiv ℝ u_log w I ^ 2) ≤ (δ_w * ‖d‖) ^ 2 := by
        calc ‖k‖ ^ 2 * (fderiv ℝ u_log w 1 ^ 2 + fderiv ℝ u_log w I ^ 2)
            ≤ ‖k‖ ^ 2 * (τ ^ 2 * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left hg (sq_nonneg _)
          _ ≤ ‖k‖ ^ 2 * (δ_w ^ 2 * ‖z‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hτ_sq (sq_nonneg _)) (sq_nonneg _)
          _ = (δ_w * (‖k‖ * ‖z‖)) ^ 2 := by ring
          _ = (δ_w * ‖d‖) ^ 2 := by rw [hknorm]
      exact hcs.trans hmul
    have hgrad : ∀ z ∈ U_sec, fderiv ℝ v z 1 ^ 2 + fderiv ℝ v z I ^ 2 ≤ 1 / 4 := fun z hz => by
      have h1 := hdir z hz 1; simp only [norm_one, mul_one] at h1
      have hI := hdir z hz I; simp only [norm_I, mul_one] at hI
      have hs1 : fderiv ℝ v z 1 ^ 2 ≤ δ_w ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hsI : fderiv ℝ v z I ^ 2 ≤ δ_w ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hI 2
      nlinarith only [hs1, hsI, hδ0, hδ]
    have hwall : ∀ z ∈ U_sec, ∃ a ∈ ball (0 : ℂ) 1, ctx.F a = wallGraphPoint v z := fun z hz => by
      refine ⟨(Ψ (cm1SectorLog θ_a z) : ℂ), barrierRegularLocus_inside ctx.Q (Ψ _).2, ?_⟩
      have hgr : regularLocusCartesian ctx.Q (Ψ (cm1SectorLog θ_a z)) =
          logarithmicGraph u_log (cm1SectorLog θ_a z) := by simpa using mg.graph _ (hmem z hz)
      change regularLocusCartesian ctx.Q (Ψ (cm1SectorLog θ_a z)) = wallGraphPoint v z
      rw [hgr]
      ext j; fin_cases j <;> simp [logarithmicGraph, wallGraphPoint, v, cm1_sectorLog_exp (hre_pos z hz)]
    exact ⟨hsm, hmin, hdir, hgrad, hwall⟩
  obtain ⟨hsm₁, hmin₁, hdir₁, hgrad₁, hwall₁⟩ := hsheet_props Ψ₁ u₁_log α₁ τ₁ m₁ hτ₁0 hτ₁ mg₁ θ₁ hθ₁_eq hθ₁_lo hθ₁_hi
  obtain ⟨hsm₂, hmin₂, hdir₂, hgrad₂, hwall₂⟩ := hsheet_props Ψ₂ u₂_log α₂ τ₂ m₂ hτ₂0 hτ₂ mg₂ θ₂ hθ₂_eq hθ₂_lo hθ₂_hi
  have hlip : ∀ x ρ, closedBall x ρ ⊆ U_sec → ∀ z ∈ closedBall x ρ,
      |v₁ z - v₁ x| ≤ δ_w * ‖z - x‖ ∧ |v₂ z - v₂ x| ≤ δ_w * ‖z - x‖ := by
    intro x ρ hsub z hz
    by_cases hρ : ρ < 0
    · exfalso; rw [mem_closedBall] at hz; linarith [dist_nonneg (x := z) (y := x)]
    have hx : x ∈ closedBall x ρ := mem_closedBall_self (not_lt.mp hρ)
    have hlip1 : |v₁ z - v₁ x| ≤ δ_w * ‖z - x‖ := by
      simpa only [Real.norm_eq_abs] using
        (convex_closedBall x ρ).norm_image_sub_le_of_norm_fderiv_le (f := v₁)
          (fun y hy => (hsm₁ y (hsub hy)).differentiableAt (by simp))
          (fun y hy => ContinuousLinearMap.opNorm_le_bound _ hδ0 fun d => by
            simpa only [Real.norm_eq_abs] using hdir₁ y (hsub hy) d) hx hz
    have hlip2 : |v₂ z - v₂ x| ≤ δ_w * ‖z - x‖ := by
      simpa only [Real.norm_eq_abs] using
        (convex_closedBall x ρ).norm_image_sub_le_of_norm_fderiv_le (f := v₂)
          (fun y hy => (hsm₂ y (hsub hy)).differentiableAt (by simp))
          (fun y hy => ContinuousLinearMap.opNorm_le_bound _ hδ0 fun d => by
            simpa only [Real.norm_eq_abs] using hdir₂ y (hsub hy) d) hx hz
    exact ⟨hlip1, hlip2⟩
  have hwalls : TrappedWalls ctx.Y U_sec v₁ v₂ δ_w :=
    TrappedWalls.of_disk_walls ctx.continuousY ctx.regularY ctx.minimalY
      (cm1_polarSector_isOpen _ _ _ _)
      (fun z hz => (hsm₁ z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hsm₂ z hz).continuousAt.continuousWithinAt)
      hδ hlip hwall₁ hwall₂ ctx.avoid
  have hmargin : ∀ x ∈ V_sec, closedBall x (8 * (‖x‖ / 64)) ⊆ U_sec := by
    intro x hx
    rw [show 8 * (‖x‖ / 64) = (1 / 8 : ℝ) * ‖x‖ by ring]
    have hx' : x ∈ cm1PolarSector (r_lo / (1 - 1 / 8)) (r_hi / (1 + 1 / 8)) θ₀ (Real.pi / 4) := by
      rw [show r_lo / (1 - (1 / 8 : ℝ)) = (8 / 7 : ℝ) * r_lo by ring,
        show r_hi / (1 + (1 / 8 : ℝ)) = (8 / 9 : ℝ) * r_hi by ring]
      exact ⟨hr_in.trans_lt hx.1, hx.2.1.trans_le hr_out, hx.2.2.1, hx.2.2.2⟩
    exact cm1_polarSector_closedBall_subset (by norm_num) le_rfl
      (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_pos]) hx'
  have hscale : TrappedScale ctx.Y U_sec v₁ v₂ V_sec (fun z => ‖z‖ / 64) :=
    { continuousR := (continuous_norm.div_const 64).continuousOn
      positive := fun x hx => div_pos (lt_trans (by linarith only [hr_lo, hr_in]) hx.1) (by norm_num)
      margin := hmargin
      thin := fun x hx => by
        have := hthin x hx; linarith
      proper := trappedScale_proper_of_proper ctx.properY fun x hx P hP => by
        apply ctx.roomO
        have htri := norm_add_le (coordinateToEuclidean (P - wallMidpoint v₁ v₂ x))
          (coordinateToEuclidean (wallMidpoint v₁ v₂ x))
        rw [← map_add, sub_add_cancel] at htri
        have hmid_le : ‖coordinateToEuclidean (wallMidpoint v₁ v₂ x)‖ ≤ ‖x‖ + |v₁ x| + |v₂ x| := by
          have hsq : ‖coordinateToEuclidean (wallMidpoint v₁ v₂ x)‖ ^ 2 =
              ‖x‖ ^ 2 + ((v₁ x + v₂ x) / 2) ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply,
              EuclideanSpace.inner_toLp_toLp, star_trivial, Complex.sq_norm, Complex.normSq_apply]
            simp only [dotProduct, Fin.sum_univ_three, wallMidpoint, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
          have havg : |(v₁ x + v₂ x) / 2| ≤ |v₁ x| + |v₂ x| := by
            have := abs_add_le (v₁ x) (v₂ x)
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith [abs_nonneg (v₁ x), abs_nonneg (v₂ x)]
          apply le_of_sq_le_sq _ (by positivity)
          rw [hsq]
          nlinarith only [sq_abs ((v₁ x + v₂ x) / 2), havg, abs_nonneg ((v₁ x + v₂ x) / 2),
            norm_nonneg x, abs_nonneg (v₁ x), abs_nonneg (v₂ x)]
        have hP' : ‖coordinateToEuclidean (P - wallMidpoint v₁ v₂ x)‖ ≤ 8 * (‖x‖ / 64) := hP
        have hrm := hroom x hx
        dsimp only [v₁, v₂] at hmid_le
        linarith only [htri, hP', hmid_le, hrm] }
  exact ⟨hwalls, hscale, fun z hz => ⟨hsm₁ z hz, hsm₂ z hz⟩,
    fun z hz => ⟨hmin₁ z hz, hmin₂ z hz⟩, fun z hz => ⟨hgrad₁ z hz, hgrad₂ z hz⟩, hwall₁, hwall₂⟩


end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_horizontal_section_smooth_and_grad_of_chartTilt
#print axioms TwoAxisHelicoid.cm1_spacer_two_sheets_trapped_walls
