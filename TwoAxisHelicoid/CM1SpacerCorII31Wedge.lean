import TwoAxisHelicoid.CM1SpacerCorII31Band
import TwoAxisHelicoid.CM1SpacerCorII31Harnack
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

/-! ## 1. The wide convex wedge `cm1FatWedge` containing all `ball (r e^{i θ}) (r / 4)` -/

/-- Wide convex wedge around ray `θ₀` with `Re(z e^{-i θ₀}) ∈ [(27/40) R₂, (5/4) w_ext R₂]`
and `|Im(z e^{-i θ₀})| ≤ (1/3) Re(z e^{-i θ₀})`. Contains `closedBall ((17/20) R₂ e^{i θ₀}) (R₂/40)`
and `ball (r e^{i θ₀}) (r/4)` for every `r ∈ ((9/10) R₂, w_ext R₂)`, while its
`spacerRS (R₂/15)`-thickening stays inside `cm1PolarSector ((16/25) R₂) ((3/2) w_ext R₂) θ₀ (π/6)`. -/
def cm1FatWedge (R₂ w_ext θ₀ : ℝ) : Set ℂ :=
  {z : ℂ | (27 / 40 : ℝ) * R₂ ≤ (z * Complex.exp (-((θ₀ : ℂ) * I))).re ∧
    (z * Complex.exp (-((θ₀ : ℂ) * I))).re ≤ (5 / 4 : ℝ) * w_ext * R₂ ∧
    |(z * Complex.exp (-((θ₀ : ℂ) * I))).im| ≤ (1 / 3 : ℝ) * (z * Complex.exp (-((θ₀ : ℂ) * I))).re}

theorem cm1FatWedge_convex (R₂ w_ext θ₀ : ℝ) : Convex ℝ (cm1FatWedge R₂ w_ext θ₀) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  have hmul : (a • z₁ + b • z₂) * Complex.exp (-((θ₀ : ℂ) * I)) =
      a • (z₁ * Complex.exp (-((θ₀ : ℂ) * I))) + b • (z₂ * Complex.exp (-((θ₀ : ℂ) * I))) := by
    simp only [Complex.real_smul]; ring
  have hre : ((a • z₁ + b • z₂) * Complex.exp (-((θ₀ : ℂ) * I))).re =
      a * (z₁ * Complex.exp (-((θ₀ : ℂ) * I))).re + b * (z₂ * Complex.exp (-((θ₀ : ℂ) * I))).re := by
    rw [hmul]; simp [Complex.real_smul]
  have him : ((a • z₁ + b • z₂) * Complex.exp (-((θ₀ : ℂ) * I))).im =
      a * (z₁ * Complex.exp (-((θ₀ : ℂ) * I))).im + b * (z₂ * Complex.exp (-((θ₀ : ℂ) * I))).im := by
    rw [hmul]; simp [Complex.real_smul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hre]
    have h1 := mul_le_mul_of_nonneg_left hz₁.1 ha
    have h2 := mul_le_mul_of_nonneg_left hz₂.1 hb
    have h3 : a * ((27 / 40 : ℝ) * R₂) + b * ((27 / 40 : ℝ) * R₂) = (27 / 40 : ℝ) * R₂ := by
      rw [← add_mul, hab, one_mul]
    linarith only [h1, h2, h3]
  · rw [hre]
    have h1 := mul_le_mul_of_nonneg_left hz₁.2.1 ha
    have h2 := mul_le_mul_of_nonneg_left hz₂.2.1 hb
    have h3 : a * ((5 / 4 : ℝ) * w_ext * R₂) + b * ((5 / 4 : ℝ) * w_ext * R₂) = (5 / 4 : ℝ) * w_ext * R₂ := by
      rw [← add_mul, hab, one_mul]
    linarith only [h1, h2, h3]
  · rw [hre, him]
    have htri := abs_add_le (a * (z₁ * Complex.exp (-((θ₀ : ℂ) * I))).im)
      (b * (z₂ * Complex.exp (-((θ₀ : ℂ) * I))).im)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
    nlinarith only [htri, hz₁.2.2, hz₂.2.2, ha, hb]

theorem cm1FatWedge_norm_bounds {R₂ w_ext θ₀ : ℝ} (hR₂ : 0 < R₂) (_hw : 8 < w_ext)
    {z : ℂ} (hz : z ∈ cm1FatWedge R₂ w_ext θ₀) :
    (27 / 40 : ℝ) * R₂ ≤ ‖z‖ ∧ ‖z‖ ≤ (5 / 3 : ℝ) * w_ext * R₂ := by
  set w := z * Complex.exp (-((θ₀ : ℂ) * I))
  have hnorm : ‖w‖ = ‖z‖ := cm1_norm_rot θ₀ z
  refine ⟨?_, ?_⟩
  · rw [← hnorm]; exact hz.1.trans (Complex.re_le_norm w)
  · rw [← hnorm]
    have h1 : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
    have hre0 : 0 ≤ w.re := by linarith only [hz.1, hR₂]
    rw [abs_of_nonneg hre0] at h1
    nlinarith only [h1, hz.2.1, hz.2.2, hR₂]

private theorem cm1FatWedge_isBounded {R₂ w_ext θ₀ : ℝ} (hR₂ : 0 < R₂) (hw : 8 < w_ext) :
    Bornology.IsBounded (cm1FatWedge R₂ w_ext θ₀) :=
  Metric.isBounded_closedBall.subset fun z hz => by
    rw [mem_closedBall, dist_zero_right]
    exact (cm1FatWedge_norm_bounds hR₂ hw hz).2

theorem cm1FatWedge_ray_closedBall_sub {R₂ w_ext θ₀ r : ℝ} (hR₂ : 0 < R₂) (hw : 8 < w_ext)
    (hr_lo : (17 / 20 : ℝ) * R₂ ≤ r) (hr_hi : r ≤ w_ext * R₂) :
    closedBall ((r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) (R₂ / 40) ⊆ cm1FatWedge R₂ w_ext θ₀ := by
  intro z hz
  rw [mem_closedBall, dist_eq_norm] at hz
  set w := z * Complex.exp (-((θ₀ : ℂ) * I))
  have hsub : w - (r : ℂ) = (z - (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) * Complex.exp (-((θ₀ : ℂ) * I)) := by
    dsimp only [w]; rw [sub_mul, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hnorm : ‖w - (r : ℂ)‖ ≤ R₂ / 40 := by rw [hsub, cm1_norm_rot]; exact hz
  have hre := abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm)
  have him := (Complex.abs_im_le_norm _).trans hnorm
  simp only [sub_re, ofReal_re] at hre
  simp only [sub_im, ofReal_im, sub_zero] at him
  exact ⟨by linarith only [hre.1, hr_lo, hR₂], by nlinarith only [hre.2, hr_hi, hw, hR₂],
    by linarith only [him, hre.1, hr_lo, hR₂]⟩

theorem cm1FatWedge_ball_sub {R₂ w_ext θ₀ r : ℝ} (_hR₂ : 0 < R₂)
    (hr_lo : (9 / 10 : ℝ) * R₂ < r) (hr_hi : r < w_ext * R₂) :
    ball ((r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) (r / 4) ⊆ cm1FatWedge R₂ w_ext θ₀ := by
  intro z hz
  rw [mem_ball, dist_eq_norm] at hz
  set w := z * Complex.exp (-((θ₀ : ℂ) * I))
  have hsub : w - (r : ℂ) = (z - (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) * Complex.exp (-((θ₀ : ℂ) * I)) := by
    dsimp only [w]; rw [sub_mul, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hnorm : ‖w - (r : ℂ)‖ < r / 4 := by rw [hsub, cm1_norm_rot]; exact hz
  have hre := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hnorm)
  have him := (Complex.abs_im_le_norm _).trans_lt hnorm
  simp only [sub_re, ofReal_re] at hre
  simp only [sub_im, ofReal_im, sub_zero] at him
  exact ⟨by linarith only [hre.1, hr_lo], by linarith only [hre.2, hr_hi],
    by linarith only [him, hre.1]⟩

theorem cm1FatWedge_thickening_sub_sector {R₂ w_ext θ₀ : ℝ} (hR₂ : 0 < R₂) (hw : 8 < w_ext) :
    thickening (spacerRS (R₂ / 15)) (cm1FatWedge R₂ w_ext θ₀) ⊆
      cm1PolarSector ((16 / 25 : ℝ) * R₂) ((3 / 2 : ℝ) * w_ext * R₂) θ₀ (Real.pi / 6) := by
  have hrs_le : spacerRS (R₂ / 15) < R₂ / 1000 := by
    have hC : 1 ≤ universalStableCurvatureConstant := universalStableCurvatureConstant_ge_one
    unfold spacerRS spacerRho
    have h1 : R₂ / 15 / universalStableCurvatureConstant ≤ R₂ / 15 := div_le_self (by positivity) hC
    nlinarith only [h1, hR₂]
  intro z hz
  obtain ⟨y, hy, hzy⟩ := Metric.mem_thickening_iff.mp hz
  set w := z * Complex.exp (-((θ₀ : ℂ) * I))
  set wy := y * Complex.exp (-((θ₀ : ℂ) * I))
  have hdiff : ‖w - wy‖ < R₂ / 1000 := by
    have h1 : w - wy = (z - y) * Complex.exp (-((θ₀ : ℂ) * I)) := by dsimp [w, wy]; ring
    rw [h1, cm1_norm_rot]; exact (dist_eq_norm z y ▸ hzy).trans hrs_le
  have hre_d := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hdiff)
  have him_d := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hdiff)
  simp only [sub_re, sub_im] at hre_d him_d
  have hw_re_lo : (16 / 25 : ℝ) * R₂ < w.re := by linarith only [hy.1, hre_d.1, hR₂]
  have hw_re_hi : w.re < (5 / 4 : ℝ) * w_ext * R₂ + R₂ / 1000 := by linarith only [hy.2.1, hre_d.2]
  have hw_im_le : |w.im| < (1 / 3 : ℝ) * w.re + (4 / 3000 : ℝ) * R₂ := by
    have h1 : |w.im| ≤ |wy.im| + |w.im - wy.im| := by
      have := abs_add_le wy.im (w.im - wy.im); rwa [add_sub_cancel] at this
    have h2 : |w.im - wy.im| < R₂ / 1000 := abs_lt.mpr him_d
    linarith only [h1, h2, hy.2.2, hre_d.1]
  have hw_norm_eq : ‖w‖ = ‖z‖ := cm1_norm_rot θ₀ z
  have hz_lo : (16 / 25 : ℝ) * R₂ < ‖z‖ := by
    rw [← hw_norm_eq]; exact hw_re_lo.trans_le (Complex.re_le_norm w)
  have hz_hi : ‖z‖ < (3 / 2 : ℝ) * w_ext * R₂ := by
    rw [← hw_norm_eq]
    have hsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hre0 : 0 < w.re := by linarith only [hw_re_lo, hR₂]
    have hwR : 0 < w_ext * R₂ := mul_pos (by linarith only [hw]) hR₂
    have hre_bound : w.re ≤ (13 / 10 : ℝ) * (w_ext * R₂) := by nlinarith only [hw_re_hi, hw, hR₂]
    have him_bound : |w.im| ≤ (1 / 2 : ℝ) * (w_ext * R₂) := by nlinarith only [hw_im_le, hre_bound, hw, hR₂]
    have hre_sq : w.re ^ 2 ≤ ((13 / 10 : ℝ) * (w_ext * R₂)) ^ 2 := pow_le_pow_left₀ hre0.le hre_bound 2
    have him_sq : w.im ^ 2 ≤ ((1 / 2 : ℝ) * (w_ext * R₂)) ^ 2 := by
      rw [← sq_abs w.im]; exact pow_le_pow_left₀ (abs_nonneg _) him_bound 2
    have hlt_sq : ‖w‖ ^ 2 < ((3 / 2 : ℝ) * w_ext * R₂) ^ 2 := by
      rw [hsq]
      have hpos_sq : 0 < (w_ext * R₂) ^ 2 := sq_pos_of_pos hwR
      nlinarith only [hre_sq, him_sq, hpos_sq,
        show ((13 / 10 : ℝ) * (w_ext * R₂)) ^ 2 = (169 / 100 : ℝ) * (w_ext * R₂) ^ 2 by ring,
        show ((1 / 2 : ℝ) * (w_ext * R₂)) ^ 2 = (25 / 100 : ℝ) * (w_ext * R₂) ^ 2 by ring,
        show ((3 / 2 : ℝ) * w_ext * R₂) ^ 2 = (225 / 100 : ℝ) * (w_ext * R₂) ^ 2 by ring]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hlt_sq
  have hw_re_pos : 0 < w.re := by linarith only [hw_re_lo, hR₂]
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
    have hre_le : w.re ≤ ‖w‖ := Complex.re_le_norm w
    linarith only [hw_im_le, hw_re_lo, hre_le, hR₂]
  have hw_arg_pi6 : |Complex.arg w| < Real.pi / 6 := by
    by_contra hge; push Not at hge
    have hmono := Real.strictMonoOn_sin.monotoneOn
      (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ : Real.pi / 6 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
      ⟨by linarith [abs_nonneg (Complex.arg w), Real.pi_pos], hw_arg_lt.le⟩ hge
    linarith only [hmono, hsin_lt]
  exact ⟨hz_lo, hz_hi, hw_re_pos, hw_arg_pi6⟩

/-! ## 2. Preconnected `ChartTilt` section uniqueness, `ChartTilt` from `AlmostFlatMultigraph`, and variation helper -/

/-- Uniqueness of continuous horizontal sections with `ChartTilt ... spacerKappa` on a preconnected set. -/
theorem cm1_horizontal_chartTilt_eqOn_of_preconnected
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {S : Set ℂ} (hconn : IsPreconnected S) {z₀ : ℂ} (hz₀ : z₀ ∈ S)
    {φ₁ φ₂ : ℂ → barrierRegularLocus ctx.Q}
    (hcont₁ : ContinuousOn φ₁ S) (hcont₂ : ContinuousOn φ₂ S)
    (hproj₁ : ∀ z ∈ S, spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (φ₁ z)) = z)
    (hproj₂ : ∀ z ∈ S, spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (φ₂ z)) = z)
    (htilt₁ : ∀ z ∈ S, ChartTilt (regularLocusCartesian ctx.Q) verticalUnit spacerKappa (φ₁ z))
    (hstart : φ₁ z₀ = φ₂ z₀) :
    EqOn φ₁ φ₂ S := by
  obtain ⟨_, _, regX, _, _, _⟩ :=
    canonical_domain_regular_stable_immersion ctx.hδ ctx.U ctx.hU ctx.flat ctx.hq ctx.hQ ctx.core
      ctx.harmonic (barrierRegularLocus ctx.Q) (barrierRegularLocus_inside ctx.Q)
      (barrierRegularLocus_regular ctx.Q)
  let A : Set ℂ := {z ∈ S | φ₁ z = φ₂ z}
  let B : Set ℂ := {z ∈ S | φ₁ z ≠ φ₂ z}
  have hA_nhds : ∀ z ∈ A, ∃ U_z : Set ℂ, IsOpen U_z ∧ z ∈ U_z ∧ U_z ∩ S ⊆ A := by
    intro z ⟨hzS, hzeq⟩
    obtain ⟨O, hO_nhds, hO_inj⟩ :=
      horizontal_locally_injective_of_chart_tilt regX (by norm_num [spacerKappa]) (htilt₁ z hzS)
    have h1 : ∀ᶠ z' in 𝓝[S] z, φ₁ z' ∈ O := (hcont₁ z hzS).eventually hO_nhds
    have h2 : ∀ᶠ z' in 𝓝[S] z, φ₂ z' ∈ O := (hcont₂ z hzS).eventually (hzeq ▸ hO_nhds)
    obtain ⟨U_z, hUz_open, hz_Uz, hUz_sub⟩ := mem_nhdsWithin.mp (h1.and h2)
    refine ⟨U_z, hUz_open, hz_Uz, fun z' ⟨hz'U, hz'S⟩ => ⟨hz'S, ?_⟩⟩
    obtain ⟨hφ1O, hφ2O⟩ := hUz_sub ⟨hz'U, hz'S⟩
    exact hO_inj hφ1O hφ2O ((hproj₁ z' hz'S).trans (hproj₂ z' hz'S).symm)
  have hB_nhds : ∀ z ∈ B, ∃ V_z : Set ℂ, IsOpen V_z ∧ z ∈ V_z ∧ V_z ∩ S ⊆ B := by
    intro z ⟨hzS, hzne⟩
    obtain ⟨W₁, W₂, hW₁, hW₂, h1, h2, hdisj⟩ := t2_separation hzne
    have hev : ∀ᶠ z' in 𝓝[S] z, φ₁ z' ∈ W₁ ∧ φ₂ z' ∈ W₂ :=
      ((hcont₁ z hzS).eventually (hW₁.mem_nhds h1)).and ((hcont₂ z hzS).eventually (hW₂.mem_nhds h2))
    obtain ⟨V_z, hVz_open, hz_Vz, hVz_sub⟩ := mem_nhdsWithin.mp hev
    refine ⟨V_z, hVz_open, hz_Vz, fun z' ⟨hz'V, hz'S⟩ => ⟨hz'S, fun heq => ?_⟩⟩
    obtain ⟨hφ1, hφ2⟩ := hVz_sub ⟨hz'V, hz'S⟩
    exact Set.disjoint_left.mp hdisj hφ1 (heq ▸ hφ2)
  let U_set : Set ℂ := ⋃ z : A, Classical.choose (hA_nhds z.1 z.2)
  let V_set : Set ℂ := ⋃ z : B, Classical.choose (hB_nhds z.1 z.2)
  have hU_open : IsOpen U_set := isOpen_iUnion fun z => (Classical.choose_spec (hA_nhds z.1 z.2)).1
  have hV_open : IsOpen V_set := isOpen_iUnion fun z => (Classical.choose_spec (hB_nhds z.1 z.2)).1
  have hU_sub : U_set ∩ S ⊆ A := by
    rintro z ⟨hzU, hzS⟩; obtain ⟨a, hzUa⟩ := mem_iUnion.mp hzU
    exact (Classical.choose_spec (hA_nhds a.1 a.2)).2.2 ⟨hzUa, hzS⟩
  have hV_sub : V_set ∩ S ⊆ B := by
    rintro z ⟨hzV, hzS⟩; obtain ⟨b, hzVb⟩ := mem_iUnion.mp hzV
    exact (Classical.choose_spec (hB_nhds b.1 b.2)).2.2 ⟨hzVb, hzS⟩
  have hcov : S ⊆ U_set ∪ V_set := fun z hzS => by
    by_cases h : φ₁ z = φ₂ z
    · exact Or.inl (mem_iUnion.mpr ⟨⟨z, hzS, h⟩, (Classical.choose_spec (hA_nhds z ⟨hzS, h⟩)).2.1⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨z, hzS, h⟩, (Classical.choose_spec (hB_nhds z ⟨hzS, h⟩)).2.1⟩)
  have hneU : (S ∩ U_set).Nonempty :=
    ⟨z₀, hz₀, mem_iUnion.mpr ⟨⟨z₀, hz₀, hstart⟩, (Classical.choose_spec (hA_nhds z₀ ⟨hz₀, hstart⟩)).2.1⟩⟩
  intro z hzS
  by_contra hne
  have hneV : (S ∩ V_set).Nonempty :=
    ⟨z, hzS, mem_iUnion.mpr ⟨⟨z, hzS, hne⟩, (Classical.choose_spec (hB_nhds z ⟨hzS, hne⟩)).2.1⟩⟩
  obtain ⟨w, hwS, hwU, hwV⟩ := hconn U_set V_set hU_open hV_open hcov hneU hneV
  exact (hV_sub ⟨hwV, hwS⟩).2 (hU_sub ⟨hwU, hwS⟩).2

/-- Converts a horizontal `AlmostFlatMultigraph` with slope `≤ 1 / 10 ^ 6` into `ChartTilt ... spacerKappa`. -/
private theorem cm1_chartTilt_of_almostFlat
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ_g : ℂ → barrierRegularLocus ctx.Q} {u_g : ℂ → ℝ} {r₂ R₂ α τ₁ θ_c : ℝ} {m₀ : ℕ}
    (hτ0 : 0 ≤ τ₁) (hτ1 : τ₁ ≤ 1 / 10 ^ 6)
    (mg_g : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r₂ R₂ α m₀ τ₁)
    {z : ℂ} (hre_pos : 0 < (z * Complex.exp (-((θ_c : ℂ) * I))).re)
    (hmem : cm1SectorLog θ_c z ∈ almostFlatLogRegion r₂ R₂ α m₀) :
    ChartTilt (regularLocusCartesian ctx.Q) verticalUnit spacerKappa (Ψ_g (cm1SectorLog θ_c z)) := by
  obtain ⟨_, _, regX, _, _, _⟩ :=
    canonical_domain_regular_stable_immersion ctx.hδ ctx.U ctx.hU ctx.flat ctx.hq ctx.hQ ctx.core
      ctx.harmonic (barrierRegularLocus ctx.Q) (barrierRegularLocus_inside ctx.Q)
      (barrierRegularLocus_regular ctx.Q)
  have hlog_sm := cm1_sectorLog_contDiffAt hre_pos
  have hlog_fd := cm1_sectorLog_hasFDerivAt hre_pos
  have hnhds : cm1SectorLog θ_c ⁻¹' almostFlatLogRegion r₂ R₂ α m₀ ∩
      {x : ℂ | 0 < (x * Complex.exp (-((θ_c : ℂ) * I))).re} ∈ 𝓝 z :=
    inter_mem (hlog_sm.continuousAt.preimage_mem_nhds ((isOpen_almostFlatLogRegion _ _ _ _).mem_nhds hmem))
      ((isOpen_lt continuous_const (Complex.continuous_re.comp
        (continuous_id.mul continuous_const))).mem_nhds hre_pos)
  have hgerm_X : regularLocusCartesian ctx.Q ∘ (fun x => Ψ_g (cm1SectorLog θ_c x)) =ᶠ[𝓝 z]
      euclideanGraph (fun x => u_g (cm1SectorLog θ_c x)) := by
    filter_upwards [hnhds] with x hx
    change regularLocusCartesian ctx.Q (Ψ_g (cm1SectorLog θ_c x)) = _
    have hgr : regularLocusCartesian ctx.Q (Ψ_g (cm1SectorLog θ_c x)) =
        logarithmicGraph u_g (cm1SectorLog θ_c x) := by simpa using mg_g.graph _ hx.1
    rw [hgr]; ext k; fin_cases k <;> simp [logarithmicGraph, euclideanGraph, cm1_sectorLog_exp hx.2]
  have hv_sm : ContDiffAt ℝ ∞ (fun x => u_g (cm1SectorLog θ_c x)) z := (mg_g.smooth _ hmem).comp z hlog_sm
  have hφ_cont : ContinuousAt (fun x => Ψ_g (cm1SectorLog θ_c x)) z :=
    (mg_g.continuous.continuousAt ((isOpen_almostFlatLogRegion _ _ _ _).mem_nhds hmem)).comp hlog_sm.continuousAt
  have hznorm_pos : 0 < ‖z‖ := by
    have h1 := Complex.re_le_norm (z * Complex.exp (-((θ_c : ℂ) * I)))
    rw [cm1_norm_rot] at h1; linarith only [hre_pos, h1]
  have hslope_v : ∀ d : ℂ, |fderiv ℝ (fun x => regularLocusCartesian ctx.Q (Ψ_g (cm1SectorLog θ_c x)) 2) z d| ≤
      spacerKappa * ‖d‖ := by
    intro d
    have hgerm2 : (fun x => regularLocusCartesian ctx.Q (Ψ_g (cm1SectorLog θ_c x)) 2) =ᶠ[𝓝 z]
        (fun x => u_g (cm1SectorLog θ_c x)) := hgerm_X.mono fun x hx => congrFun hx 2
    rw [hgerm2.fderiv_eq]
    have hfd := (((mg_g.smooth _ hmem).differentiableAt (by simp)).hasFDerivAt.comp z hlog_fd).fderiv
    change |fderiv ℝ (u_g ∘ cm1SectorLog θ_c) z d| ≤ spacerKappa * ‖d‖
    rw [hfd, ContinuousLinearMap.comp_apply]
    set v : ℂ := d * z⁻¹
    have hlin : fderiv ℝ u_g (cm1SectorLog θ_c z) v =
        v.re * fderiv ℝ u_g (cm1SectorLog θ_c z) 1 + v.im * fderiv ℝ u_g (cm1SectorLog θ_c z) I := by
      have hv : v = v.re • (1 : ℂ) + v.im • I := by apply Complex.ext <;> simp
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hcs : (fderiv ℝ u_g (cm1SectorLog θ_c z) v) ^ 2 ≤
        (v.re ^ 2 + v.im ^ 2) * (fderiv ℝ u_g (cm1SectorLog θ_c z) 1 ^ 2 +
          fderiv ℝ u_g (cm1SectorLog θ_c z) I ^ 2) := by
      rw [hlin]; nlinarith [sq_nonneg (v.re * fderiv ℝ u_g (cm1SectorLog θ_c z) I -
        v.im * fderiv ℝ u_g (cm1SectorLog θ_c z) 1)]
    have hv_sq : v.re ^ 2 + v.im ^ 2 = ‖v‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hgr := mg_g.gradient _ hmem
    have hexp_2 : Real.exp (2 * (cm1SectorLog θ_c z).re) = ‖z‖ ^ 2 := by
      rw [cm1_sectorLog_re, show 2 * Real.log ‖z‖ = Real.log ‖z‖ + Real.log ‖z‖ by ring,
        Real.exp_add, Real.exp_log hznorm_pos]; ring
    rw [hv_sq] at hcs
    rw [hexp_2] at hgr
    have hsq_le : (fderiv ℝ u_g (cm1SectorLog θ_c z) v) ^ 2 ≤ (τ₁ * ‖d‖) ^ 2 := by
      have h1 : ‖v‖ ^ 2 * (τ₁ ^ 2 * ‖z‖ ^ 2) = (τ₁ * ‖d‖) ^ 2 := by
        dsimp only [v]; rw [norm_mul, norm_inv]; field_simp [hznorm_pos.ne']
      have h2 := mul_le_mul_of_nonneg_left hgr (sq_nonneg ‖v‖)
      linarith only [hcs, h1, h2]
    have habs : |fderiv ℝ u_g (cm1SectorLog θ_c z) v| ≤ τ₁ * ‖d‖ :=
      abs_le_of_sq_le_sq hsq_le (mul_nonneg hτ0 (norm_nonneg d))
    have hτk : τ₁ ≤ spacerKappa := by unfold spacerKappa; linarith only [hτ1]
    exact habs.trans (mul_le_mul_of_nonneg_right hτk (norm_nonneg d))
  exact chart_tilt_of_horizontal_section regX hφ_cont
    ((euclideanGraph_contDiffAt hv_sm).congr_of_eventuallyEq hgerm_X)
    (hgerm_X.mono fun x hx => by
      dsimp only [Function.comp_apply] at hx
      change spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (Ψ_g (cm1SectorLog θ_c x))) = x
      rw [hx]; apply Complex.ext <;> simp [spatialGraphProjection, euclideanGraph])
    spacerKappa_nonneg hslope_v

/-- `InjOn Ψ_g` on `almostFlatLogRegion r₂ R₂ α m₀` from strict vertical sheet ordering `hord`. -/
private theorem cm1_multigraph_injOn_of_ord
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ_g : ℂ → barrierRegularLocus ctx.Q} {u_g : ℂ → ℝ} {r₂ R₂ α τ₁ : ℝ} {m₀ : ℕ}
    (mg_g : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r₂ R₂ α m₀ τ₁)
    (hord : ∀ w ∈ almostFlatLogRegion r₂ R₂ α m₀,
      w + logarithmicGraphStep ∈ almostFlatLogRegion r₂ R₂ α m₀ →
      u_g w < u_g (w + logarithmicGraphStep)) :
    InjOn Ψ_g (almostFlatLogRegion r₂ R₂ α m₀) := by
  have hord_nat : ∀ (w : ℂ) (k : ℕ), 0 < k → w ∈ almostFlatLogRegion r₂ R₂ α m₀ →
      w + (k : ℂ) * logarithmicGraphStep ∈ almostFlatLogRegion r₂ R₂ α m₀ →
      u_g w < u_g (w + (k : ℂ) * logarithmicGraphStep) := by
    intro w k hk hw hw1
    induction k with
    | zero => omega
    | succ n ih =>
      rcases n with _ | n'
      · simpa using hord w hw (by simpa using hw1)
      · have hmid : w + ((n' + 1 : ℕ) : ℂ) * logarithmicGraphStep ∈ almostFlatLogRegion r₂ R₂ α m₀ := by
          have him1 := hw.2.2.1; have him2 := hw1.2.2.2
          have hre1 : (w + ((n' + 1 : ℕ) : ℂ) * logarithmicGraphStep).re = w.re := by
            simp [logarithmicGraphStep]
          have him_eq : (w + ((n' + 1 : ℕ) : ℂ) * logarithmicGraphStep).im =
              w.im + ((n' + 1 : ℕ) : ℝ) * (2 * Real.pi) := by simp [logarithmicGraphStep]
          have him_eq2 : (w + ((n' + 2 : ℕ) : ℂ) * logarithmicGraphStep).im =
              w.im + ((n' + 2 : ℕ) : ℝ) * (2 * Real.pi) := by simp [logarithmicGraphStep]
          rw [him_eq2] at him2
          refine ⟨by rw [hre1]; exact hw.1, by rw [hre1]; exact hw.2.1,
            by rw [him_eq]; nlinarith only [him1, Real.pi_pos, Nat.cast_nonneg (α := ℝ) (n' + 1)],
            by rw [him_eq]; push_cast at him2 ⊢; nlinarith only [him2, Real.pi_pos]⟩
        have hstep : w + ((n' + 2 : ℕ) : ℂ) * logarithmicGraphStep =
            (w + ((n' + 1 : ℕ) : ℂ) * logarithmicGraphStep) + logarithmicGraphStep := by
          push_cast; ring
        exact (ih (by omega) hmid).trans (hstep ▸ hord _ hmid (hstep ▸ hw1))
  intro w₁ hw₁ w₂ hw₂ heq
  have hg1 : regularLocusCartesian ctx.Q (Ψ_g w₁) = logarithmicGraph u_g w₁ := by simpa using mg_g.graph w₁ hw₁
  have hg2 : regularLocusCartesian ctx.Q (Ψ_g w₂) = logarithmicGraph u_g w₂ := by simpa using mg_g.graph w₂ hw₂
  have hlg : logarithmicGraph u_g w₁ = logarithmicGraph u_g w₂ := hg1.symm.trans ((congrArg _ heq).trans hg2)
  have hexp : Complex.exp w₁ = Complex.exp w₂ := by
    apply Complex.ext
    · simpa [logarithmicGraph] using congrFun hlg 0
    · simpa [logarithmicGraph] using congrFun hlg 1
  have hu : u_g w₁ = u_g w₂ := by simpa [logarithmicGraph] using congrFun hlg 2
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp.symm
  rcases lt_trichotomy k 0 with hneg | rfl | hpos
  · set n : ℕ := (-k).toNat
    have hne : w₁ = w₂ + (n : ℂ) * logarithmicGraphStep := by
      have hn : (n : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      have h1 : w₁ = w₂ + ((-k : ℤ) : ℂ) * (2 * Real.pi * I) := by
        rw [hk]; push_cast; ring
      rw [h1, ← hn]; unfold logarithmicGraphStep; push_cast; ring
    have hlt := hord_nat w₂ n (by omega) hw₂ (hne ▸ hw₁)
    rw [← hne, hu] at hlt; exact False.elim (lt_irrefl _ hlt)
  · simpa using hk.symm
  · set n : ℕ := k.toNat
    have hne : w₂ = w₁ + (n : ℂ) * logarithmicGraphStep := by
      have hn : (n : ℤ) = k := Int.toNat_of_nonneg (by omega)
      rw [hk, ← hn]; unfold logarithmicGraphStep; push_cast; ring
    have hlt := hord_nat w₁ n (by omega) hw₁ (hne ▸ hw₂)
    rw [← hne, hu] at hlt; exact False.elim (lt_irrefl _ hlt)

/-- Euclidean distance in `𝔼` is bounded by horizontal projection distance plus vertical height difference. -/
private theorem cm1_euclidean_dist_le_horiz_add_vert (x y : 𝔼) :
    dist x y ≤ ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv x) -
      spatialGraphProjection 0 1 (surfaceCartesianEquiv y)‖ +
      |surfaceCartesianEquiv x 2 - surfaceCartesianEquiv y 2| := by
  rw [dist_eq_norm]
  have hsq : ‖x - y‖ ^ 2 =
      ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv x) -
        spatialGraphProjection 0 1 (surfaceCartesianEquiv y)‖ ^ 2 +
      |surfaceCartesianEquiv x 2 - surfaceCartesianEquiv y 2| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq_abs]
    have hx : ∀ i, surfaceCartesianEquiv x i = x i := fun _ => rfl
    have hy : ∀ i, surfaceCartesianEquiv y i = y i := fun _ => rfl
    simp only [dotProduct, Fin.sum_univ_three, PiLp.sub_apply, spatialGraphProjection,
      sub_re, sub_im, hx, hy]
    change (x 0 - y 0) * (x 0 - y 0) + (x 1 - y 1) * (x 1 - y 1) + (x 2 - y 2) * (x 2 - y 2) =
      (x 0 - y 0) * (x 0 - y 0) + (x 1 - y 1) * (x 1 - y 1) + (x 2 - y 2) ^ 2
    ring
  apply le_of_sq_le_sq _ (add_nonneg (norm_nonneg _) (abs_nonneg _))
  rw [hsq]
  nlinarith [norm_nonneg (spatialGraphProjection 0 1 (surfaceCartesianEquiv x) -
    spatialGraphProjection 0 1 (surfaceCartesianEquiv y)),
    abs_nonneg (surfaceCartesianEquiv x 2 - surfaceCartesianEquiv y 2)]

/-! ## 3. Single-ray middle-sheet extension on `cm1FatWedge` -/

/-- Extends the middle sheet at angle `θ_mid ∈ (α + 2π (k_M - 1), α + 2π (k_M + m + 1))` across
all of `cm1FatWedge R₂ w_ext θ_mid`, trapped strictly between the fixed walls `(u₁, u₃)` built
from `(θ_lo_w, θ_hi_w)`, with `ChartTilt ... spacerKappa`, Harnack gap `≤ w₀`, and lower-wall
curvature bound `≤ ε / (20000 * ‖z‖)`. -/
theorem cm1_spacer_extend_ray_wedge
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ_g : ℂ → barrierRegularLocus ctx.Q} {u_g : ℂ → ℝ}
    {r₂ r_E R₂ w_ext ε δ α τ₁ : ℝ} {m₀ B_w k_M m Mc : ℕ}
    (hw : 8 < w_ext) (hε : 0 < ε) (hε_le : ε ≤ 1 / 10 ^ 6)
    (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 10 ^ 8)
    (hδ_32 : δ ≤ (1 / 2 : ℝ) * spacerCorII31Delta ((3 / 2 : ℝ) * w_ext))
    (hr₂ : 0 < r₂) (hr2E : 2 * r₂ ≤ r_E) (h48rE : 48 * r_E < R₂)
    (hRf : 48 * w_ext * R₂ < ctx.Rf) (ha_slab : ctx.a_slab < r_E / 2)
    (hτ0 : 0 ≤ τ₁) (hτ1 : τ₁ ≤ 1 / 10 ^ 6)
    (hMc_ge : 20 * w_ext + 3 ≤ (Mc : ℝ)) (hMc_pos : 1 ≤ Mc)
    (hkM_lo : B_w + 4 ≤ k_M) (hkM_Mc : Mc + 3 ≤ k_M)
    (hm₀_hi : k_M + m + max B_w Mc + 6 ≤ m₀)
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
    (hesc : ∃ w_η ∈ almostFlatLogRegion r₂ r_E α m₀, CM1SpacerEscape ctx r_E (Ψ_g w_η : ℂ))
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
    {θ_mid θ_lo_w θ_hi_w : ℝ}
    (hθ_lo : α + 2 * Real.pi * ((k_M - 1 : ℕ) : ℝ) < θ_mid)
    (hθ_hi : θ_mid < α + 2 * Real.pi * (((k_M - 1) + (m + 2) : ℕ) : ℝ))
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
    ∃ φ : ℂ → barrierRegularLocus ctx.Q,
      ContinuousOn φ (cm1FatWedge R₂ w_ext θ_mid) ∧
      EqOn φ (fun z => Ψ_g (cm1SectorLog θ_mid z)) (closedBall k₀ (R₂ / 40)) ∧
      (∀ z ∈ cm1FatWedge R₂ w_ext θ_mid,
        spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (φ z)) = z ∧
        u₁ z < regularLocusCartesian ctx.Q (φ z) 2 ∧
        regularLocusCartesian ctx.Q (φ z) 2 < u₃ z ∧
        ChartTilt (regularLocusCartesian ctx.Q) verticalUnit spacerKappa (φ z)) ∧
      (∀ z ∈ U_sec, ContDiffAt ℝ ∞ u₁ z ∧ MinimalGraphEquation u₁ z ∧
        chartCurvatureScale (euclideanGraph u₁) z ≤ ε / (20000 * ‖z‖)) ∧
      (∀ x ρ, closedBall x ρ ⊆ U_sec → ∀ z ∈ closedBall x ρ, |u₁ z - u₁ x| ≤ spacerDeltaW * ‖z - x‖) ∧
      (∀ z ∈ cm1FatWedge R₂ w_ext θ_mid,
        u₃ z - u₁ z ≤ minimalGraphSeparationHarnackConstant ^
          spacerCorII31HarnackSteps ((3 / 2 : ℝ) * w_ext) * (δ * R₂)) := by
  intro U_sec k₀ u₁ u₃
  have hpi : 0 < Real.pi := Real.pi_pos
  have hR₂_pos : 0 < R₂ := by linarith only [hr₂, hr2E, h48rE]
  have hrE_pos : 0 < r_E := by linarith only [hr₂, hr2E]
  -- Step 1: Extract sector wall properties, presence at `k₀`, and Harnack gap on `Ω`.
  have hwalls := cm1_spacer_two_walls_harnack_on_sector ctx hw hε hε_le hδ hδ_le hr₂ hr2E h48rE hRf
    hτ0 hτ1 (k_M := k_M - 1) (m := m + 2) (by omega) (by omega)
    mg_g hord hheight hgap_all hgap_outer hpres mg_lo1 mg_lo2 hcurv_lo hmatch_lo mg_hi1 mg_hi2
    hmatch_hi hθ_lo hθ_hi hn_lo hn_hi hθlo_exp hθhi_exp
  obtain ⟨hsm_w, hmin_w, hlip_w, hwall_lo, hwall_hi, hheight_w, hcurv_u₁, hord_w, hharnack_w,
    hpresBelow, hpresAbove⟩ := hwalls
  let Ω := cm1PolarSector ((16 / 25 : ℝ) * R₂) ((3 / 2 : ℝ) * w_ext * R₂) θ_mid (Real.pi / 6)
  let K := cm1FatWedge R₂ w_ext θ_mid
  let φ₀ : ℂ → barrierRegularLocus ctx.Q := fun z => Ψ_g (cm1SectorLog θ_mid z)
  let w₀ : ℝ := minimalGraphSeparationHarnackConstant ^
    spacerCorII31HarnackSteps ((3 / 2 : ℝ) * w_ext) * (δ * R₂)
  have hΩ_sub_U : Ω ⊆ U_sec := fun z hz =>
    ⟨by linarith only [hz.1, hR₂_pos], by nlinarith only [hz.2.1, hw, hR₂_pos],
     hz.2.2.1, hz.2.2.2.trans (by linarith only [hpi])⟩
  have hK_margin : thickening (spacerRS (R₂ / 15)) K ⊆ Ω :=
    cm1FatWedge_thickening_sub_sector hR₂_pos hw
  have hK_sub_Ω : K ⊆ Ω := (self_subset_thickening (spacerRS_pos (by positivity)) K).trans hK_margin
  have hball_sub_K : closedBall k₀ (R₂ / 40) ⊆ K := by
    have hk₀_eq : k₀ = (((17 / 20 : ℝ) * R₂ : ℝ) : ℂ) * Complex.exp ((θ_mid : ℂ) * I) := by
      dsimp only [k₀]; push_cast; ring
    rw [hk₀_eq]
    exact cm1FatWedge_ray_closedBall_sub hR₂_pos hw le_rfl (by nlinarith only [hw, hR₂_pos])
  have hK_inter_ball : K ∩ closedBall k₀ (R₂ / 40) = closedBall k₀ (R₂ / 40) :=
    inter_eq_right.mpr hball_sub_K
  have hk₀_mem_K : k₀ ∈ K := hball_sub_K (mem_closedBall_self (by positivity))
  have hk₀_norm : ‖k₀‖ = (17 / 20 : ℝ) * R₂ := by
    dsimp only [k₀]
    rw [show ((17 / 20 : ℝ) * R₂ : ℂ) = (((17 / 20 : ℝ) * R₂ : ℝ) : ℂ) by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hk₀_rot : k₀ * Complex.exp (-((θ_mid : ℂ) * I)) = (((17 / 20 : ℝ) * R₂ : ℝ) : ℂ) := by
    dsimp only [k₀]; rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]; push_cast; ring
  have hball_sub_sec : closedBall k₀ (R₂ / 40) ⊆ cm1PolarSector (R₂ / 4) R₂ θ_mid (Real.pi / 3) := by
    have hk₀_in : k₀ ∈ cm1PolarSector ((R₂ / 4) / (1 - 1 / 20)) (R₂ / (1 + 1 / 20)) θ_mid (Real.pi / 4) :=
      ⟨by rw [hk₀_norm]; norm_num; linarith only [hR₂_pos],
       by rw [hk₀_norm]; norm_num; linarith only [hR₂_pos],
       by rw [hk₀_rot]; simp; positivity,
       by rw [hk₀_rot, Complex.arg_ofReal_of_nonneg (by positivity), abs_zero]; positivity⟩
    exact (closedBall_subset_closedBall (by rw [hk₀_norm]; linarith only [hR₂_pos])).trans
      (cm1_polarSector_closedBall_subset (β_out := Real.pi / 3) (c := 1 / 20) (by norm_num) (by norm_num)
        (by linarith [Real.pi_gt_three]) (by linarith only [hpi]) hk₀_in)
  have hsec_log_mem : ∀ z ∈ cm1PolarSector (R₂ / 4) R₂ θ_mid (Real.pi / 3),
      cm1SectorLog θ_mid z ∈ almostFlatLogRegion r₂ R₂ α m₀ := fun z hz => by
    have h1 : (1 : ℝ) ≤ ((k_M - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k_M - 1 by omega)
    have h2 : (((k_M - 1) + (m + 2) : ℕ) : ℝ) + 1 ≤ (m₀ : ℝ) := by
      exact_mod_cast (show (k_M - 1) + (m + 2) + 1 ≤ m₀ by omega)
    have harg := abs_lt.mp hz.2.2.2
    exact ⟨by rw [cm1_sectorLog_re]; exact Real.log_lt_log hr₂ (by linarith only [hz.1, hr₂, hr2E, h48rE]),
      by rw [cm1_sectorLog_re]; exact Real.log_lt_log (lt_trans (by positivity) hz.1) hz.2.1,
      by rw [cm1_sectorLog_im]; nlinarith only [hθ_lo, h1, harg.1, hpi],
      by rw [cm1_sectorLog_im]; nlinarith only [hθ_hi, h2, harg.2, hpi]⟩
  -- Step 2: Build the parameter-disk strip `φstrip` and escape continuum `K_ext` via `cm1_spacer_strip_and_escape`.
  obtain ⟨w_η, hw_η, K_e, hKe_conn, hKe_start, ⟨e, he_K, he_sph⟩, hKe_ball, hKe_near, hKe_low⟩ := hesc
  let k_start : ℤ := Int.ceil (α / (2 * Real.pi)) + 1
  have hk_start_lo : α + 2 * Real.pi ≤ 2 * Real.pi * (k_start : ℝ) := by
    have h1 : α / (2 * Real.pi) ≤ (Int.ceil (α / (2 * Real.pi)) : ℝ) := Int.le_ceil _
    have h2 : α ≤ (Int.ceil (α / (2 * Real.pi)) : ℝ) * (2 * Real.pi) := (div_le_iff₀ (by positivity)).mp h1
    dsimp only [k_start]; push_cast; linarith only [h2]
  have hk_start_hi : 2 * Real.pi * (k_start : ℝ) < α + 4 * Real.pi := by
    have h1 : (Int.ceil (α / (2 * Real.pi)) : ℝ) < α / (2 * Real.pi) + 1 := Int.ceil_lt_add_one _
    have h2 : (Int.ceil (α / (2 * Real.pi)) : ℝ) * (2 * Real.pi) < α + 2 * Real.pi := by
      have := mul_lt_mul_of_pos_right h1 (by positivity : 0 < 2 * Real.pi)
      rwa [add_mul, div_mul_cancel₀ _ (by positivity), one_mul] at this
    dsimp only [k_start]; push_cast; linarith only [h2]
  let m_sub : ℕ := m₀ - 3
  have hm_sub_pos : 1 ≤ m_sub := by dsimp [m_sub]; omega
  have hinj_g := cm1_multigraph_injOn_of_ord ctx mg_g hord
  have hstrip_esc := cm1_spacer_strip_and_escape ctx.hQ mg_g hinj_g hr₂ (by linarith only [hr₂, hr2E])
    (by linarith only [hr₂, hr2E, h48rE] : r_E < (19 / 20 : ℝ) * R₂)
    (by linarith only [hR₂_pos] : (19 / 20 : ℝ) * R₂ < R₂)
    hm_sub_pos (by linarith only [hk_start_lo, hpi])
    (by have hmcast : (m_sub : ℝ) = (m₀ : ℝ) - 3 := by
          dsimp [m_sub]; rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
        nlinarith only [hk_start_hi, hmcast, hpi])
    hw_η hKe_conn hKe_start he_K (fun z hz => ⟨hKe_ball hz, hKe_low z hz⟩) hKe_near
  obtain ⟨hstrip, K_ext, hKext_conn, hKext_start, he_Kext, hKext_sub, hKext_near⟩ := hstrip_esc
  let φstrip : ℝ × ℝ → ℂ := fun x =>
    (Ψ_g ((Real.log x.1 : ℂ) + ((x.2 + 2 * Real.pi * (k_start : ℝ) : ℝ) : ℂ) * I) : ℂ)
  -- Step 3: Verify `room`, `initial`, `initialLip`, and `shortPaths` for `spacer_corII31_middle_sheet_of_TI_lip`.
  have hR1_small : 9 * spacerR1 (R₂ / 15) < R₂ / 1000 := by
    have hC : 1 ≤ universalStableCurvatureConstant := universalStableCurvatureConstant_ge_one
    unfold spacerR1 spacerRS spacerRho
    have h1 : R₂ / 15 / universalStableCurvatureConstant ≤ R₂ / 15 := div_le_self (by positivity) hC
    nlinarith only [h1, hR₂_pos]
  have hroom : ∀ z ∈ Ω, ∀ P,
      ‖coordinateToEuclidean (P - wallMidpoint u₁ u₃ z)‖ ≤ 9 * spacerR1 (R₂ / 15) → P ∈ ctx.O := by
    intro z hz P hP
    apply ctx.roomO
    have htri := norm_add_le (coordinateToEuclidean (P - wallMidpoint u₁ u₃ z))
      (coordinateToEuclidean (wallMidpoint u₁ u₃ z))
    have hsum : coordinateToEuclidean (P - wallMidpoint u₁ u₃ z) +
        coordinateToEuclidean (wallMidpoint u₁ u₃ z) = coordinateToEuclidean P := by
      rw [← map_add, sub_add_cancel]
    rw [hsum] at htri
    have hmid_norm : ‖coordinateToEuclidean (wallMidpoint u₁ u₃ z)‖ ≤ 3 * ‖z‖ := by
      have h1 := cm1_euclidean_dist_le_horiz_add_vert (coordinateToEuclidean (wallMidpoint u₁ u₃ z)) 0
      rw [dist_zero_right, map_zero, map_zero, sub_zero, Pi.zero_apply, sub_zero, surfaceCartesian_toEuclidean] at h1
      have hpr : spatialGraphProjection 0 1 (wallMidpoint u₁ u₃ z) = z := by
        apply Complex.ext <;> simp [spatialGraphProjection, wallMidpoint]
      have hhh := hheight_w z (hΩ_sub_U hz)
      have hv : |wallMidpoint u₁ u₃ z 2| ≤ 2 * ‖z‖ := by
        simp only [wallMidpoint, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        have := abs_add_le (u₁ z) (u₃ z)
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith only [this, hhh.1, hhh.2]
      rw [hpr] at h1; linarith only [h1, hv]
    nlinarith only [htri, hP, hR1_small, hmid_norm, hz.2.1, hRf, hw, hR₂_pos]
  have hinitial : ∀ u ∈ K ∩ closedBall k₀ (R₂ / 40),
      spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (φ₀ u)) = u ∧
      (u₁ u < regularLocusCartesian ctx.Q (φ₀ u) 2 ∧ regularLocusCartesian ctx.Q (φ₀ u) 2 < u₃ u) ∧
      ChartTilt (regularLocusCartesian ctx.Q) verticalUnit spacerKappa (φ₀ u) := by
    intro u hu
    rw [hK_inter_ball] at hu
    have hu_sec := hball_sub_sec hu
    have hu_log := hsec_log_mem u hu_sec
    have hgr : regularLocusCartesian ctx.Q (φ₀ u) = logarithmicGraph u_g (cm1SectorLog θ_mid u) := by
      simpa [φ₀] using mg_g.graph _ hu_log
    refine ⟨?_, ?_, cm1_chartTilt_of_almostFlat ctx hτ0 hτ1 mg_g hu_sec.2.2.1 hu_log⟩
    · rw [hgr]; apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph, cm1_sectorLog_exp hu_sec.2.2.1]
    · have h2 : regularLocusCartesian ctx.Q (φ₀ u) 2 = u_g (cm1SectorLog θ_mid u) := by
        rw [hgr]; simp [logarithmicGraph]
      rw [h2]; exact hord_w u hu_sec
  have hinitialLip : ∀ x ∈ K ∩ closedBall k₀ (R₂ / 40), ∀ z ∈ K ∩ closedBall k₀ (R₂ / 40),
      |regularLocusCartesian ctx.Q (φ₀ z) 2 - regularLocusCartesian ctx.Q (φ₀ x) 2| ≤ ‖z - x‖ := by
    intro x hx z hz
    rw [hK_inter_ball] at hx hz
    have hval : ∀ y ∈ closedBall k₀ (R₂ / 40),
        regularLocusCartesian ctx.Q (φ₀ y) 2 = u_g (cm1SectorLog θ_mid y) := fun y hy => by
      have hgr : regularLocusCartesian ctx.Q (φ₀ y) = logarithmicGraph u_g (cm1SectorLog θ_mid y) := by
        simpa [φ₀] using mg_g.graph _ (hsec_log_mem y (hball_sub_sec hy))
      rw [hgr]; simp [logarithmicGraph]
    rw [hval z hz, hval x hx]
    have hdiff : ∀ y ∈ closedBall k₀ (R₂ / 40), DifferentiableAt ℝ (fun w => u_g (cm1SectorLog θ_mid w)) y := fun y hy =>
      ((mg_g.smooth _ (hsec_log_mem y (hball_sub_sec hy))).differentiableAt (by simp)).comp y
        (cm1_sectorLog_hasFDerivAt (hball_sub_sec hy).2.2.1).differentiableAt
    have hnb : ∀ y ∈ closedBall k₀ (R₂ / 40), ‖fderiv ℝ (fun w => u_g (cm1SectorLog θ_mid w)) y‖ ≤ 1 := by
      intro y hy
      have hy_sec := hball_sub_sec hy
      have hy_log := hsec_log_mem y hy_sec
      have hynorm : 0 < ‖y‖ := lt_trans (by positivity) hy_sec.1
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro d
      have hfd := (((mg_g.smooth _ hy_log).differentiableAt (by simp)).hasFDerivAt.comp y
        (cm1_sectorLog_hasFDerivAt hy_sec.2.2.1)).fderiv
      change ‖fderiv ℝ (u_g ∘ cm1SectorLog θ_mid) y d‖ ≤ 1 * ‖d‖
      rw [hfd, ContinuousLinearMap.comp_apply, Real.norm_eq_abs, one_mul]
      set v : ℂ := d * y⁻¹
      have hlin : fderiv ℝ u_g (cm1SectorLog θ_mid y) v =
          v.re * fderiv ℝ u_g (cm1SectorLog θ_mid y) 1 + v.im * fderiv ℝ u_g (cm1SectorLog θ_mid y) I := by
        have hv : v = v.re • (1 : ℂ) + v.im • I := by apply Complex.ext <;> simp
        conv_lhs => rw [hv]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hcs : (fderiv ℝ u_g (cm1SectorLog θ_mid y) v) ^ 2 ≤
          ‖v‖ ^ 2 * (fderiv ℝ u_g (cm1SectorLog θ_mid y) 1 ^ 2 + fderiv ℝ u_g (cm1SectorLog θ_mid y) I ^ 2) := by
        rw [hlin, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        nlinarith [sq_nonneg (v.re * fderiv ℝ u_g (cm1SectorLog θ_mid y) I -
          v.im * fderiv ℝ u_g (cm1SectorLog θ_mid y) 1)]
      have hgr := mg_g.gradient _ hy_log
      have hexp2 : Real.exp (2 * (cm1SectorLog θ_mid y).re) = ‖y‖ ^ 2 := by
        rw [cm1_sectorLog_re, show 2 * Real.log ‖y‖ = Real.log ‖y‖ + Real.log ‖y‖ by ring,
          Real.exp_add, Real.exp_log hynorm]; ring
      rw [hexp2] at hgr
      have hsq : (fderiv ℝ u_g (cm1SectorLog θ_mid y) v) ^ 2 ≤ (τ₁ * ‖d‖) ^ 2 := by
        have h1 : ‖v‖ ^ 2 * (τ₁ ^ 2 * ‖y‖ ^ 2) = (τ₁ * ‖d‖) ^ 2 := by
          dsimp only [v]; rw [norm_mul, norm_inv]; field_simp [hynorm.ne']
        have h2 := mul_le_mul_of_nonneg_left hgr (sq_nonneg ‖v‖)
        linarith only [hcs, h1, h2]
      exact (abs_le_of_sq_le_sq hsq (mul_nonneg hτ0 (norm_nonneg d))).trans
        (by nlinarith only [hτ1, norm_nonneg d])
    have hmv := (convex_closedBall k₀ (R₂ / 40)).norm_image_sub_le_of_norm_fderiv_le hdiff hnb hx hz
    rwa [Real.norm_eq_abs, one_mul] at hmv
  have hshortPaths : ∀ (S : Set ℂ) (ψ : ℂ → barrierRegularLocus ctx.Q), Convex ℝ S → S ⊆ K →
      K ∩ closedBall k₀ (R₂ / 40) ⊆ S → ContinuousOn ψ S → EqOn ψ φ₀ (K ∩ closedBall k₀ (R₂ / 40)) →
      (∀ u ∈ S, spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (ψ u)) = u ∧
        u₁ u < regularLocusCartesian ctx.Q (ψ u) 2 ∧ regularLocusCartesian ctx.Q (ψ u) 2 < u₃ u) →
      (∀ x ∈ S, ∀ z ∈ S, |regularLocusCartesian ctx.Q (ψ z) 2 - regularLocusCartesian ctx.Q (ψ x) 2| ≤ ‖z - x‖) →
      ∀ u ∈ S, ∃ (θp : ℝ) (πp : Path (φstrip ((2 / 5 : ℝ) * R₂, θp)) (ψ u : ℂ)) (L : ℝ),
        θp ∈ Icc (2 * Real.pi * ((k_M : ℤ) - 3 : ℤ)) (2 * Real.pi * ((k_M : ℤ) + (m : ℤ) : ℤ)) ∧
        (∀ t, πp t ∈ ball (0 : ℂ) 1) ∧
        (∀ t, t ≠ 0 → (2 / 5 : ℝ) * R₂ <
          ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv (ctx.Q (πp t) : 𝔼))‖) ∧
        eVariationOn (fun t => (ctx.Q (πp t) : 𝔼)) univ ≤ ENNReal.ofReal L ∧
        L < ((Mc : ℝ) - 1) * ((2 / 5 : ℝ) * R₂) ∧
        2 * (R₂ / 15) < min (((Mc : ℝ) - 1) * ((2 / 5 : ℝ) * R₂) - L)
          (min (ctx.Rf - ‖(ctx.Q (ψ u : ℂ) : 𝔼)‖)
            (‖spatialGraphProjection 0 1 (surfaceCartesianEquiv (ctx.Q (ψ u : ℂ) : 𝔼))‖ - (2 / 5 : ℝ) * R₂)) := by
    intro S ψ convS subSK initSubS contψ eqψ betψ lipψ u huS
    let ρ : ℝ := (2 / 5 : ℝ) * R₂
    let θp : ℝ := θ_mid - 2 * Real.pi * (k_start : ℝ)
    have hθp_mem : θp ∈ Icc (2 * Real.pi * ((k_M : ℤ) - 3 : ℤ)) (2 * Real.pi * ((k_M : ℤ) + (m : ℤ) : ℤ)) := by
      have hc1 : ((k_M - 1 : ℕ) : ℝ) = (k_M : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hc2 : (((k_M - 1) + (m + 2) : ℕ) : ℝ) = (k_M : ℝ) + (m : ℝ) + 1 := by
        have : (k_M - 1) + (m + 2) = k_M + m + 1 := by omega
        rw [this]; push_cast; ring
      dsimp only [θp]; push_cast
      exact ⟨by nlinarith only [hθ_lo, hk_start_hi, hc1, hpi],
        by nlinarith only [hθ_hi, hk_start_lo, hc2, hpi]⟩
    -- Radial leg `γ₁`: from `φstrip (ρ, θp)` to `(ψ k₀ : ℂ)` along `Ψ_g (log r(t) + i θ_mid)`.
    let r_leg : ℝ → ℝ := fun t => (1 - t) * ρ + t * ((17 / 20 : ℝ) * R₂)
    have hr_leg_bounds : ∀ t ∈ Icc (0 : ℝ) 1, ρ ≤ r_leg t ∧ r_leg t ≤ (17 / 20 : ℝ) * R₂ := fun t ht => by
      dsimp only [r_leg, ρ]; exact ⟨by nlinarith only [ht.1, ht.2, hR₂_pos], by nlinarith only [ht.1, ht.2, hR₂_pos]⟩
    have hreg_leg : ∀ t ∈ Icc (0 : ℝ) 1,
        (Real.log (r_leg t) : ℂ) + (θ_mid : ℂ) * I ∈ almostFlatLogRegion r₂ R₂ α m₀ := fun t ht => by
      have hrb := hr_leg_bounds t ht
      dsimp only [ρ] at hrb
      have h1 : (1 : ℝ) ≤ ((k_M - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k_M - 1 by omega)
      have h2 : (((k_M - 1) + (m + 2) : ℕ) : ℝ) + 1 ≤ (m₀ : ℝ) := by
        exact_mod_cast (show (k_M - 1) + (m + 2) + 1 ≤ m₀ by omega)
      exact ⟨by simpa using Real.log_lt_log hr₂ (by linarith only [hrb.1, hr₂, hr2E, h48rE]),
        by simpa using Real.log_lt_log (by linarith only [hrb.1, hR₂_pos]) (by linarith only [hrb.2, hR₂_pos]),
        by simp; nlinarith only [hθ_lo, h1, hpi],
        by simp; nlinarith only [hθ_hi, h2, hpi]⟩
    have hlog_k0 : (Real.log ((17 / 20 : ℝ) * R₂) : ℂ) + (θ_mid : ℂ) * I = cm1SectorLog θ_mid k₀ := by
      unfold cm1SectorLog; rw [hk₀_rot, Complex.ofReal_log (by positivity)]
    have hk0_in_init : k₀ ∈ K ∩ closedBall k₀ (R₂ / 40) := ⟨hk₀_mem_K, mem_closedBall_self (by positivity)⟩
    have hψk0_eq : (ψ k₀ : ℂ) = (Ψ_g ((Real.log ((17 / 20 : ℝ) * R₂) : ℂ) + (θ_mid : ℂ) * I) : ℂ) := by
      rw [eqψ hk0_in_init, hlog_k0]
    let γ₁ : Path (φstrip (ρ, θp)) (ψ k₀ : ℂ) :=
      { toFun := fun t => (Ψ_g ((Real.log (r_leg t) : ℂ) + (θ_mid : ℂ) * I) : ℂ)
        continuous_toFun := by
          have hr_cont : Continuous (fun t : unitInterval => r_leg t) :=
            ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
              (continuous_subtype_val.mul continuous_const)
          have hlog_cont : Continuous (fun t : unitInterval => (Real.log (r_leg t) : ℂ) + (θ_mid : ℂ) * I) :=
            (Complex.continuous_ofReal.comp (hr_cont.log fun t =>
              (lt_of_lt_of_le (by positivity : 0 < ρ) (hr_leg_bounds t t.2).1).ne')).add continuous_const
          exact continuous_subtype_val.comp
            (mg_g.continuous.comp_continuous hlog_cont fun t => hreg_leg t t.2)
        source' := by
          change (Ψ_g ((Real.log ((1 - (0 : ℝ)) * ρ + (0 : ℝ) * ((17 / 20 : ℝ) * R₂)) : ℂ) + (θ_mid : ℂ) * I) : ℂ) = _
          dsimp only [φstrip, θp]
          congr 2; simp only [sub_zero, one_mul, zero_mul, add_zero, sub_add_cancel]
        target' := by
          rw [hψk0_eq]
          change (Ψ_g ((Real.log ((1 - (1 : ℝ)) * ρ + (1 : ℝ) * ((17 / 20 : ℝ) * R₂)) : ℂ) + (θ_mid : ℂ) * I) : ℂ) = _
          congr 2; simp only [sub_self, zero_mul, one_mul, zero_add] }
    -- Straight-line leg `γ₂` in convex `S`: from `(ψ k₀ : ℂ)` to `(ψ u : ℂ)`.
    let seg_pt : ℝ → ℂ := fun t => (1 - t) • k₀ + t • u
    have hseg_mem : ∀ t ∈ Icc (0 : ℝ) 1, seg_pt t ∈ S := fun t ht =>
      convS (initSubS hk0_in_init) huS (sub_nonneg.mpr ht.2) ht.1 (by ring)
    let γ₂ : Path (ψ k₀ : ℂ) (ψ u : ℂ) :=
      { toFun := fun t => (ψ (seg_pt t) : ℂ)
        continuous_toFun := by
          have hs_cont : Continuous (fun t : unitInterval => seg_pt t) :=
            ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
              (continuous_subtype_val.smul continuous_const)
          exact continuous_subtype_val.comp (contψ.comp_continuous hs_cont fun t => hseg_mem t t.2)
        source' := by dsimp only [seg_pt]; simp
        target' := by dsimp only [seg_pt]; simp }
    let πp : Path (φstrip (ρ, θp)) (ψ u : ℂ) := γ₁.trans γ₂
    -- Bound variation of `γ₁` (`≤ R₂`) and `γ₂` (`≤ 4 * w_ext * R₂`).
    have hvar₁ : eVariationOn (fun t => (ctx.Q (γ₁ t) : 𝔼)) univ ≤ ENNReal.ofReal R₂ := by
      rw [param_disk_cross_path_eVariationOn γ₁ (fun z => (ctx.Q z : 𝔼))]
      apply spacer_eVariationOn_le_of_lipschitz hR₂_pos.le
      intro a ha b hb
      have h_ext : ∀ t ∈ Icc (0 : ℝ) 1, γ₁.extend t =
          (Ψ_g ((Real.log (r_leg t) : ℂ) + (θ_mid : ℂ) * I) : ℂ) := fun t ht => by
        rw [Path.extend_extends' γ₁ ⟨t, ht⟩]; rfl
      rw [h_ext a ha, h_ext b hb]
      have hdist := cm1_euclidean_dist_le_horiz_add_vert
        (ctx.Q (Ψ_g ((Real.log (r_leg a) : ℂ) + (θ_mid : ℂ) * I) : ℂ) : 𝔼)
        (ctx.Q (Ψ_g ((Real.log (r_leg b) : ℂ) + (θ_mid : ℂ) * I) : ℂ) : 𝔼)
      have hga : surfaceCartesianEquiv (ctx.Q (Ψ_g ((Real.log (r_leg a) : ℂ) + (θ_mid : ℂ) * I) : ℂ) : 𝔼) =
          logarithmicGraph u_g ((Real.log (r_leg a) : ℂ) + (θ_mid : ℂ) * I) := by
        simpa using mg_g.graph _ (hreg_leg a ha)
      have hgb : surfaceCartesianEquiv (ctx.Q (Ψ_g ((Real.log (r_leg b) : ℂ) + (θ_mid : ℂ) * I) : ℂ) : 𝔼) =
          logarithmicGraph u_g ((Real.log (r_leg b) : ℂ) + (θ_mid : ℂ) * I) := by
        simpa using mg_g.graph _ (hreg_leg b hb)
      rw [hga, hgb] at hdist
      have hpr : ∀ s ∈ Icc (0 : ℝ) 1,
          spatialGraphProjection 0 1 (logarithmicGraph u_g ((Real.log (r_leg s) : ℂ) + (θ_mid : ℂ) * I)) =
            (r_leg s : ℂ) * Complex.exp ((θ_mid : ℂ) * I) := fun s hs => by
        have hpos : 0 < r_leg s := lt_of_lt_of_le (by positivity) (hr_leg_bounds s hs).1
        have h1 : Complex.exp ((Real.log (r_leg s) : ℂ) + (θ_mid : ℂ) * I) =
            (r_leg s : ℂ) * Complex.exp ((θ_mid : ℂ) * I) := by
          rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hpos]
        rw [← h1]; apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
      have hhor : ‖spatialGraphProjection 0 1 (logarithmicGraph u_g ((Real.log (r_leg a) : ℂ) + (θ_mid : ℂ) * I)) -
          spatialGraphProjection 0 1 (logarithmicGraph u_g ((Real.log (r_leg b) : ℂ) + (θ_mid : ℂ) * I))‖ =
          ((17 / 20 : ℝ) * R₂ - ρ) * |a - b| := by
        rw [hpr a ha, hpr b hb, ← sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have hsub : r_leg a - r_leg b = ((17 / 20 : ℝ) * R₂ - ρ) * (a - b) := by dsimp [r_leg]; ring
        rw [hsub, abs_mul, abs_of_pos (by dsimp [ρ]; linarith only [hR₂_pos])]
      have hvert : |logarithmicGraph u_g ((Real.log (r_leg a) : ℂ) + (θ_mid : ℂ) * I) 2 -
          logarithmicGraph u_g ((Real.log (r_leg b) : ℂ) + (θ_mid : ℂ) * I) 2| ≤
          ((17 / 20 : ℝ) * R₂ - ρ) * |a - b| := by
        simp only [logarithmicGraph, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        let f : ℝ → ℝ := fun s => u_g ((Real.log (r_leg s) : ℂ) + (θ_mid : ℂ) * I)
        have hfd : ∀ s ∈ Icc (0 : ℝ) 1,
            HasDerivAt f (fderiv ℝ u_g ((Real.log (r_leg s) : ℂ) + (θ_mid : ℂ) * I) 1 *
              (((17 / 20 : ℝ) * R₂ - ρ) / r_leg s)) s := fun s hs => by
          have hrpos : 0 < r_leg s := lt_of_lt_of_le (by positivity) (hr_leg_bounds s hs).1
          have hr_d : HasDerivAt r_leg ((17 / 20 : ℝ) * R₂ - ρ) s := by
            have h1 := ((hasDerivAt_id s).const_sub 1).mul_const ρ
            have h2 := (hasDerivAt_id s).mul_const ((17 / 20 : ℝ) * R₂)
            exact (h1.add h2).congr_deriv (by ring)
          have hlog_d : HasDerivAt (fun x => (Real.log (r_leg x) : ℂ) + (θ_mid : ℂ) * I)
              ((((17 / 20 : ℝ) * R₂ - ρ) / r_leg s : ℝ) : ℂ) s := by
            have h1 := (hr_d.log hrpos.ne').ofReal_comp.add_const ((θ_mid : ℂ) * I)
            simpa [div_eq_mul_inv, mul_comm] using h1
          have hcomp := ((mg_g.smooth _ (hreg_leg s hs)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hlog_d
          exact hcomp.congr_deriv (by
            rw [show ((((17 / 20 : ℝ) * R₂ - ρ) / r_leg s : ℝ) : ℂ) =
              (((17 / 20 : ℝ) * R₂ - ρ) / r_leg s) • (1 : ℂ) by simp [Complex.real_smul],
              map_smul, smul_eq_mul, mul_comm])
        have hnb : ∀ s ∈ Icc (0 : ℝ) 1, ‖deriv f s‖ ≤ (17 / 20 : ℝ) * R₂ - ρ := fun s hs => by
          rw [Real.norm_eq_abs, (hfd s hs).deriv, abs_mul]
          have hrpos : 0 < r_leg s := lt_of_lt_of_le (by positivity) (hr_leg_bounds s hs).1
          have hgr := mg_g.gradient _ (hreg_leg s hs)
          have hre_eq : ((Real.log (r_leg s) : ℂ) + (θ_mid : ℂ) * I).re = Real.log (r_leg s) := by simp
          rw [hre_eq, show 2 * Real.log (r_leg s) = Real.log (r_leg s) + Real.log (r_leg s) by ring,
            Real.exp_add, Real.exp_log hrpos] at hgr
          have hnn := sq_nonneg (fderiv ℝ u_g ((Real.log (r_leg s) : ℂ) + (θ_mid : ℂ) * I) I)
          have hu1 : |fderiv ℝ u_g ((Real.log (r_leg s) : ℂ) + (θ_mid : ℂ) * I) 1| ≤ τ₁ * r_leg s :=
            abs_le_of_sq_le_sq (by nlinarith only [hgr, hnn]) (mul_nonneg hτ0 hrpos.le)
          rw [abs_of_pos (div_pos (by dsimp [ρ]; linarith only [hR₂_pos]) hrpos)]
          have h1 : |fderiv ℝ u_g ((Real.log (r_leg s) : ℂ) + (θ_mid : ℂ) * I) 1| *
              (((17 / 20 : ℝ) * R₂ - ρ) / r_leg s) ≤ (τ₁ * r_leg s) * (((17 / 20 : ℝ) * R₂ - ρ) / r_leg s) :=
            mul_le_mul_of_nonneg_right hu1 (div_nonneg (by dsimp [ρ]; linarith only [hR₂_pos]) hrpos.le)
          have h2 : (τ₁ * r_leg s) * (((17 / 20 : ℝ) * R₂ - ρ) / r_leg s) = τ₁ * ((17 / 20 : ℝ) * R₂ - ρ) := by
            field_simp [hrpos.ne']
          rw [h2] at h1
          dsimp [ρ] at h1 ⊢; nlinarith only [h1, hτ1, hR₂_pos]
        have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
          (fun s hs => (hfd s hs).differentiableAt) hnb hb ha
        rwa [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
      dsimp only [ρ] at hhor hvert
      nlinarith only [hdist, hhor, hvert, abs_nonneg (a - b), hR₂_pos]
    have hvar₂ : eVariationOn (fun t => (ctx.Q (γ₂ t) : 𝔼)) univ ≤ ENNReal.ofReal (4 * w_ext * R₂) := by
      rw [param_disk_cross_path_eVariationOn γ₂ (fun z => (ctx.Q z : 𝔼))]
      apply spacer_eVariationOn_le_of_lipschitz (by positivity)
      intro a ha b hb
      have h_ext : ∀ t ∈ Icc (0 : ℝ) 1, γ₂.extend t = (ψ (seg_pt t) : ℂ) := fun t ht => by
        rw [Path.extend_extends' γ₂ ⟨t, ht⟩]; rfl
      rw [h_ext a ha, h_ext b hb]
      have hdist := cm1_euclidean_dist_le_horiz_add_vert (ctx.Q (ψ (seg_pt a) : ℂ) : 𝔼) (ctx.Q (ψ (seg_pt b) : ℂ) : 𝔼)
      have hpa : spatialGraphProjection 0 1 (surfaceCartesianEquiv (ctx.Q (ψ (seg_pt a) : ℂ) : 𝔼)) = seg_pt a :=
        (betψ _ (hseg_mem a ha)).1
      have hpb : spatialGraphProjection 0 1 (surfaceCartesianEquiv (ctx.Q (ψ (seg_pt b) : ℂ) : 𝔼)) = seg_pt b :=
        (betψ _ (hseg_mem b hb)).1
      have hlip_ab := lipψ (seg_pt b) (hseg_mem b hb) (seg_pt a) (hseg_mem a ha)
      rw [hpa, hpb] at hdist
      have hseg_diff : ‖seg_pt a - seg_pt b‖ = ‖u - k₀‖ * |a - b| := by
        have h1 : seg_pt a - seg_pt b = (a - b) • (u - k₀) := by
          dsimp only [seg_pt]; simp only [Complex.real_smul]; push_cast; ring
        rw [h1, norm_smul, Real.norm_eq_abs, mul_comm]
      have huk0 : ‖u - k₀‖ ≤ 2 * w_ext * R₂ := by
        have htri := norm_sub_le u k₀
        have hu_le := (cm1FatWedge_norm_bounds hR₂_pos hw (subSK huS)).2
        nlinarith only [htri, hu_le, hk₀_norm, hw, hR₂_pos]
      have h2 : 2 * ‖seg_pt a - seg_pt b‖ ≤ 4 * w_ext * R₂ * |a - b| := by
        rw [hseg_diff]; nlinarith only [huk0, abs_nonneg (a - b)]
      linarith only [hdist, hlip_ab, h2]
    have hvar_tot : eVariationOn (fun t => (ctx.Q (πp t) : 𝔼)) univ ≤ ENNReal.ofReal (5 * w_ext * R₂) := by
      refine (spacer_eVariationOn_path_trans_le γ₁ γ₂ (fun z => (ctx.Q z : 𝔼))).trans ?_
      refine (add_le_add hvar₁ hvar₂).trans ?_
      rw [← ENNReal.ofReal_add hR₂_pos.le (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith only [hw, hR₂_pos])
    refine ⟨θp, πp, 5 * w_ext * R₂, hθp_mem, ?_, ?_, hvar_tot, ?_, ?_⟩
    · intro t
      dsimp only [πp]
      rw [Path.trans_apply]
      split_ifs
      · exact barrierRegularLocus_inside ctx.Q (Ψ_g _).2
      · exact barrierRegularLocus_inside ctx.Q (ψ _).2
    · intro t ht0
      dsimp only [πp]
      rw [Path.trans_apply]
      split_ifs with hhalf
      · have h2t_pos : 0 < 2 * (t : ℝ) := by
          have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun h => ht0 (Subtype.ext h.symm))
          linarith only [ht_pos]
        have h2t_mem : 2 * (t : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith only [t.2.1], by linarith only [hhalf]⟩
        have hgr : surfaceCartesianEquiv (ctx.Q (Ψ_g ((Real.log (r_leg (2 * (t : ℝ))) : ℂ) + (θ_mid : ℂ) * I) : ℂ) : 𝔼) =
            logarithmicGraph u_g ((Real.log (r_leg (2 * (t : ℝ))) : ℂ) + (θ_mid : ℂ) * I) := by
          simpa using mg_g.graph _ (hreg_leg _ h2t_mem)
        change ρ < ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv
          (ctx.Q (Ψ_g ((Real.log (r_leg (2 * (t : ℝ))) : ℂ) + (θ_mid : ℂ) * I) : ℂ) : 𝔼))‖
        rw [hgr]
        have hpr : spatialGraphProjection 0 1 (logarithmicGraph u_g ((Real.log (r_leg (2 * (t : ℝ))) : ℂ) + (θ_mid : ℂ) * I)) =
            Complex.exp ((Real.log (r_leg (2 * (t : ℝ))) : ℂ) + (θ_mid : ℂ) * I) := by
          apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
        rw [hpr, Complex.norm_exp]
        have hr_pos : 0 < r_leg (2 * (t : ℝ)) := lt_of_lt_of_le (by positivity) (hr_leg_bounds _ h2t_mem).1
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero,
          Real.exp_log hr_pos]
        dsimp only [r_leg, ρ]; nlinarith only [h2t_pos, hR₂_pos]
      · have hs_mem : 2 * (t : ℝ) - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith only [hhalf], by linarith only [t.2.2]⟩
        change ρ < ‖spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (ψ (seg_pt (2 * (t : ℝ) - 1))))‖
        rw [(betψ _ (hseg_mem _ hs_mem)).1]
        have hlo := (cm1FatWedge_norm_bounds hR₂_pos hw (subSK (hseg_mem _ hs_mem))).1
        dsimp only [ρ]; linarith only [hlo, hR₂_pos]
    · nlinarith only [hMc_ge, hw, hR₂_pos]
    · refine lt_min (by nlinarith only [hMc_ge, hw, hR₂_pos]) (lt_min ?_ ?_)
      · have hdist := cm1_euclidean_dist_le_horiz_add_vert (ctx.Q (ψ u : ℂ) : 𝔼) 0
        rw [dist_zero_right, map_zero, map_zero, sub_zero, Pi.zero_apply, sub_zero] at hdist
        have hbu := betψ u huS
        have hu_norm := (cm1FatWedge_norm_bounds hR₂_pos hw (subSK huS)).2
        have hhu := hheight_w u (hΩ_sub_U (hK_sub_Ω (subSK huS)))
        have hv_abs : |regularLocusCartesian ctx.Q (ψ u) 2| ≤ 2 * ‖u‖ :=
          abs_le.mpr ⟨by linarith only [hbu.2.1, (abs_le.mp hhu.1).1],
            by linarith only [hbu.2.2, (abs_le.mp hhu.2).2]⟩
        change 2 * (R₂ / 15) < ctx.Rf - ‖(ctx.Q (ψ u : ℂ) : 𝔼)‖
        have hpr_u : spatialGraphProjection 0 1 (surfaceCartesianEquiv (ctx.Q (ψ u : ℂ) : 𝔼)) = u := hbu.1
        rw [hpr_u] at hdist
        nlinarith only [hdist, hv_abs, hu_norm, hRf, hw, hR₂_pos]
      · have hpr_u : spatialGraphProjection 0 1 (surfaceCartesianEquiv (ctx.Q (ψ u : ℂ) : 𝔼)) = u := (betψ u huS).1
        rw [hpr_u]
        have hlo := (cm1FatWedge_norm_bounds hR₂_pos hw (subSK huS)).1
        linarith only [hlo, hR₂_pos]
  -- Step 4: Invoke `spacer_corII31_middle_sheet_of_TI_lip` on `K = cm1FatWedge R₂ w_ext θ_mid`!
  have hpresBelow_K : ∃ y, ctx.Y y ∈ trappedRegion (K ∩ closedBall k₀ (R₂ / 40)) u₁
      (fun z => regularLocusCartesian ctx.Q (φ₀ z) 2) := by
    rw [hK_inter_ball]
    obtain ⟨y, hy_mem, hy_lo, hy_hi⟩ := hpresBelow
    refine ⟨y, hy_mem, hy_lo, ?_⟩
    have hgr : regularLocusCartesian ctx.Q (φ₀ (spatialGraphProjection 0 1 (ctx.Y y))) =
        logarithmicGraph u_g (cm1SectorLog θ_mid (spatialGraphProjection 0 1 (ctx.Y y))) := by
      simpa [φ₀] using mg_g.graph _ (hsec_log_mem _ (hball_sub_sec hy_mem))
    simpa [hgr, logarithmicGraph] using hy_hi
  have hpresAbove_K : ∃ y, ctx.Y y ∈ trappedRegion (K ∩ closedBall k₀ (R₂ / 40))
      (fun z => regularLocusCartesian ctx.Q (φ₀ z) 2) u₃ := by
    rw [hK_inter_ball]
    obtain ⟨y, hy_mem, hy_lo, hy_hi⟩ := hpresAbove
    refine ⟨y, hy_mem, ?_, hy_hi⟩
    have hgr : regularLocusCartesian ctx.Q (φ₀ (spatialGraphProjection 0 1 (ctx.Y y))) =
        logarithmicGraph u_g (cm1SectorLog θ_mid (spatialGraphProjection 0 1 (ctx.Y y))) := by
      simpa [φ₀] using mg_g.graph _ (hsec_log_mem _ (hball_sub_sec hy_mem))
    simpa [hgr, logarithmicGraph] using hy_lo
  have hcont₀ : ContinuousOn φ₀ (K ∩ closedBall k₀ (R₂ / 40)) := by
    rw [hK_inter_ball]
    intro z hz
    have hz_sec := hball_sub_sec hz
    exact ((mg_g.continuous.continuousAt
      ((isOpen_almostFlatLogRegion _ _ _ _).mem_nhds (hsec_log_mem z hz_sec))).comp
      (cm1_sectorLog_contDiffAt hz_sec.2.2.1).continuousAt).continuousWithinAt
  let R₂' : ℝ := (19 / 20 : ℝ) * R₂
  have hR₂'_pos : 0 < R₂' := by dsimp [R₂']; positivity
  have hK_margin' : thickening (spacerRS (R₂' / 15)) K ⊆ Ω :=
    (thickening_mono (by
      have hCS : 0 < universalStableCurvatureConstant := lt_of_lt_of_le one_pos universalStableCurvatureConstant_ge_one
      unfold spacerRS spacerRho; dsimp [R₂']
      have h1 : (19 / 20 : ℝ) * R₂ / 15 / universalStableCurvatureConstant ≤
          R₂ / 15 / universalStableCurvatureConstant :=
        div_le_div_of_nonneg_right (by linarith only [hR₂_pos]) hCS.le
      nlinarith only [h1]) K).trans hK_margin
  have hw0_star' : w₀ ≤ spacerW0Star (R₂' / 15) := by
    have hδ' : (20 / 19 : ℝ) * δ ≤ spacerCorII31Delta ((3 / 2 : ℝ) * w_ext) := by
      have hp := spacerCorII31Delta_pos ((3 / 2 : ℝ) * w_ext)
      linarith only [hδ_32, hp]
    have h1 := spacer_corII31_delta_w0Star hR₂'_pos hδ'
    have heq : (20 / 19 : ℝ) * δ * R₂' = δ * R₂ := by dsimp [R₂']; ring
    rwa [heq] at h1
  have hroom' : ∀ z ∈ Ω, ∀ P,
      ‖coordinateToEuclidean (P - wallMidpoint u₁ u₃ z)‖ ≤ 9 * spacerR1 (R₂' / 15) → P ∈ ctx.O := by
    intro z hz P hP
    apply hroom z hz P
    refine hP.trans ?_
    have hCS : 0 < universalStableCurvatureConstant := lt_of_lt_of_le one_pos universalStableCurvatureConstant_ge_one
    unfold spacerR1 spacerRS spacerRho; dsimp [R₂']
    have h1 : (19 / 20 : ℝ) * R₂ / 15 / universalStableCurvatureConstant ≤
        R₂ / 15 / universalStableCurvatureConstant :=
      div_le_div_of_nonneg_right (by linarith only [hR₂_pos]) hCS.le
    nlinarith only [h1]
  have hshortPaths' : ∀ (S : Set ℂ) (ψ : ℂ → barrierRegularLocus ctx.Q), Convex ℝ S → S ⊆ K →
      K ∩ closedBall k₀ (R₂ / 40) ⊆ S → ContinuousOn ψ S → EqOn ψ φ₀ (K ∩ closedBall k₀ (R₂ / 40)) →
      (∀ u ∈ S, spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (ψ u)) = u ∧
        u₁ u < regularLocusCartesian ctx.Q (ψ u) 2 ∧ regularLocusCartesian ctx.Q (ψ u) 2 < u₃ u) →
      (∀ x ∈ S, ∀ z ∈ S, |regularLocusCartesian ctx.Q (ψ z) 2 - regularLocusCartesian ctx.Q (ψ x) 2| ≤ ‖z - x‖) →
      ∀ u ∈ S, ∃ (θp : ℝ) (πp : Path (φstrip ((2 / 5 : ℝ) * R₂, θp)) (ψ u : ℂ)) (L : ℝ),
        θp ∈ Icc (2 * Real.pi * ((k_M : ℤ) - 3 : ℤ)) (2 * Real.pi * ((k_M : ℤ) + (m : ℤ) : ℤ)) ∧
        (∀ t, πp t ∈ ball (0 : ℂ) 1) ∧
        (∀ t, t ≠ 0 → (2 / 5 : ℝ) * R₂ <
          ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv (ctx.Q (πp t) : 𝔼))‖) ∧
        eVariationOn (fun t => (ctx.Q (πp t) : 𝔼)) univ ≤ ENNReal.ofReal L ∧
        L < ((Mc : ℝ) - 1) * ((2 / 5 : ℝ) * R₂) ∧
        2 * (R₂' / 15) < min (((Mc : ℝ) - 1) * ((2 / 5 : ℝ) * R₂) - L)
          (min (ctx.Rf - ‖(ctx.Q (ψ u : ℂ) : 𝔼)‖)
            (‖spatialGraphProjection 0 1 (surfaceCartesianEquiv (ctx.Q (ψ u : ℂ) : 𝔼))‖ - (2 / 5 : ℝ) * R₂)) := by
    intro S ψ convS subSK initSubS contψ eqψ betψ lipψ u huS
    obtain ⟨θp, πp, L, h1, h2, h3, h4, h5, h6⟩ :=
      hshortPaths S ψ convS subSK initSubS contψ eqψ betψ lipψ u huS
    exact ⟨θp, πp, L, h1, h2, h3, h4, h5, lt_trans (by dsimp [R₂']; linarith only [hR₂_pos]) h6⟩
  obtain ⟨φ, hφ_cont, hφ_eq, hφ_all, -⟩ := spacer_corII31_middle_sheet_of_TI_lip
    ctx.hδ ctx.U ctx.hU ctx.flat ctx.hγ ctx.hq ctx.hQ ctx.hReg ctx.core ctx.harmonic
    ctx.continuousY ctx.regularY ctx.minimalY ctx.properY ctx.avoid
    (fun z hz => (hsm_w z (hΩ_sub_U hz)).1.continuousAt.continuousWithinAt)
    (fun z hz => (hsm_w z (hΩ_sub_U hz)).2.continuousAt.continuousWithinAt)
    spacerDeltaW_nonneg le_rfl
    (fun x ρ hsub z hz => hlip_w x ρ (hsub.trans hΩ_sub_U) z hz)
    (fun z hz => hwall_lo z (hΩ_sub_U hz)) (fun z hz => hwall_hi z (hΩ_sub_U hz))
    hR₂'_pos (fun z hz => (hharnack_w z hz).2) hw0_star'
    hroom' (cm1FatWedge_convex R₂ w_ext θ_mid) (cm1FatWedge_isBounded hR₂_pos hw) hK_margin'
    hk₀_mem_K (by positivity) φ₀ hcont₀ hinitial hinitialLip hpresBelow_K hpresAbove_K
    hstrip ctx.nearSub ctx.connNear (fun w hwN => (abs_le.mp (ctx.nearSlab w hwN)).2)
    ctx.farBig (θη := (0 : ℝ))
    ⟨by linarith only [hpi], by have : (1 : ℝ) ≤ (m_sub : ℝ) := by exact_mod_cast hm_sub_pos
                                nlinarith only [this, hpi]⟩
    hKext_conn hKext_start he_Kext he_sph hKext_sub hKext_near
    (by linarith only [hr₂, hr2E, h48rE] : 4 * r_E < (2 / 5 : ℝ) * R₂)
    (by dsimp [R₂']; linarith only [hR₂_pos] : (2 / 5 : ℝ) * R₂ < R₂')
    (by linarith only [ha_slab, hr₂, hr2E, h48rE])
    (i₂ := 0) (kM := (k_M : ℤ) - 3) (kP := (k_M : ℤ) + (m : ℤ)) (i₃ := (k_M : ℤ) + (m : ℤ) + (Mc : ℤ))
    hMc_pos le_rfl (by omega) (by omega) (by omega) (by dsimp [m_sub]; omega)
    hshortPaths'
  rw [hK_inter_ball] at hφ_eq
  exact ⟨φ, hφ_cont, hφ_eq, hφ_all,
    fun z hz => ⟨(hsm_w z hz).1, (hmin_w z hz).1, hcurv_u₁ z hz⟩,
    fun x ρ hsub z hz => (hlip_w x ρ hsub z hz).1,
    fun z hz => (hharnack_w z (hK_sub_Ω hz)).2⟩


end TwoAxisHelicoid
