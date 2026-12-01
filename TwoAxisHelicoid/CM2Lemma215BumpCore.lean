import TwoAxisHelicoid.HalfStableCutoffAssembly
import TwoAxisHelicoid.NormalIntrinsicBallInjective
import TwoAxisHelicoid.PartialChartIntegral
import TwoAxisHelicoid.MinimalNonpositiveCurvature

/-!
# CM II Lemma 2.15, Part 2B (core): `C¹` radial bumps and small-ball area bounds

Core geometric ingredients for the small intrinsic bump family (B) of CM II Lemma 2.15:

* `cm2UnitRamp` and `cm2RadialBump`: an explicit `C¹` radial bump on `ℂ` equal to `1` on
  `‖w‖ ≤ 9/4 * ρ'` and `0` for `‖w‖ ≥ 11/4 * ρ'`, with radial gradient `≤ 5 / ρ'`.
* `cm2_exponential_disk_area_bounds`, `cm2_exponential_set_area_eq`, `cm2_normal_ball_image_eq`,
  and `cm2_normal_ball_area_bounds`: under `0 ≤ -2K ≤ 4` and `0 < r ≤ 1/2`, every normal ball
  `B_r(x)` satisfies `π r² ≤ Area(B_r(x)) ≤ (4/3) π r²`.
* `cm2_setIntegral_biUnion_finset_one`: finite disjoint additivity of Riemannian area integrals.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
section CM2Lemma215BumpCore

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal NNReal TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ### Explicit `C¹` unit ramp and radial bump on `ℂ` -/

/-- A `C¹` ramp on `ℝ` equal to `0` for `t ≤ 0`, `1` for `t ≥ 1`, with derivative in `[0, 2]`. -/
def cm2UnitRamp (t : ℝ) : ℝ :=
  2 * (huberPositivePart (1 / 2) t - huberPositivePart (1 / 2) (t - 1 / 2))

/-- The derivative of `cm2UnitRamp`. -/
def cm2UnitRampDeriv (t : ℝ) : ℝ :=
  2 * (huberSlope (1 / 2) t - huberSlope (1 / 2) (t - 1 / 2))

theorem cm2UnitRamp_c1 : ContDiff ℝ 1 cm2UnitRamp :=
  contDiff_const.mul ((huberPositivePart_c1 (1 / 2)).sub
    ((huberPositivePart_c1 (1 / 2)).comp (contDiff_id.sub contDiff_const)))

theorem cm2UnitRamp_hasDerivAt (t : ℝ) : HasDerivAt cm2UnitRamp (cm2UnitRampDeriv t) t := by
  have h1 := huberPositivePart_hasDerivAt (by norm_num : (0 : ℝ) < 1 / 2) t
  have h2 := (huberPositivePart_hasDerivAt (by norm_num : (0 : ℝ) < 1 / 2)
    (t - 1 / 2)).comp_sub_const t (1 / 2)
  exact (h1.sub h2).const_mul 2

theorem cm2UnitRamp_eq_zero {t : ℝ} (ht : t ≤ 0) : cm2UnitRamp t = 0 := by
  unfold cm2UnitRamp
  rw [huberPositivePart_eq_zero (by norm_num) ht,
    huberPositivePart_eq_zero (by norm_num) (by linarith)]
  ring

theorem cm2UnitRamp_eq_one {t : ℝ} (ht : 1 ≤ t) : cm2UnitRamp t = 1 := by
  unfold cm2UnitRamp huberPositivePart squaredPositivePart
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ t),
    max_eq_left (by linarith : (0 : ℝ) ≤ t - 1 / 2),
    max_eq_left (by linarith : (0 : ℝ) ≤ t - 1 / 2 - 1 / 2)]
  ring

theorem cm2UnitRamp_bounds (t : ℝ) : 0 ≤ cm2UnitRamp t ∧ cm2UnitRamp t ≤ 1 := by
  rcases le_total t 0 with h0 | h0
  · rw [cm2UnitRamp_eq_zero h0]; norm_num
  · rcases le_total t (1 / 2) with h1 | h1
    · unfold cm2UnitRamp huberPositivePart squaredPositivePart
      rw [max_eq_left h0, max_eq_right (by linarith : t - 1 / 2 ≤ 0),
        max_eq_right (by linarith : t - 1 / 2 - 1 / 2 ≤ 0)]
      constructor <;> nlinarith
    · rcases le_total t 1 with h2 | h2
      · unfold cm2UnitRamp huberPositivePart squaredPositivePart
        rw [max_eq_left h0, max_eq_left (by linarith : (0 : ℝ) ≤ t - 1 / 2),
          max_eq_right (by linarith : t - 1 / 2 - 1 / 2 ≤ 0)]
        constructor <;> nlinarith
      · rw [cm2UnitRamp_eq_one h2]; norm_num

theorem cm2UnitRampDeriv_bounds (t : ℝ) :
    0 ≤ cm2UnitRampDeriv t ∧ cm2UnitRampDeriv t ≤ 2 := by
  unfold cm2UnitRampDeriv huberSlope
  rcases le_total t 0 with h0 | h0
  · rw [max_eq_right h0, max_eq_right (by linarith : t - 1 / 2 ≤ 0),
      max_eq_right (by linarith : t - 1 / 2 - 1 / 2 ≤ 0)]
    norm_num
  · rcases le_total t (1 / 2) with h1 | h1
    · rw [max_eq_left h0, max_eq_right (by linarith : t - 1 / 2 ≤ 0),
        max_eq_right (by linarith : t - 1 / 2 - 1 / 2 ≤ 0)]
      constructor <;> linarith
    · rcases le_total t 1 with h2 | h2
      · rw [max_eq_left h0, max_eq_left (by linarith : (0 : ℝ) ≤ t - 1 / 2),
          max_eq_right (by linarith : t - 1 / 2 - 1 / 2 ≤ 0)]
        constructor <;> linarith
      · rw [max_eq_left h0, max_eq_left (by linarith : (0 : ℝ) ≤ t - 1 / 2),
          max_eq_left (by linarith : (0 : ℝ) ≤ t - 1 / 2 - 1 / 2)]
        norm_num

theorem cm2UnitRampDeriv_eq_zero_of_ge_one {t : ℝ} (ht : 1 ≤ t) : cm2UnitRampDeriv t = 0 := by
  unfold cm2UnitRampDeriv huberSlope
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ t),
    max_eq_left (by linarith : (0 : ℝ) ≤ t - 1 / 2),
    max_eq_left (by linarith : (0 : ℝ) ≤ t - 1 / 2 - 1 / 2)]
  ring

/-- A `C¹` radial bump on `ℂ` equal to `1` on `‖w‖ ≤ 9/4 * ρ'` and `0` for `‖w‖ ≥ 11/4 * ρ'`. -/
def cm2RadialBump (ρ' : ℝ) (w : ℂ) : ℝ :=
  1 - cm2UnitRamp ((‖w‖ ^ 2 - (9 / 4 * ρ') ^ 2) / (5 / 2 * ρ' ^ 2))

theorem cm2RadialBump_c1 (ρ' : ℝ) : ContDiff ℝ 1 (cm2RadialBump ρ') := by
  unfold cm2RadialBump
  have hsq : ContDiff ℝ 1 (fun w : ℂ => ‖w‖ ^ 2) := contDiff_norm_sq ℝ
  exact contDiff_const.sub (cm2UnitRamp_c1.comp ((hsq.sub contDiff_const).div_const _))

theorem cm2RadialBump_bounds (ρ' : ℝ) (w : ℂ) :
    0 ≤ cm2RadialBump ρ' w ∧ cm2RadialBump ρ' w ≤ 1 := by
  unfold cm2RadialBump
  obtain ⟨h0, h1⟩ := cm2UnitRamp_bounds _
  exact ⟨by linarith, by linarith⟩

theorem cm2RadialBump_eq_one {ρ' : ℝ} (hρ' : 0 < ρ') {w : ℂ} (hw : ‖w‖ ≤ 9 / 4 * ρ') :
    cm2RadialBump ρ' w = 1 := by
  unfold cm2RadialBump
  have hnum : ‖w‖ ^ 2 - (9 / 4 * ρ') ^ 2 ≤ 0 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg w) hw 2
    linarith
  have hle : (‖w‖ ^ 2 - (9 / 4 * ρ') ^ 2) / (5 / 2 * ρ' ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
  rw [cm2UnitRamp_eq_zero hle, sub_zero]

theorem cm2RadialBump_eq_zero {ρ' : ℝ} (hρ' : 0 < ρ') {w : ℂ} (hw : 11 / 4 * ρ' ≤ ‖w‖) :
    cm2RadialBump ρ' w = 0 := by
  unfold cm2RadialBump
  have hsq : (11 / 4 * ρ') ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (by positivity) hw 2
  have hge : 1 ≤ (‖w‖ ^ 2 - (9 / 4 * ρ') ^ 2) / (5 / 2 * ρ' ^ 2) := by
    rw [one_le_div (by positivity)]
    nlinarith
  rw [cm2UnitRamp_eq_one hge, sub_self]

theorem cm2RadialBump_hasFDerivAt {ρ' : ℝ} (hρ' : 0 < ρ') (w : ℂ) :
    ∃ c : ℝ, HasFDerivAt (cm2RadialBump ρ') (c • innerSL ℝ w) w ∧ |c| * ‖w‖ ≤ 5 / ρ' := by
  let u : ℝ := (‖w‖ ^ 2 - (9 / 4 * ρ') ^ 2) / (5 / 2 * ρ' ^ 2)
  let s : ℝ := cm2UnitRampDeriv u
  let c : ℝ := -(s * (2 / (5 / 2 * ρ' ^ 2)))
  have hnorm : HasFDerivAt (fun z : ℂ => ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ w) w := by
    have h := (hasStrictFDerivAt_norm_sq w).hasFDerivAt
    have htwo : (2 • innerSL ℝ w : ℂ →L[ℝ] ℝ) = (2 : ℝ) • innerSL ℝ w := by
      ext v; simp; ring
    rwa [htwo] at h
  have hsub : HasFDerivAt (fun z : ℂ => ‖z‖ ^ 2 - (9 / 4 * ρ') ^ 2)
      ((2 : ℝ) • innerSL ℝ w) w := hnorm.sub_const _
  have hdiv : HasFDerivAt (fun z : ℂ => (‖z‖ ^ 2 - (9 / 4 * ρ') ^ 2) / (5 / 2 * ρ' ^ 2))
      ((2 / (5 / 2 * ρ' ^ 2)) • innerSL ℝ w) w := by
    have h := hsub.const_smul (5 / 2 * ρ' ^ 2)⁻¹
    change HasFDerivAt (fun z : ℂ => (5 / 2 * ρ' ^ 2)⁻¹ • (‖z‖ ^ 2 - (9 / 4 * ρ') ^ 2))
      ((5 / 2 * ρ' ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ w)) w at h
    have hfun : (fun z : ℂ => (5 / 2 * ρ' ^ 2)⁻¹ • (‖z‖ ^ 2 - (9 / 4 * ρ') ^ 2)) =
        fun z : ℂ => (‖z‖ ^ 2 - (9 / 4 * ρ') ^ 2) / (5 / 2 * ρ' ^ 2) := by
      funext z; simp only [smul_eq_mul, div_eq_inv_mul]
    have hlin : (5 / 2 * ρ' ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ w) =
        (2 / (5 / 2 * ρ' ^ 2)) • innerSL ℝ w := by
      ext v
      simp only [_root_.smul_apply, smul_eq_mul, div_eq_mul_inv]
      ring
    rwa [hfun, hlin] at h
  have hcomp := (cm2UnitRamp_hasDerivAt u).comp_hasFDerivAt w hdiv
  have hfinal := (hasFDerivAt_const (1 : ℝ) w).sub hcomp
  have hlin2 : (0 - s • ((2 / (5 / 2 * ρ' ^ 2)) • innerSL ℝ w) : ℂ →L[ℝ] ℝ) =
      c • innerSL ℝ w := by
    ext v
    simp only [_root_.sub_apply, _root_.zero_apply, _root_.smul_apply, smul_eq_mul, c]
    ring
  rw [hlin2] at hfinal
  refine ⟨c, hfinal, ?_⟩
  rcases le_or_gt (11 / 4 * ρ') ‖w‖ with hge | hlt
  · have hsq : (11 / 4 * ρ') ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (by positivity) hge 2
    have hu : 1 ≤ u := by
      dsimp only [u]
      rw [one_le_div (by positivity)]
      nlinarith
    have hs0 : s = 0 := cm2UnitRampDeriv_eq_zero_of_ge_one hu
    have hc0 : c = 0 := by simp only [c, hs0, zero_mul, neg_zero]
    rw [hc0, abs_zero, zero_mul]
    positivity
  · obtain ⟨hs0, hs2⟩ := cm2UnitRampDeriv_bounds u
    have hcabs : |c| = s * (4 / (5 * ρ' ^ 2)) := by
      have hpos : 0 ≤ s * (2 / (5 / 2 * ρ' ^ 2)) := by positivity
      have heq : 2 / (5 / 2 * ρ' ^ 2) = 4 / (5 * ρ' ^ 2) := by field_simp; ring
      rw [show c = -(s * (2 / (5 / 2 * ρ' ^ 2))) from rfl, abs_neg, abs_of_nonneg hpos, heq]
    rw [hcabs]
    have h1 : s * (4 / (5 * ρ' ^ 2)) ≤ 8 / (5 * ρ' ^ 2) := by
      have hdiv_pos : 0 ≤ 4 / (5 * ρ' ^ 2) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hs2 hdiv_pos
      linarith [show 2 * (4 / (5 * ρ' ^ 2)) = 8 / (5 * ρ' ^ 2) by ring]
    have h2 : s * (4 / (5 * ρ' ^ 2)) * ‖w‖ ≤ 8 / (5 * ρ' ^ 2) * (11 / 4 * ρ') :=
      mul_le_mul h1 hlt.le (norm_nonneg w) (by positivity)
    have h3 : 8 / (5 * ρ' ^ 2) * (11 / 4 * ρ') = 22 / (5 * ρ') := by field_simp; ring
    have h4 : 22 / (5 * ρ') ≤ 5 / ρ' := by
      rw [div_le_div_iff₀ (by positivity) hρ']
      linarith
    linarith

/-! ### Area bounds on small exponential disks and normal intrinsic balls -/

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

private local instance cm2BumpCoreMeasurableSpace : MeasurableSpace M := borel M
private local instance cm2BumpCoreBorelSpace : BorelSpace M := ⟨rfl⟩

omit [SigmaCompactSpace M] in
/-- **Area bounds for a small exponential disk** (`r ≤ 1/2`, `0 ≤ -2K ≤ 4`):
`π r² ≤ Area(D_r) ≤ (4/3) π r²`. -/
theorem cm2_exponential_disk_area_bounds
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (x : M) {R_ext r : ℝ}
    (hR : 0 < R_ext) (hr0 : 0 < r) (hrR : r < R_ext) (hrHalf : r ≤ 1 / 2)
    (domain : ∀ w ∈ ball (0:ℂ) (3 * R_ext), normalFrame g x w ∈ expDomain g x)
    (nonpositive : ∀ (q : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) q),
      g.inner q (riemannOp (LeviCivita g) q v Z Z) v ≤ 0)
    (curvature : ∀ w ∈ ball (0:ℂ) r, -2 * surfaceGaussianCurvature g (framedExpMap g x w) ≤ 4) :
    Real.pi * r ^ 2 ≤
        (∫ w in ball (0:ℂ) r, metricCartesianAreaDensity (hadamardMetricCoefficients g x) w) ∧
      (∫ w in ball (0:ℂ) r, metricCartesianAreaDensity (hadamardMetricCoefficients g x) w) ≤
        4 / 3 * Real.pi * r ^ 2 := by
  let b := hadamardMetricCoefficients g x
  let A : ℝ := ∫ w in ball (0:ℂ) r, metricCartesianAreaDensity b w
  have data := finite_exponential_metric_data g x isOpen_ball domain nonpositive
  have inner3 : ball (0:ℂ) R_ext ⊆ ball (0:ℂ) (3 * R_ext) := ball_subset_ball (by linarith)
  have continuousK := finite_exponential_gaussian_continuous g x hR domain nonpositive
  have continuousB : ContinuousOn b (ball (0:ℂ) R_ext) := data.1.continuousOn.mono inner3
  have continuousArea : ContinuousOn (metricCartesianAreaDensity b) (ball (0:ℂ) R_ext) :=
    ((((continuousB.clm_apply continuousOn_const).clm_apply continuousOn_const).mul
      ((continuousB.clm_apply continuousOn_const).clm_apply continuousOn_const)).sub
      (((continuousB.clm_apply continuousOn_const).clm_apply continuousOn_const).pow 2)).sqrt
  have continuousW : ContinuousOn
      (fun w => -2 * coefficientSectional b w 1 I * metricCartesianAreaDensity b w)
      (ball (0:ℂ) R_ext) :=
    (continuousK.const_mul (-2)).mul continuousArea
  have subR : closedBall (0:ℂ) r ⊆ ball (0:ℂ) R_ext := closedBall_subset_ball hrR
  have intAreaR : IntegrableOn (metricCartesianAreaDensity b) (ball (0:ℂ) r) :=
    ((continuousArea.mono subR).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have intWR : IntegrableOn
      (fun w => -2 * coefficientSectional b w 1 I * metricCartesianAreaDensity b w)
      (ball (0:ℂ) r) :=
    ((continuousW.mono subR).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hAnn : 0 ≤ A := setIntegral_nonneg measurableSet_ball fun _ _ => Real.sqrt_nonneg _
  have hPnonneg : ∀ ρ ∈ Icc (0:ℝ) r, 0 ≤ exponentialDiskPotential g x ρ := by
    intro ρ hρ
    refine setIntegral_nonneg measurableSet_ball fun w hw => ?_
    apply mul_nonneg _ (Real.sqrt_nonneg _)
    exact mul_nonneg_of_nonpos_of_nonpos (by norm_num)
      (finite_exponential_gaussian_nonpositive g x isOpen_ball domain nonpositive
        (inner3 (ball_subset_ball (hρ.2.trans hrR.le) hw)))
  have hPupper : ∀ ρ ∈ Icc (0:ℝ) r, exponentialDiskPotential g x ρ ≤ 4 * A := by
    intro ρ hρ
    have hsubρ : ball (0:ℂ) ρ ⊆ ball (0:ℂ) r := ball_subset_ball hρ.2
    have hpt : ∀ w ∈ ball (0:ℂ) ρ,
        -2 * coefficientSectional b w 1 I * metricCartesianAreaDensity b w ≤
          4 * metricCartesianAreaDensity b w := by
      intro w hw
      have hwr : w ∈ ball (0:ℂ) r := hsubρ hw
      have hw3 : w ∈ ball (0:ℂ) (3 * R_ext) := inner3 (ball_subset_ball hrR.le hwr)
      have hK : coefficientSectional b w 1 I =
          surfaceGaussianCurvature g (framedExpMap g x w) :=
        local_diffeomorph_gaussian_curvature g (data.2.2.2.2 ⟨w, hw3⟩)
      have hK4 : -2 * coefficientSectional b w 1 I ≤ 4 := by
        rw [hK]; exact curvature w hwr
      exact mul_le_mul_of_nonneg_right hK4 (Real.sqrt_nonneg _)
    have h1 := setIntegral_mono_on (intWR.mono_set hsubρ)
      ((intAreaR.mono_set hsubρ).const_mul 4) measurableSet_ball hpt
    rw [integral_const_mul] at h1
    change exponentialDiskPotential g x ρ ≤
      4 * ∫ w in ball (0:ℂ) ρ, metricCartesianAreaDensity b w at h1
    have h2 : (∫ w in ball (0:ℂ) ρ, metricCartesianAreaDensity b w) ≤ A :=
      setIntegral_mono_set intAreaR (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
        hsubρ.eventuallyLE
    linarith
  have hPmono := exponentialDiskPotential_monotoneOn g x hR domain nonpositive
  have hPint : ∀ τ ∈ Icc (0:ℝ) r,
      IntervalIntegrable (exponentialDiskPotential g x) volume 0 τ := by
    intro τ hτ
    have hm : MonotoneOn (exponentialDiskPotential g x) (uIcc 0 τ) := by
      rw [uIcc_of_le hτ.1]
      exact hPmono.mono fun t ht => ⟨ht.1, (ht.2.trans hτ.2).trans_lt hrR⟩
    exact hm.intervalIntegrable
  have hInnerNN : ∀ τ ∈ Icc (0:ℝ) r, 0 ≤ ∫ ρ in (0:ℝ)..τ, exponentialDiskPotential g x ρ :=
    fun τ hτ => intervalIntegral.integral_nonneg hτ.1 fun ρ hρ =>
      hPnonneg ρ ⟨hρ.1, hρ.2.trans hτ.2⟩
  have hInnerUp : ∀ τ ∈ Icc (0:ℝ) r,
      (∫ ρ in (0:ℝ)..τ, exponentialDiskPotential g x ρ) ≤ τ * (4 * A) := by
    intro τ hτ
    have h := intervalIntegral.integral_mono_on hτ.1 (hPint τ hτ) intervalIntegrable_const
      fun ρ hρ => hPupper ρ ⟨hρ.1, hρ.2.trans hτ.2⟩
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using h
  have hFmono : MonotoneOn (fun τ => ∫ ρ in (0:ℝ)..τ, exponentialDiskPotential g x ρ) (Icc 0 r) := by
    intro t₁ ht₁ t₂ ht₂ hle
    have hsub : IntervalIntegrable (exponentialDiskPotential g x) volume t₁ t₂ := by
      have hm : MonotoneOn (exponentialDiskPotential g x) (uIcc t₁ t₂) := by
        rw [uIcc_of_le hle]
        exact hPmono.mono fun t ht => ⟨ht₁.1.trans ht.1, (ht.2.trans ht₂.2).trans_lt hrR⟩
      exact hm.intervalIntegrable
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hPint t₁ ht₁) hsub
    have hnn : 0 ≤ ∫ ρ in t₁..t₂, exponentialDiskPotential g x ρ :=
      intervalIntegral.integral_nonneg hle fun ρ hρ =>
        hPnonneg ρ ⟨ht₁.1.trans hρ.1, hρ.2.trans ht₂.2⟩
    linarith
  have hFint : IntervalIntegrable (fun τ => ∫ ρ in (0:ℝ)..τ, exponentialDiskPotential g x ρ)
      volume 0 r := by
    have hm : MonotoneOn (fun τ => ∫ ρ in (0:ℝ)..τ, exponentialDiskPotential g x ρ) (uIcc 0 r) := by
      rwa [uIcc_of_le hr0.le]
    exact hm.intervalIntegrable
  have hDoubleNN : 0 ≤ ∫ τ in (0:ℝ)..r, ∫ ρ in (0:ℝ)..τ, exponentialDiskPotential g x ρ :=
    intervalIntegral.integral_nonneg hr0.le hInnerNN
  have hDoubleUp : (∫ τ in (0:ℝ)..r, ∫ ρ in (0:ℝ)..τ, exponentialDiskPotential g x ρ) ≤
      2 * r ^ 2 * A := by
    have hIntLin : IntervalIntegrable (fun τ : ℝ => τ * (4 * A)) volume 0 r :=
      (continuous_id.mul continuous_const).intervalIntegrable 0 r
    have h1 := intervalIntegral.integral_mono_on hr0.le hFint hIntLin hInnerUp
    have h2 : (∫ τ in (0:ℝ)..r, τ * (4 * A)) = 2 * r ^ 2 * A := by
      rw [intervalIntegral.integral_mul_const, integral_id]
      ring
    linarith
  have hArea := exponential_polar_area_formula g x hR hr0.le hrR domain nonpositive
  change A = Real.pi * r ^ 2 +
    (∫ τ in (0:ℝ)..r, ∫ ρ in (0:ℝ)..τ, exponentialDiskPotential g x ρ) / 2 at hArea
  refine ⟨by linarith, ?_⟩
  have hr2 : r ^ 2 ≤ 1 / 4 := by nlinarith
  have hr2A : r ^ 2 * A ≤ 1 / 4 * A := mul_le_mul_of_nonneg_right hr2 hAnn
  linarith

/-- The Riemannian area of the exponential image of a measurable subset `A ⊆ ball 0 r_norm`
equals the integral of `metricCartesianAreaDensity` over `A`. -/
theorem cm2_exponential_set_area_eq
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (x : M) {r_norm : ℝ} (hr : 0 < r_norm)
    (domain : ∀ w ∈ ball (0:ℂ) (3 * r_norm), normalFrame g x w ∈ expDomain g x)
    (nonpositive : ∀ (q : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) q),
      g.inner q (riemannOp (LeviCivita g) q v Z Z) v ≤ 0)
    (injective : InjOn (framedExpMap g x) (ball (0:ℂ) r_norm))
    {A : Set ℂ} (measA : MeasurableSet A) (hA : A ⊆ ball (0:ℂ) r_norm) :
    (∫ _ in framedExpMap g x '' A, (1 : ℝ)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) =
      ∫ w in A, metricCartesianAreaDensity (hadamardMetricCoefficients g x) w := by
  let U : TopologicalSpace.Opens ℂ := ⟨ball (0:ℂ) r_norm, isOpen_ball⟩
  have hsub : ball (0:ℂ) r_norm ⊆ ball (0:ℂ) (3 * r_norm) := ball_subset_ball (by linarith)
  have localF : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (framedExpMap g x) U :=
    (finite_exponential_metric_data g x isOpen_ball (fun w hw => domain w (hsub hw))
      nonpositive).2.2.2.2
  let Φ := injectiveLocalPartialChart U localF injective
  obtain ⟨smoothC, symmC, posC, -, -⟩ :=
    exponential_radial_extension_data g x hr domain nonpositive
  obtain ⟨h, hh⟩ := exists_planar_metric_of_coefficients _ smoothC symmC posC
  have same : ∀ (q : U) (v w : ℂ), h.inner (q:ℂ) v w =
      g.inner (Φ q) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (q:ℂ) v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (q:ℂ) w) := by
    intro q v w
    have hq : ‖(q:ℂ)‖ ≤ r_norm := (mem_ball_zero_iff.mp q.property).le
    exact (hh q v w).trans (congrArg (fun B => B v w)
      (radialMetricExtension_eq_on_inner (hadamardMetricCoefficients g x) hr hq))
  have hInt := partialChart_planar_setIntegral g Φ subset_rfl h same (fun _ => (1 : ℝ)) measA hA
  change (∫ _ in framedExpMap g x '' A, (1 : ℝ)
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) =
    ∫ w in A, metricCartesianAreaDensity (planarMetricCoefficients h) w * 1 at hInt
  rw [hInt]
  refine setIntegral_congr_fun measA fun w hw => ?_
  have hwle : ‖w‖ ≤ r_norm := (mem_ball_zero_iff.mp (hA hw)).le
  have hcoef : planarMetricCoefficients h w = hadamardMetricCoefficients g x w := by
    ext u v
    exact (hh w u v).trans (congrArg (fun B => B u v)
      (radialMetricExtension_eq_on_inner (hadamardMetricCoefficients g x) hr hwle))
  simp only [metricCartesianAreaDensity, hcoef, mul_one]

omit [SigmaCompactSpace M] in
/-- On a normal intrinsic ball `B_{r_norm}(x)`, the open subball `B_r(x)` (`r ≤ r_norm`) is the
exponential image `framedExpMap g x '' ball 0 r`. -/
theorem cm2_normal_ball_image_eq
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (x : M) {r r_norm : ℝ}
    (hr : 0 < r) (hrle : r ≤ r_norm) (normal : IsNormalIntrinsicBall g x r_norm) :
    framedExpMap g x '' ball (0:ℂ) r = {q | riemannianEDistOf g x q < ENNReal.ofReal r} := by
  ext q
  constructor
  · rintro ⟨w, hw, rfl⟩
    change riemannianEDistOf g x (framedExpMap g x w) < ENNReal.ofReal r
    have hwn : w ∈ ball (0:ℂ) r_norm := ball_subset_ball hrle hw
    rw [normal.distance w hwn]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (mem_ball_zero_iff.mp hw)
  · intro hq
    change riemannianEDistOf g x q < ENNReal.ofReal r at hq
    have hqn : riemannianEDistOf g x q < ENNReal.ofReal r_norm :=
      lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal hrle)
    obtain ⟨w, hwn, hwq⟩ := normal.surjective q hqn
    refine ⟨w, ?_, hwq⟩
    rw [← hwq, normal.distance w hwn] at hq
    exact mem_ball_zero_iff.mpr ((ENNReal.ofReal_lt_ofReal_iff hr).mp hq)

/-- **Area bounds for a small normal intrinsic ball**: `π r² ≤ Area(B_r(x)) ≤ (4/3) π r²`. -/
theorem cm2_normal_ball_area_bounds
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (x : M) {r r_norm : ℝ}
    (hr : 0 < r) (hrle : r ≤ r_norm) (hrHalf : r ≤ 1 / 2)
    (normal : IsNormalIntrinsicBall g x r_norm)
    (domain : ∀ w ∈ ball (0:ℂ) (4 * r_norm), normalFrame g x w ∈ expDomain g x)
    (nonpositive : ∀ (q : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) q),
      g.inner q (riemannOp (LeviCivita g) q v Z Z) v ≤ 0)
    (curvature : ∀ q, riemannianEDistOf g x q < ENNReal.ofReal r →
      -2 * surfaceGaussianCurvature g q ≤ 4) :
    Real.pi * r ^ 2 ≤
        (∫ _ in {q | riemannianEDistOf g x q < ENNReal.ofReal r}, (1 : ℝ)
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ∧
      (∫ _ in {q | riemannianEDistOf g x q < ENNReal.ofReal r}, (1 : ℝ)
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤
        4 / 3 * Real.pi * r ^ 2 := by
  have hrnPos : 0 < r_norm := lt_of_lt_of_le hr hrle
  have hdom3 : ∀ w ∈ ball (0:ℂ) (3 * r_norm), normalFrame g x w ∈ expDomain g x :=
    fun w hw => domain w (ball_subset_ball (by linarith) hw)
  rw [← cm2_normal_ball_image_eq g x hr hrle normal,
    cm2_exponential_set_area_eq g x hrnPos hdom3 nonpositive normal.injective
      measurableSet_ball (ball_subset_ball hrle)]
  refine cm2_exponential_disk_area_bounds g x (R_ext := 4 / 3 * r_norm) (by positivity) hr
    (by linarith) hrHalf
    (fun w hw => domain w (by rwa [show 3 * (4 / 3 * r_norm) = 4 * r_norm by ring] at hw))
    nonpositive ?_
  intro w hw
  apply curvature
  rw [normal.distance w (ball_subset_ball hrle hw)]
  exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (mem_ball_zero_iff.mp hw)

/-! ### Finite disjoint area additivity -/

omit [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] in
/-- Finite disjoint additivity for set integrals of the constant `1`. -/
theorem cm2_setIntegral_biUnion_finset_one {ι : Type*}
    (μ : Measure M) (s : Finset ι) (B : ι → Set M)
    (hdisj : (s : Set ι).PairwiseDisjoint B)
    (hmeas : ∀ i ∈ s, MeasurableSet (B i))
    (hint : ∀ i ∈ s, IntegrableOn (fun _ : M => (1 : ℝ)) (B i) μ) :
    (∫ _ in ⋃ i ∈ s, B i, (1 : ℝ) ∂μ) = ∑ i ∈ s, ∫ _ in B i, (1 : ℝ) ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hdisj_t : (t : Set ι).PairwiseDisjoint B :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a t))
    have hmeas_t : ∀ i ∈ t, MeasurableSet (B i) :=
      fun i hi => hmeas i (Finset.mem_insert_of_mem hi)
    have hint_t : ∀ i ∈ t, IntegrableOn (fun _ : M => (1 : ℝ)) (B i) μ :=
      fun i hi => hint i (Finset.mem_insert_of_mem hi)
    have hdisj_a : Disjoint (B a) (⋃ i ∈ t, B i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi))
        (fun h => hat (h ▸ hi))
    have hmeas_union : MeasurableSet (⋃ i ∈ t, B i) :=
      Finset.measurableSet_biUnion t hmeas_t
    have hint_union : IntegrableOn (fun _ : M => (1 : ℝ)) (⋃ i ∈ t, B i) μ :=
      (integrableOn_finset_iUnion).mpr hint_t
    rw [Finset.set_biUnion_insert, Finset.sum_insert hat,
      setIntegral_union hdisj_a hmeas_union (hint a (Finset.mem_insert_self a t)) hint_union,
      ih hdisj_t hmeas_t hint_t]

end CM2Lemma215BumpCore
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm2RadialBump_hasFDerivAt
#print axioms TwoAxisHelicoid.cm2_exponential_disk_area_bounds
#print axioms TwoAxisHelicoid.cm2_normal_ball_area_bounds
#print axioms TwoAxisHelicoid.cm2_setIntegral_biUnion_finset_one
