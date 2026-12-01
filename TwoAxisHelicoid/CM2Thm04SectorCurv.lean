import TwoAxisHelicoid.CM2Thm04Sectors
import TwoAxisHelicoid.CM2Thm04RiccatiNet
import TwoAxisHelicoid.CM2Cor213IntrinsicSheet
import TwoAxisHelicoid.CM2Cor213LocalSheets
import TwoAxisHelicoid.CM2Lemma215AssemblyCore
import TwoAxisHelicoid.MinimalNonpositiveCurvatureDisk
import TwoAxisHelicoid.ExponentialPolarLength
import TwoAxisHelicoid.PolarWeightedArea
import TwoAxisHelicoid.FiniteExponentialDistance

/-!
# CM II Theorem 0.4: sector curvature mass, subsector carving, and curvature-scale sheets

Bridges Steps 5–8 (`CM2Thm04Sectors`, `CM2Thm04RiccatiNet`) to Step 9 (`CM2Thm04Step9`):

* `polarSectorAnnulus`: open polar annulus `{r e^{iθ} : r ∈ (r_lo, r_hi), θ ∈ (a, c)}`, shown
  open, preconnected, and inverted continuously by `(‖z‖, Complex.arg z)` on `[-π, π]`.
* `cm2_sector_curvature_mass_eq`: identifies the Riemannian curvature integral over
  `intrinsicSector g p R a c` (`-π ≤ a < c ≤ π`) with `sectorPotentialMass b V R a c`.
* `cm2_sector_subsector_curvature_and_sheets`: for any good sector `[a, c] ⊆ [-π, π]` with
  arc length `≥ (m₁ + 6) R₃` at radius `R₃` and curvature potential `≤ M_pot` at radius `2 β' R₃`,
  carves nested subsectors `[a'', c''] ⊂ [a', c'] ⊂ [a, c]`, proves `|A|² ≤ C_curv / R₃²` on
  `B̄_{R₃/4}(y)` for every `y ∈ S'`, builds curvature-scale `r_sheet`-sheets contained in `S̃`,
  and derives the uniform Riccati/Gronwall angular stretch bound `J(r, θ) ≤ C_lip * J(2 R₃, θ)`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
section CM2Thm04SectorCurv

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ### Open polar annuli and `slitPlane` inversion on `[-π, π]` -/

/-- Open polar sector annulus `{r e^{iθ} : r_lo < r < r_hi, a < θ < c}` in `ℂ`. -/
def polarSectorAnnulus (r_lo r_hi a c : ℝ) : Set ℂ :=
  {z : ℂ | ∃ r ∈ Ioo r_lo r_hi, ∃ θ ∈ Ioo a c, z = polarCartesian (polarParameterCLM (r, θ))}

theorem cm2_polarCartesian_norm {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖polarCartesian (polarParameterCLM (r, θ))‖ = r := by
  rw [polarCartesian_parameter_circle, circleMap, zero_add, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem cm2_polarCartesian_norm_arg {r θ : ℝ} (hr : 0 < r) (hθlo : -Real.pi < θ)
    (hθhi : θ < Real.pi) :
    let z := polarCartesian (polarParameterCLM (r, θ))
    z ∈ Complex.slitPlane ∧ ‖z‖ = r ∧ Complex.arg z = θ := by
  intro z
  have hzEq : z = (r : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) := by
    dsimp only [z]
    rw [polarCartesian_parameter_circle, circleMap, zero_add, Complex.exp_mul_I]
  have harg : Complex.arg z = θ := by
    rw [hzEq, Complex.arg_mul_cos_add_sin_mul_I hr ⟨hθlo, hθhi.le⟩]
  have hnorm : ‖z‖ = r := cm2_polarCartesian_norm hr.le θ
  have hslit : z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra h
    push Not at h
    rcases h with ⟨hre, him⟩
    have hre' : z.re = r * Real.cos θ := by
      rw [hzEq, Complex.mul_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have him' : z.im = r * Real.sin θ := by
      rw [hzEq, Complex.mul_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have hsin0 : Real.sin θ = 0 := by nlinarith
    have hcosle : Real.cos θ ≤ 0 := by nlinarith
    have hsin2 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hcos_neg1 : Real.cos θ = -1 := by nlinarith
    have harg_pi : Complex.arg z = Real.pi := by
      have hzneg : z = ((-r : ℝ) : ℂ) := by
        apply Complex.ext
        · rw [hre', hcos_neg1]; simp
        · rw [him', hsin0]; simp
      rw [hzneg, Complex.arg_ofReal_of_neg (by linarith)]
    linarith
  exact ⟨hslit, hnorm, harg⟩

theorem cm2_polarSectorAnnulus_eq_slit {r_lo r_hi a c : ℝ}
    (hrlo : 0 ≤ r_lo) (ha : -Real.pi ≤ a) (hc : c ≤ Real.pi) :
    polarSectorAnnulus r_lo r_hi a c =
      Complex.slitPlane ∩ ((fun z : ℂ => ‖z‖) ⁻¹' Ioo r_lo r_hi) ∩ (Complex.arg ⁻¹' Ioo a c) := by
  ext z
  constructor
  · rintro ⟨r, hr, θ, hθ, rfl⟩
    have hrpos : 0 < r := lt_of_le_of_lt hrlo hr.1
    obtain ⟨hslit, hnorm, harg⟩ := cm2_polarCartesian_norm_arg hrpos (lt_of_le_of_lt ha hθ.1)
      (lt_of_lt_of_le hθ.2 hc)
    exact ⟨⟨hslit, by rw [mem_preimage, hnorm]; exact hr⟩, by rw [mem_preimage, harg]; exact hθ⟩
  · rintro ⟨⟨_, hnorm⟩, harg⟩
    refine ⟨‖z‖, hnorm, Complex.arg z, harg, ?_⟩
    rw [polarCartesian_parameter_circle, circleMap, zero_add]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm

theorem cm2_polarSectorAnnulus_isOpen {r_lo r_hi a c : ℝ}
    (hrlo : 0 ≤ r_lo) (ha : -Real.pi ≤ a) (hc : c ≤ Real.pi) :
    IsOpen (polarSectorAnnulus r_lo r_hi a c) := by
  rw [cm2_polarSectorAnnulus_eq_slit hrlo ha hc]
  rw [isOpen_iff_mem_nhds]
  intro z ⟨⟨hslit, hnorm⟩, harg⟩
  have h1 : Complex.slitPlane ∈ 𝓝 z := Complex.isOpen_slitPlane.mem_nhds hslit
  have h2 : (fun w : ℂ => ‖w‖) ⁻¹' Ioo r_lo r_hi ∈ 𝓝 z :=
    (isOpen_Ioo.preimage continuous_norm).mem_nhds hnorm
  have h3 : Complex.arg ⁻¹' Ioo a c ∈ 𝓝 z :=
    (Complex.continuousAt_arg hslit).preimage_mem_nhds (isOpen_Ioo.mem_nhds harg)
  exact Filter.inter_mem (Filter.inter_mem h1 h2) h3

theorem cm2_polarSectorAnnulus_isPreconnected {r_lo r_hi a c : ℝ} :
    IsPreconnected (polarSectorAnnulus r_lo r_hi a c) := by
  have heq : polarSectorAnnulus r_lo r_hi a c =
      (fun q : ℝ × ℝ => polarCartesian (polarParameterCLM q)) '' (Ioo r_lo r_hi ×ˢ Ioo a c) := by
    ext z; constructor
    · rintro ⟨r, hr, θ, hθ, rfl⟩; exact ⟨(r, θ), ⟨hr, hθ⟩, rfl⟩
    · rintro ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩; exact ⟨r, hr, θ, hθ, rfl⟩
  rw [heq]
  have hcont : Continuous (fun q : ℝ × ℝ => polarCartesian (polarParameterCLM q)) :=
    (polarCartesian_smooth.continuous).comp polarParameterCLM.continuous
  exact ((convex_Ioo r_lo r_hi).prod (convex_Ioo a c)).isPreconnected.image _ hcont.continuousOn

theorem cm2_polarSector_eq_slit {R a c : ℝ} (ha : -Real.pi ≤ a) (hc : c ≤ Real.pi) :
    polarSector R a c =
      Complex.slitPlane ∩ ((fun z : ℂ => ‖z‖) ⁻¹' Ioc 0 R) ∩ (Complex.arg ⁻¹' Ioo a c) := by
  ext z
  constructor
  · rintro ⟨r, hr, θ, hθ, rfl⟩
    obtain ⟨hslit, hnorm, harg⟩ := cm2_polarCartesian_norm_arg hr.1 (lt_of_le_of_lt ha hθ.1)
      (lt_of_lt_of_le hθ.2 hc)
    exact ⟨⟨hslit, by rw [mem_preimage, hnorm]; exact hr⟩, by rw [mem_preimage, harg]; exact hθ⟩
  · rintro ⟨⟨_, hnorm⟩, harg⟩
    refine ⟨‖z‖, hnorm, Complex.arg z, harg, ?_⟩
    rw [polarCartesian_parameter_circle, circleMap, zero_add]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm

theorem cm2_polarSector_measurableSet {R a c : ℝ} (ha : -Real.pi ≤ a) (hc : c ≤ Real.pi) :
    MeasurableSet (polarSector R a c) := by
  rw [cm2_polarSector_eq_slit ha hc]
  exact ((Complex.isOpen_slitPlane.measurableSet).inter
    (measurableSet_Ioc.preimage continuous_norm.measurable)).inter
    (measurableSet_Ioo.preimage Complex.measurable_arg)

/-! ### Curvature mass identity on a polar sector -/

private local instance cm2SectorCurvMeasurableSpace {M : Type*} [TopologicalSpace M] :
    MeasurableSpace M := borel M

private local instance cm2SectorCurvBorelSpace {M : Type*} [TopologicalSpace M] :
    BorelSpace M := ⟨rfl⟩

/-- When `exp_p` is injective on `D_{3 R_ext}`, the Riemannian curvature mass of
`intrinsicSector g p R a c` (`-π ≤ a < c ≤ π`, `0 < R < R_ext`) equals
`sectorPotentialMass b V R a c`. -/
theorem cm2_sector_curvature_mass_eq
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {R_ext R a c : ℝ} (hRext : 0 < R_ext) (hR : 0 < R) (hRlt : R < R_ext)
    (ha : -Real.pi ≤ a) (hac : a < c) (hc : c ≤ Real.pi)
    (domain : ∀ z ∈ ball (0 : ℂ) (3 * R_ext), normalFrame g p z ∈ expDomain g p)
    (nonpositive : ∀ (q : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) q),
      g.inner q (riemannOp (LeviCivita g) q v Z Z) v ≤ 0)
    (injective : InjOn (framedExpMap g p) (ball (0 : ℂ) (3 * R_ext))) :
    let b := radialMetricExtension (hadamardMetricCoefficients g p) R_ext
    (∫ x in intrinsicSector g p R a c, -2 * surfaceGaussianCurvature g x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) =
    sectorPotentialMass b (fun w => -2 * coefficientSectional b w 1 I) R a c := by
  intro b
  let R_mid : ℝ := (R + R_ext) / 2
  have hRmid : 0 < R_mid := by dsimp only [R_mid]; linarith
  have hRltMid : R < R_mid := by dsimp only [R_mid]; linarith
  have hMidltExt : R_mid < R_ext := by dsimp only [R_mid]; linarith
  let U : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) (3 * R_ext), isOpen_ball⟩
  have localF : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (framedExpMap g p) U :=
    (finite_exponential_metric_data g p isOpen_ball domain nonpositive).2.2.2.2
  let Φ := injectiveLocalPartialChart U localF injective
  have Φdef : (Φ : ℂ → M) = framedExpMap g p := injectiveLocalPartialChart_coe U localF injective
  have hsrc : ball (0 : ℂ) (3 * R_mid) ⊆ Φ.source := by
    rw [injectiveLocalPartialChart_source]; exact ball_subset_ball (by linarith)
  have hAmeas : MeasurableSet (polarSector R a c) := cm2_polarSector_measurableSet ha hc
  have hAsub : polarSector R a c ⊆ ball (0 : ℂ) R_mid := by
    rintro z ⟨r, hr, θ, _, rfl⟩
    rw [mem_ball_zero_iff, cm2_polarCartesian_norm hr.1.le θ]
    linarith [hr.2]
  have hmass := ball_chart_curvature_density_integral g Φ hRmid hsrc hAmeas hAsub
  rw [Φdef] at hmass
  change (∫ x in framedExpMap g p '' polarSector R a c, -2 * surfaceGaussianCurvature g x
    ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) = _
  set_option backward.isDefEq.respectTransparency false in
  rw [hmass]
  -- Replace `pullbackMetricCoefficients g (framedExpMap g p)` by `b` on `polarSector R a c ⊆ ball 0 R_ext`
  have hEqB : ∀ z ∈ polarSector R a c,
      (-2 * coefficientSectional (pullbackMetricCoefficients g (framedExpMap g p)) z 1 I) *
        metricCartesianAreaDensity (pullbackMetricCoefficients g (framedExpMap g p)) z =
      (-2 * coefficientSectional b z 1 I) * metricCartesianAreaDensity b z := by
    intro z hz
    have hzExt : z ∈ ball (0 : ℂ) R_ext := ball_subset_ball hMidltExt.le (hAsub hz)
    have hpb : pullbackMetricCoefficients g (framedExpMap g p) =ᶠ[𝓝 z] hadamardMetricCoefficients g p := by
      filter_upwards [isOpen_ball.mem_nhds (ball_subset_ball (by linarith : R_ext ≤ 3 * R_ext) hzExt)] with w hw
      ext u v
      simp only [pullbackMetricCoefficients, hadamardMetricCoefficients]
    have hgerm := hpb.trans (exponential_radial_extension_germ g p hRext hzExt).symm
    rw [coefficientSectional_germ hgerm 1 I]
    congr 1
    unfold metricCartesianAreaDensity
    rw [hgerm.eq_of_nhds]
  rw [setIntegral_congr_fun hAmeas hEqB]
  -- Evaluate the planar set integral via `integral_ball_zero_eq_integral_circle`
  obtain ⟨smoothB, symmB, posB, gaussB, originB⟩ :=
    exponential_radial_extension_data g p hRext domain nonpositive
  let F : ℂ → ℝ := fun z => (-2 * coefficientSectional b z 1 I) * metricCartesianAreaDensity b z
  have hcontF : Continuous F := by
    have hV : Continuous (fun z => -2 * coefficientSectional b z 1 I) :=
      continuous_const.mul (planar_coefficientSectional_continuous smoothB symmB posB)
    exact hV.mul (metricCartesianAreaDensity_continuous smoothB.continuous)
  have hintBall : IntegrableOn (Set.indicator (polarSector R a c) F) (ball (0 : ℂ) R_mid) := by
    have h1 : IntegrableOn F (ball (0 : ℂ) R_mid) :=
      (hcontF.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) R_mid)).mono_set
        ball_subset_closedBall
    exact h1.indicator hAmeas
  rw [← integral_indicator hAmeas, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := ball (0 : ℂ) R_mid) (fun z hz => Set.indicator_of_notMem (fun h => hz (hAsub h)) _)]
  rw [DifferentialGeometry.Analysis.integral_ball_zero_eq_integral_circle hintBall]
  -- Split `Ioo 0 R_mid` at `R`: for `r ∈ Ioo R R_mid`, indicator vanishes identically!
  have hsplit : (∫ r in Ioo (0 : ℝ) R_mid,
      r • ∫ θ in Ioo (-Real.pi) Real.pi,
        (polarSector R a c).indicator F (circleMap 0 r θ)) =
      ∫ r in Ioo (0 : ℝ) R,
        r • ∫ θ in Ioo (-Real.pi) Real.pi,
          (polarSector R a c).indicator F (circleMap 0 r θ) := by
    have hzero : ∀ r ∈ Ioo R R_mid,
        r • (∫ θ in Ioo (-Real.pi) Real.pi,
          (polarSector R a c).indicator F (circleMap 0 r θ)) = 0 := by
      intro r hr
      have h0 : ∀ θ, (polarSector R a c).indicator F (circleMap 0 r θ) = 0 := fun θ => by
        apply Set.indicator_of_notMem
        intro hmem
        rw [cm2_polarSector_eq_slit ha hc] at hmem
        have hnorm : ‖circleMap 0 r θ‖ = r := by
          rw [← polarCartesian_parameter_circle, cm2_polarCartesian_norm (by linarith [hr.1])]
        have hle := hmem.1.2.2
        dsimp only at hle
        rw [hnorm] at hle
        linarith [hr.1]
      simp [h0]
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    have hnull : volume ({R} : Set ℝ) = 0 := measure_singleton R
    filter_upwards [compl_mem_ae_iff.mpr hnull] with r hrNe
    by_cases h1 : r ∈ Ioo (0 : ℝ) R
    · have h2 : r ∈ Ioo (0 : ℝ) R_mid := ⟨h1.1, h1.2.trans hRltMid⟩
      rw [Set.indicator_of_mem h2, Set.indicator_of_mem h1]
    · rw [Set.indicator_of_notMem h1]
      by_cases h2 : r ∈ Ioo (0 : ℝ) R_mid
      · rw [Set.indicator_of_mem h2]
        have hrGt : R < r := lt_of_le_of_ne (not_lt.mp fun hlt => h1 ⟨h2.1, hlt⟩)
          (fun h => hrNe h.symm)
        exact hzero r ⟨hrGt, h2.2⟩
      · rw [Set.indicator_of_notMem h2]
  rw [hsplit]
  unfold sectorPotentialMass
  rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  rw [intervalIntegral.integral_of_le hac.le, integral_Ioc_eq_integral_Ioo, ← integral_smul]
  -- On `θ ∈ Ioo (-π) π`, `circleMap 0 r θ ∈ polarSector R a c ↔ θ ∈ Ioo a c`!
  have hindEq : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
      r • (polarSector R a c).indicator F (circleMap 0 r θ) =
      (Ioo a c).indicator (fun θ =>
        (-2 * coefficientSectional b (polarCartesian (polarParameterCLM (r, θ))) 1 I) *
          signedPolarDensity b (polarParameterCLM (r, θ))) θ := by
    intro θ hθ
    have hpt : circleMap 0 r θ = polarCartesian (polarParameterCLM (r, θ)) :=
      (polarCartesian_parameter_circle r θ).symm
    obtain ⟨hslit, hnorm, harg⟩ := cm2_polarCartesian_norm_arg hr.1 hθ.1 hθ.2
    have hiff : circleMap 0 r θ ∈ polarSector R a c ↔ θ ∈ Ioo a c := by
      rw [hpt, cm2_polarSector_eq_slit ha hc]
      constructor
      · rintro ⟨_, h⟩; rwa [mem_preimage, harg] at h
      · intro h; exact ⟨⟨hslit, by rw [mem_preimage, hnorm]; exact ⟨hr.1, hr.2.le⟩⟩, by rw [mem_preimage, harg]; exact h⟩
    by_cases hθac : θ ∈ Ioo a c
    · rw [Set.indicator_of_mem (hiff.mpr hθac), Set.indicator_of_mem hθac, hpt]
      dsimp only [F]
      rw [signedPolarDensity_eq_radial_area symmB gaussB originB]
      simp only [polarParameterCLM_apply, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
        sub_zero, add_zero, smul_eq_mul]
      ring
    · rw [Set.indicator_of_notMem (mt hiff.mp hθac), Set.indicator_of_notMem hθac, smul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioo hindEq]
  have hsubAC : Ioo a c ⊆ Ioo (-Real.pi) Real.pi := Ioo_subset_Ioo ha hc
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsubAC]

/-! ### Subsector carving, Corollary 1.18 curvature bound, sheets, and angular stretch -/

/-- Scale-invariant sheet radius factor `min (1/20) (1 / (200 * √C_curv))` for Theorem 0.4 Step 9. -/
def cm2Step9SheetRadiusFactor (C_curv : ℝ) : ℝ :=
  min (1 / 20) (1 / (200 * Real.sqrt (max C_curv 1)))

theorem cm2Step9SheetRadiusFactor_pos (C_curv : ℝ) : 0 < cm2Step9SheetRadiusFactor C_curv := by
  unfold cm2Step9SheetRadiusFactor
  have h1 : 0 < Real.sqrt (max C_curv 1) := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  exact lt_min (by norm_num) (by positivity)

/-- **Carving & local geometry of a good sector**: given a sector `[a, c] ⊆ [-π, π]` with
arc length `≥ (m₁ + 6) * R₃` at radius `R₃` and curvature potential `≤ M_pot` at radius `2 * β' * R₃`,
carves nested subsectors `[a'', c''] ⊂ [a', c'] ⊂ [a, c]`, derives the uniform curvature bound
`|A|² ≤ C_curv / R₃²` on `B̄_{R₃/4}(y)` for all `y ∈ S'`, builds `r_sheet`-sheets inside `S̃`,
and establishes the uniform Riccati/Gronwall angular stretch ratio `J(r, θ) ≤ C_lip * J(2 R₃, θ)`. -/
theorem cm2_sector_subsector_curvature_and_sheets
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
    [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    {N : M → SurfaceEuclideanSpace}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (hM : M ≃ₜ ℂ)
    (continuousN : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (p : M) {R_ext R₃ B_hi β' M_pot : ℝ} {m₁ : ℕ}
    (hRext : 0 < R_ext) (hR₃ : 0 < R₃) (hBhi : 2 ≤ B_hi)
    (hβ' : B_hi + 1 ≤ 2 * β') (h2βR : 2 * β' * R₃ < R_ext)
    (hMpot : 0 ≤ M_pot) (hm₁ : 0 < m₁)
    (compact : IsCompact {q | riemannianEDistOf g p q ≤ ENNReal.ofReal (3 * R_ext)})
    (proper : IsClosed (range Y ∩ closedBall (Y p) (3 * R_ext)))
    (normal : IsNormalIntrinsicBall g p (3 * R_ext))
    {a c : ℝ} (ha : -Real.pi ≤ a) (hac : a < c) (hc : c ≤ Real.pi)
    (hLmin : ((m₁ : ℝ) + 6) * R₃ ≤ sectorArcLength (hadamardMetricCoefficients g p) R₃ a c)
    (hPot : sectorPotentialMass (radialMetricExtension (hadamardMetricCoefficients g p) R_ext)
      (fun w => -2 * coefficientSectional (radialMetricExtension (hadamardMetricCoefficients g p) R_ext) w 1 I)
      (2 * β' * R₃) a c ≤ M_pot) :
    let b := radialMetricExtension (hadamardMetricCoefficients g p) R_ext
    let C_curv : ℝ := 128 * max (lemma110AssemblyCorollaryConstant 3072 M_pot) 1
    let B_sheet : ℝ := Real.sqrt C_curv / R₃
    let r_sheet : ℝ := R₃ * cm2Step9SheetRadiusFactor C_curv
    ∃ a' a'' c'' c' : ℝ,
      a < a' ∧ a' < a'' ∧ a'' < c'' ∧ c'' < c' ∧ c' < c ∧
      sectorArcLength (hadamardMetricCoefficients g p) R₃ a a' = R₃ ∧
      sectorArcLength (hadamardMetricCoefficients g p) R₃ c' c = R₃ ∧
      sectorArcLength (hadamardMetricCoefficients g p) R₃ a' a'' = R₃ ∧
      sectorArcLength (hadamardMetricCoefficients g p) R₃ c'' c' = R₃ ∧
      ((m₁ : ℝ) + 2) * R₃ ≤ sectorArcLength (hadamardMetricCoefficients g p) R₃ a'' c'' ∧
      (∀ r ∈ Icc (3 / 2 * R₃) (B_hi * R₃), ∀ θ ∈ Icc a' c',
        let y := framedExpMap g p (polarCartesian (polarParameterCLM (r, θ)))
        (∀ q, riemannianEDistOf g y q < ENNReal.ofReal (R₃ / 2) →
          q ∈ intrinsicSector g p (2 * β' * R₃) a c) ∧
        (∀ y', riemannianEDistOf g y y' ≤ ENNReal.ofReal (R₃ / 4) →
          surfaceCurvatureScale Y y' ≤ B_sheet) ∧
        Nonempty (UniformTangentGraph Y N y B_sheet r_sheet) ∧
        (∀ G : UniformTangentGraph Y N y B_sheet r_sheet,
          ∀ v ∈ ball (0 : normalReferencePlane (N y)) r_sheet,
            G.parameter v ∈ intrinsicSector g p (2 * β' * R₃) a c)) ∧
      (∀ θ ∈ Icc a' c', ∀ r ∈ Icc (3 / 2 * R₃) (B_hi * R₃),
        signedPolarDensity b (polarParameterCLM (r, θ)) ≤
          cm2SectorStretchConst (2 * C_curv) B_hi * signedPolarDensity b (polarParameterCLM (2 * R₃, θ))) := by
  intro b C_curv B_sheet r_sheet
  have nonpos := minimal_nonpos_curv_sectional g smoothY isometric regular minimal
  have domain3 : ∀ z ∈ ball (0 : ℂ) (3 * R_ext), normalFrame g p z ∈ expDomain g p :=
    fun z hz => framed_exp_domain_of_compact_distance_ball g p compact hz
  obtain ⟨smoothB, symmB, posB, gaussB, originB⟩ :=
    exponential_radial_extension_data g p hRext domain3 nonpos
  have hnonposK : ∀ z ∈ ball (0 : ℂ) R_ext, 0 ≤ -2 * coefficientSectional b z 1 I := by
    intro z hz
    have germ := exponential_radial_extension_germ g p hRext hz
    rw [coefficientSectional_germ germ 1 I]
    have hK := finite_exponential_gaussian_nonpositive g p isOpen_ball domain3 nonpos
      (ball_subset_ball (by linarith) hz)
    linarith
  -- Step 1: Carve `a < a' < a'' < c'' < c' < c` with `R₃` arc-length margins using IVT
  let J_R3 : ℝ → ℝ := fun θ => signedPolarDensity b (polarParameterCLM (R₃, θ))
  have hJcont : Continuous J_R3 :=
    (signedPolarDensity_smooth smoothB posB).continuous.comp
      (polarParameterCLM.continuous.comp (continuous_const.prodMk continuous_id))
  have hR₃ltExt : R₃ < R_ext := by nlinarith
  have hJpos : ∀ θ, 0 < J_R3 θ := fun θ => by
    have h2 : R₃ ≤ signedPolarDensity b (polarParameterCLM (R₃, θ)) :=
      (cm2_signedPolarDensity_convex_monotone smoothB symmB posB gaussB originB
        hRext.le hnonposK θ).2.1 R₃ ⟨hR₃.le, hR₃ltExt.le⟩
    linarith
  have hSameR3 : ∀ u v, sectorArcLength b R₃ u v =
      sectorArcLength (hadamardMetricCoefficients g p) R₃ u v := fun u v => by
    apply intervalIntegral.integral_congr
    intro φ _
    have hre : |(polarParameterCLM (R₃, φ)).re| < R_ext := by
      simp [abs_of_pos hR₃, hR₃ltExt]
    exact (radialMetricExtension_density_germ _ hRext hre).eq_of_nhds
  let F : ℝ → ℝ := fun θ => sectorArcLength b R₃ a θ
  have hFcont : Continuous F := by
    change Continuous (fun θ => ∫ φ in a..θ, J_R3 φ)
    exact intervalIntegral.continuous_primitive (fun u v => hJcont.intervalIntegrable u v) a
  have hFstrict : StrictMono F := fun u v huv => by
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hJcont.intervalIntegrable a u) (hJcont.intervalIntegrable u v)
    have hpos : 0 < ∫ φ in u..v, J_R3 φ :=
      intervalIntegral.integral_pos huv hJcont.continuousOn (fun x _ => (hJpos x).le)
        ⟨u, left_mem_Icc.mpr huv.le, hJpos u⟩
    change (∫ φ in a..u, J_R3 φ) < ∫ φ in a..v, J_R3 φ
    linarith
  have hF0 : F a = 0 := by simp [F, sectorArcLength]
  have hFc : ((m₁ : ℝ) + 6) * R₃ ≤ F c := by
    dsimp only [F]; rw [hSameR3]; exact hLmin
  have hcut : ∀ t : ℝ, 0 < t → t < F c → ∃ θ ∈ Ioo a c, F θ = t := fun t ht0 htc => by
    obtain ⟨θ, hθIcc, hθEq⟩ := intermediate_value_Icc hac.le hFcont.continuousOn
      ⟨by linarith, htc.le⟩
    have hneA : θ ≠ a := fun h => by rw [h, hF0] at hθEq; linarith
    have hneC : θ ≠ c := fun h => by rw [h] at hθEq; linarith
    exact ⟨θ, ⟨lt_of_le_of_ne hθIcc.1 hneA.symm, lt_of_le_of_ne hθIcc.2 hneC⟩, hθEq⟩
  have hm1real : (1 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm₁
  obtain ⟨a', ha'mem, hFa'⟩ := hcut R₃ hR₃ (by nlinarith)
  obtain ⟨a'', ha''mem, hFa''⟩ := hcut (2 * R₃) (by positivity) (by nlinarith)
  obtain ⟨c'', hc''mem, hFc''⟩ := hcut (F c - 2 * R₃) (by nlinarith) (by linarith)
  obtain ⟨c', hc'mem, hFc'⟩ := hcut (F c - R₃) (by nlinarith) (by linarith)
  have ha'lt : a' < a'' := hFstrict.lt_iff_lt.mp (by linarith)
  have ha''lt : a'' < c'' := hFstrict.lt_iff_lt.mp (by nlinarith)
  have hc''lt : c'' < c' := hFstrict.lt_iff_lt.mp (by linarith)
  have hsegF : ∀ u v, sectorArcLength (hadamardMetricCoefficients g p) R₃ u v = F v - F u := fun u v => by
    rw [← hSameR3 u v]
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hJcont.intervalIntegrable a u) (hJcont.intervalIntegrable u v)
    dsimp only [F, sectorArcLength, J_R3] at hadd ⊢
    linarith only [hadd]
  have hL_aa' : sectorArcLength (hadamardMetricCoefficients g p) R₃ a a' = R₃ := by
    rw [hsegF, hFa', hF0, sub_zero]
  have hL_c'c : sectorArcLength (hadamardMetricCoefficients g p) R₃ c' c = R₃ := by
    rw [hsegF, hFc']; ring
  have hL_a'a'' : sectorArcLength (hadamardMetricCoefficients g p) R₃ a' a'' = R₃ := by
    rw [hsegF, hFa'', hFa']; ring
  have hL_c''c' : sectorArcLength (hadamardMetricCoefficients g p) R₃ c'' c' = R₃ := by
    rw [hsegF, hFc', hFc'']; ring
  have hL_mid : ((m₁ : ℝ) + 2) * R₃ ≤ sectorArcLength (hadamardMetricCoefficients g p) R₃ a'' c'' := by
    rw [hsegF, hFc'', hFa'']; linarith
  -- Step 2: Sector curvature mass bound + Corollary 1.18 + intrinsic sheets
  have hBhiR : B_hi * R₃ + R₃ ≤ 2 * β' * R₃ := by
    have h := mul_le_mul_of_nonneg_right hβ' hR₃.le
    linarith only [h]
  have hCcurv_ge : 128 ≤ C_curv := by
    dsimp only [C_curv]; linarith [le_max_right (lemma110AssemblyCorollaryConstant 3072 M_pot) 1]
  have hCcurv_pos : 0 < C_curv := by linarith only [hCcurv_ge]
  have hBsheet_pos : 0 < B_sheet := div_pos (Real.sqrt_pos.mpr hCcurv_pos) hR₃
  have hrsheet_pos : 0 < r_sheet := mul_pos hR₃ (cm2Step9SheetRadiusFactor_pos C_curv)
  have hrsheet_20 : r_sheet ≤ R₃ / 20 := by
    dsimp only [r_sheet, cm2Step9SheetRadiusFactor]
    have h1 := min_le_left (1 / 20 : ℝ) (1 / (200 * Real.sqrt (max C_curv 1)))
    exact (mul_le_mul_of_nonneg_left h1 hR₃.le).trans_eq (by ring)
  have h200Br : 200 * B_sheet * r_sheet ≤ 1 := by
    dsimp only [B_sheet, r_sheet, cm2Step9SheetRadiusFactor]
    have hmax : max C_curv 1 = C_curv := max_eq_left (by linarith only [hCcurv_ge])
    rw [hmax]
    have h1 := min_le_right (1 / 20 : ℝ) (1 / (200 * Real.sqrt C_curv))
    have hsq : 0 < Real.sqrt C_curv := Real.sqrt_pos.mpr hCcurv_pos
    have hrew : 200 * (Real.sqrt C_curv / R₃) * (R₃ * min (1 / 20) (1 / (200 * Real.sqrt C_curv))) =
        200 * Real.sqrt C_curv * min (1 / 20) (1 / (200 * Real.sqrt C_curv)) := by
      field_simp [hR₃.ne']
    rw [hrew]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 200 * Real.sqrt C_curv)
    have h3 : 200 * Real.sqrt C_curv * (1 / (200 * Real.sqrt C_curv)) = 1 := by field_simp [hsq.ne']
    linarith only [h2, h3]
  have hSectMass : (∫ x in intrinsicSector g p (2 * β' * R₃) a c, -2 * surfaceGaussianCurvature g x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ M_pot := by
    have h2βpos : 0 < 2 * β' * R₃ := by
      have : 0 < B_hi * R₃ := mul_pos (by linarith only [hBhi]) hR₃
      linarith only [hBhiR, hR₃, this]
    rw [cm2_sector_curvature_mass_eq g p hRext h2βpos h2βR ha hac hc domain3 nonpos
      normal.injective]
    exact hPot
  have hnormalExt : IsNormalIntrinsicBall g p R_ext :=
    normal.mono (by linarith only [hRext] : R_ext ≤ 3 * R_ext)
  have hPointProp : ∀ r ∈ Icc (3 / 2 * R₃) (B_hi * R₃), ∀ θ ∈ Icc a' c',
      let y := framedExpMap g p (polarCartesian (polarParameterCLM (r, θ)))
      (∀ q, riemannianEDistOf g y q < ENNReal.ofReal (R₃ / 2) →
        q ∈ intrinsicSector g p (2 * β' * R₃) a c) ∧
      (∀ y', riemannianEDistOf g y y' ≤ ENNReal.ofReal (R₃ / 4) →
        surfaceCurvatureScale Y y' ≤ B_sheet) ∧
      Nonempty (UniformTangentGraph Y N y B_sheet r_sheet) ∧
      (∀ G : UniformTangentGraph Y N y B_sheet r_sheet,
        ∀ v ∈ ball (0 : normalReferencePlane (N y)) r_sheet,
          G.parameter v ∈ intrinsicSector g p (2 * β' * R₃) a c) := by
    intro r hr θ hθ y
    have hLeft : R₃ / 2 ≤ ((r - R₃ / 2) / R₃) * sectorArcLength (hadamardMetricCoefficients g p) R₃ a θ := by
      have hsubL : R₃ ≤ sectorArcLength (hadamardMetricCoefficients g p) R₃ a θ := by
        rw [hsegF, hF0, sub_zero]
        have h1 := hFstrict.monotone hθ.1
        linarith only [hFa', h1]
      have hrat : 1 ≤ (r - R₃ / 2) / R₃ := (one_le_div hR₃).mpr (by linarith only [hr.1, hR₃])
      have hmul := mul_le_mul hrat hsubL hR₃.le (by linarith only [hrat])
      linarith only [hmul, hR₃]
    have hRight : R₃ / 2 ≤ ((r - R₃ / 2) / R₃) * sectorArcLength (hadamardMetricCoefficients g p) R₃ θ c := by
      have hsubR : R₃ ≤ sectorArcLength (hadamardMetricCoefficients g p) R₃ θ c := by
        rw [hsegF]
        have h1 := hFstrict.monotone hθ.2
        linarith only [hFc', h1]
      have hrat : 1 ≤ (r - R₃ / 2) / R₃ := (one_le_div hR₃).mpr (by linarith only [hr.1, hR₃])
      have hmul := mul_le_mul hrat hsubR hR₃.le (by linarith only [hrat])
      linarith only [hmul, hR₃]
    have hballSub : ∀ q, riemannianEDistOf g y q < ENNReal.ofReal (R₃ / 2) →
        q ∈ intrinsicSector g p (2 * β' * R₃) a c :=
      cm2_intrinsic_ball_subset_sector_of_ref_radius g p hRext h2βR hR₃ (by linarith only [hr.1, hR₃])
        (by positivity) (by linarith only [hr.1, hR₃]) (by linarith only [hr.2, hBhiR, hR₃])
        (lt_of_lt_of_le ha'mem.1 hθ.1) (lt_of_le_of_lt hθ.2 hc'mem.2) domain3 nonpos hnormalExt
        hLeft hRight
    have hdistPy : riemannianEDistOf g p y ≤ ENNReal.ofReal r := by
      have hnorm : ‖polarCartesian (polarParameterCLM (r, θ))‖ = r :=
        cm2_polarCartesian_norm (by linarith only [hr.1, hR₃]) θ
      have hz : polarCartesian (polarParameterCLM (r, θ)) ∈ ball (0 : ℂ) (3 * R_ext) := by
        rw [mem_ball_zero_iff, hnorm]; linarith only [hr.2, hBhiR, h2βR, hR₃, hRext]
      have hd := finite_exponential_distance_le_norm g p domain3 hz
      rwa [hnorm] at hd
    have hcurvBall : ∀ y', riemannianEDistOf g y y' ≤ ENNReal.ofReal (R₃ / 4) →
        surfaceCurvatureScale Y y' ≤ B_sheet := by
      intro y' hy'
      have hcompY' : IsCompact {q | riemannianEDistOf g y' q ≤ ENNReal.ofReal (4 * (R₃ / 8))} := by
        refine compact.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g y' (by positivity)) ?_
        intro q hq
        have htri1 := riemannianEDistOf_triangle g p y y'
        have htri2 := riemannianEDistOf_triangle g p y' q
        refine (htri2.trans (add_le_add (htri1.trans (add_le_add hdistPy hy')) hq)).trans ?_
        rw [← ENNReal.ofReal_add (by linarith only [hr.1, hR₃]) (by positivity),
          ← ENNReal.ofReal_add (by linarith only [hr.1, hR₃]) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith only [hr.2, hBhiR, h2βR, hR₃, hRext])
      have hsubMass : {q | riemannianEDistOf g y' q < ENNReal.ofReal (2 * (R₃ / 8))} ⊆
          intrinsicSector g p (2 * β' * R₃) a c := by
        intro q hq
        apply hballSub
        have htri := riemannianEDistOf_triangle g y y' q
        refine (htri.trans_lt
          (ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy') hy' hq)).trans_le ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      have hIntSect : IntegrableOn (fun x => -2 * surfaceGaussianCurvature g x)
          (intrinsicSector g p (2 * β' * R₃) a c)
          (riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) := by
        have hfin := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ,ℂ)) (M := M) g
        have hsubComp : intrinsicSector g p (2 * β' * R₃) a c ⊆
            {q | riemannianEDistOf g p q ≤ ENNReal.ofReal (3 * R_ext)} := by
          rintro _ ⟨z, ⟨r', hr', θ', _, rfl⟩, rfl⟩
          have hn : ‖polarCartesian (polarParameterCLM (r', θ'))‖ = r' :=
            cm2_polarCartesian_norm hr'.1.le θ'
          have hz3 : polarCartesian (polarParameterCLM (r', θ')) ∈ ball (0 : ℂ) (3 * R_ext) := by
            rw [mem_ball_zero_iff, hn]; linarith [hr'.2]
          have hd := finite_exponential_distance_le_norm g p domain3 hz3
          exact hd.trans (ENNReal.ofReal_le_ofReal (by rw [hn]; linarith [hr'.2]))
        exact ((continuous_const.mul (surfaceGaussianCurvature_continuous g)).continuousOn.integrableOn_compact
          compact).mono_set hsubComp
      have hmassY' : (∫ x in {q | riemannianEDistOf g y' q < ENNReal.ofReal (2 * (R₃ / 8))},
          -2 * surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ M_pot :=
        (setIntegral_mono_set hIntSect
          (Eventually.of_forall fun x => by
            change (0 : ℝ) ≤ -2 * surfaceGaussianCurvature g x
            linarith [surface_gaussian_nonpositive g nonpos x])
          hsubMass.eventuallyLE).trans hSectMass
      have hcor := minimal_nonpos_curv_disk_corollary_one_eighteen_global_plane g smoothY isometric
        embedded.injective regular minimal hM hMpot y' (by positivity : 0 < R₃ / 8) hcompY' hmassY'
        y' (by rw [riemannianEDistOf_self]; exact ENNReal.ofReal_pos.mpr (by positivity))
      have hsq : surfaceCurvatureScale Y y' ^ 2 ≤ B_sheet ^ 2 := by
        dsimp only [B_sheet]
        rw [div_pow, Real.sq_sqrt hCcurv_pos.le]
        have h1 : lemma110AssemblyCorollaryConstant 3072 M_pot / (R₃ / 8) ^ 2 =
            64 * lemma110AssemblyCorollaryConstant 3072 M_pot / R₃ ^ 2 := by ring
        rw [h1] at hcor
        have h2 : 64 * lemma110AssemblyCorollaryConstant 3072 M_pot ≤ C_curv := by
          dsimp only [C_curv]
          have := le_max_left (lemma110AssemblyCorollaryConstant 3072 M_pot) 1
          have := le_max_right (lemma110AssemblyCorollaryConstant 3072 M_pot) 1
          linarith
        exact hcor.trans (div_le_div_of_nonneg_right h2 (sq_nonneg R₃))
      exact (sq_le_sq₀ (surfaceCurvatureScale_nonnegative Y y') hBsheet_pos.le).mp hsq
    -- Properness of `closedBall (Y y) (R₃ / 2)` inside `closedBall (Y p) (3 * R_ext)`
    have hproperY : IsClosed (range Y ∩ closedBall (Y y) (R₃ / 2)) := by
      have hnormZ : ‖polarCartesian (polarParameterCLM (r, θ))‖ = r :=
        cm2_polarCartesian_norm (by linarith [hr.1]) θ
      have hz3 : polarCartesian (polarParameterCLM (r, θ)) ∈ ball (0 : ℂ) (3 * R_ext) := by
        rw [mem_ball_zero_iff, hnormZ]; linarith only [hr.2, hBhiR, h2βR, hR₃, hRext]
      have hextr := cm2_exponential_extrinsic_dist_le g smoothY isometric p domain3 hz3
      rw [hnormZ] at hextr
      have hsub : closedBall (Y y) (R₃ / 2) ⊆ closedBall (Y p) (3 * R_ext) := by
        intro w hw
        rw [mem_closedBall] at hw ⊢
        have hd := cm2_dist_fin3_le_euclidean (Y y) (Y p)
        linarith only [dist_triangle w (Y y) (Y p), hw, hd, hextr, hr.2, hBhiR, h2βR, hR₃, hRext]
      have heq : range Y ∩ closedBall (Y y) (R₃ / 2) =
          (range Y ∩ closedBall (Y p) (3 * R_ext)) ∩ closedBall (Y y) (R₃ / 2) := by
        ext w; constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, hsub h2⟩, h2⟩
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      rw [heq]; exact proper.inter isClosed_closedBall
    have hsheetEx : Nonempty (UniformTangentGraph Y N y B_sheet r_sheet) :=
      cm2_intrinsic_ball_uniform_tangent_graph g embedded smoothY isometric regular minimal
        continuousN unit perpendicular y (R := R₃ / 4) (B := B_sheet) (r := r_sheet)
        (ρ₀ := R₃ / 2) hBsheet_pos.le hrsheet_pos (by linarith) (by linarith) hcurvBall
        hproperY (by linarith)
    have hsheetIn : ∀ G : UniformTangentGraph Y N y B_sheet r_sheet,
        ∀ v ∈ ball (0 : normalReferencePlane (N y)) r_sheet,
          G.parameter v ∈ intrinsicSector g p (2 * β' * R₃) a c := fun G v hv => by
      apply hballSub
      have hdist := cm2_uniformTangentGraph_riemannianEDist_tight g embedded smoothY isometric regular
        perpendicular G (unit y) hBsheet_pos.le h200Br hv
      refine lt_of_le_of_lt hdist ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_)
      have hv' : ‖v‖ < r_sheet := mem_ball_zero_iff.mp hv
      linarith
    exact ⟨hballSub, hcurvBall, hsheetEx, hsheetIn⟩
  -- Step 3: Uniform Riccati/Gronwall angular stretch ratio on `[3/2 R₃, B_hi R₃] × [a', c']`
  have hlocalF := (finite_exponential_metric_data g p isOpen_ball domain3 nonpos).2.2.2.2
  have hRatio : ∀ θ ∈ Icc a' c', ∀ r ∈ Icc (3 / 2 * R₃) (B_hi * R₃),
      signedPolarDensity b (polarParameterCLM (r, θ)) ≤
        cm2SectorStretchConst (2 * C_curv) B_hi * signedPolarDensity b (polarParameterCLM (2 * R₃, θ)) := by
    intro θ hθ
    have hcurvRay : ∀ r ∈ Ioo (3 / 2 * R₃) (B_hi * R₃),
        -2 * coefficientSectional b (polarCartesian (polarParameterCLM (r, θ))) 1 I ≤
          (2 * C_curv) / R₃ ^ 2 := by
      intro r hr
      have hz : polarCartesian (polarParameterCLM (r, θ)) ∈ ball (0 : ℂ) R_ext := by
        rw [mem_ball_zero_iff, cm2_polarCartesian_norm (by linarith only [hr.1, hR₃]) θ]
        linarith only [hr.2, hBhiR, h2βR, hR₃]
      have hgerm := exponential_radial_extension_germ g p hRext hz
      have hz3 : polarCartesian (polarParameterCLM (r, θ)) ∈ ball (0 : ℂ) (3 * R_ext) :=
        ball_subset_ball (by linarith only [hRext]) hz
      rw [coefficientSectional_germ hgerm 1 I]
      have hKeq : coefficientSectional (hadamardMetricCoefficients g p)
          (polarCartesian (polarParameterCLM (r, θ))) 1 I =
          surfaceGaussianCurvature g (framedExpMap g p (polarCartesian (polarParameterCLM (r, θ)))) :=
        local_diffeomorph_gaussian_curvature g (hlocalF ⟨_, hz3⟩)
      rw [hKeq]
      have hsqK := minimal_nonpos_curv_scale_sq g smoothY isometric regular minimal
        (framedExpMap g p (polarCartesian (polarParameterCLM (r, θ))))
      have hκ := (hPointProp r (Ioo_subset_Icc_self hr) θ hθ).2.1
        (framedExpMap g p (polarCartesian (polarParameterCLM (r, θ))))
        (by rw [riemannianEDistOf_self]; exact bot_le)
      have hsq : surfaceCurvatureScale Y (framedExpMap g p (polarCartesian (polarParameterCLM (r, θ)))) ^ 2 ≤
          B_sheet ^ 2 :=
        pow_le_pow_left₀ (surfaceCurvatureScale_nonnegative Y _) hκ 2
      have hBsq : B_sheet ^ 2 = C_curv / R₃ ^ 2 := by
        dsimp only [B_sheet]; rw [div_pow, Real.sq_sqrt hCcurv_pos.le]
      have h2Bsq : 2 * (C_curv / R₃ ^ 2) = (2 * C_curv) / R₃ ^ 2 := by ring
      linarith only [hsqK, hsq, hBsq, h2Bsq]
    exact (cm2_sector_geodesic_curvature_and_ratio smoothB symmB posB gaussB originB
      hR₃ hBhi (by linarith only [hBhiR, h2βR, hR₃]) hnonposK hcurvRay).2.2
  exact ⟨a', a'', c'', c', ha'mem.1, ha'lt, ha''lt, hc''lt, hc'mem.2,
    hL_aa', hL_c'c, hL_a'a'', hL_c''c', hL_mid, hPointProp, hRatio⟩

end CM2Thm04SectorCurv
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm2_polarSectorAnnulus_isOpen
#print axioms TwoAxisHelicoid.cm2_polarSectorAnnulus_isPreconnected
#print axioms TwoAxisHelicoid.cm2_sector_curvature_mass_eq
#print axioms TwoAxisHelicoid.cm2_sector_subsector_curvature_and_sheets
