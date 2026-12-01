import TwoAxisHelicoid.PolarGaussBonnetMass
import TwoAxisHelicoid.RadialExtensionJacobi
import TwoAxisHelicoid.LocalPolarCoordinateCurvature
import TwoAxisHelicoid.PlanarCoefficientMetric
import TwoAxisHelicoid.CoefficientCurvatureContinuity
import TwoAxisHelicoid.CoefficientCurvatureGerm
import TwoAxisHelicoid.FiniteExponentialCurvatureData
import TwoAxisHelicoid.PartialChartCurvatureIntegral
import TwoAxisHelicoid.InjectiveLocalPartialChart
import TwoAxisHelicoid.FiniteExponentialDistance
import TwoAxisHelicoid.IntrinsicGaussianContinuity
import TwoAxisHelicoid.FiniteIntrinsicCentralIntegrability

/-!
# CM II (1.2), (1.13): length of metric circles of the finite exponential map

The F5 identity `polar_length_gauss_bonnet` (CM (1.2) for a global planar Gauss metric) is
connected to actual surfaces:

* every smooth global metric in Gauss form satisfies the radial Jacobi identity with potential
  `-2K` (`gauss_metric_jacobi`), through an actual planar Riemannian metric with those
  coefficients and `local_cartesian_curvature_density`;
* for the exponential pullback `b` of a nonpositively curved surface, the radial extension of
  `b` is such a metric and agrees with `b` on the inner disk, so
  `L(r) = 2πr + ½ ∫₀^r P(t) dt ≤ 2πr + (r/2) P(r)` with `P = exponentialDiskPotential g p`
  (`exponential_polar_length_formula`, `exponential_polar_length_le`);
* when `exp_p` is injective on `D_{3r}`, `P(r)` is the actual curvature mass of `exp_p(D_r)`
  (`exponential_disk_potential_eq_mass`), so CM II (1.13), `L(2s) ≤ (4π + C) s`, holds when
  `∫_{B_{9s}} |A|² ≤ C` (`exponential_circle_length_le`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Every smooth global planar metric in Gauss form satisfies the radial Jacobi identity with
potential `-2K`. -/
theorem gauss_metric_jacobi {c : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (smoothC : ContDiff ℝ ∞ c)
    (symmetricC : ∀ z u v, c z u v = c z v u) (positiveC : ∀ z v, v ≠ 0 → 0 < c z v v)
    (gaussC : ∀ z v, c z z v = inner ℝ z v) (originC : ∀ u v, c 0 u v = inner ℝ u v)
    (z : ℂ) (hz : 0 < z.re) :
    (fun w => -2 * coefficientSectional c w 1 I) (polarCartesian z) * signedPolarDensity c z =
      2 * radialPartial (radialPartial (signedPolarDensity c)) z := by
  obtain ⟨h, hh⟩ := exists_planar_metric_of_coefficients c smoothC symmetricC positiveC
  have pullback : pullbackMetricCoefficients h (id : ℂ → ℂ) = planarMetricCoefficients h := by
    ext q v w
    simp only [pullbackMetricCoefficients, planarMetricCoefficients, mfderiv_id, id_eq]
    rfl
  have metric : EqOn (pullbackMetricCoefficients h (id : ℂ → ℂ)) c univ := by
    intro w _
    rw [pullback]
    ext v u
    exact hh w v u
  have localF : ∀ w ∈ (univ : Set ℂ), IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (id : ℂ → ℂ) w :=
    fun _ _ => ⟨(Diffeomorph.refl 𝓘(ℝ,ℂ) ℂ ∞).toPartialDiffeomorph, mem_univ _, fun _ _ => rfl⟩
  have identity := local_cartesian_curvature_density h smoothC symmetricC positiveC gaussC originC
    isOpen_univ contMDiff_id.contMDiffOn metric localF hz (mem_univ _)
  dsimp only at identity ⊢
  linarith [identity]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M]

/-- The curvature mass `P(r) = ∫_{D_r} (-2K) dA` of the exponential parameter disk. -/
def exponentialDiskPotential (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) (r : ℝ) : ℝ :=
  polarDiskPotential (hadamardMetricCoefficients g p)
    (fun w => -2 * coefficientSectional (hadamardMetricCoefficients g p) w 1 I) r

/-- **CM II (1.2)** for the finite exponential map: the length of the metric circle of radius
`r` is `2π r + ½ ∫₀^r P(t) dt`. -/
theorem exponential_polar_length_formula
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R r : ℝ} (positiveR : 0 < R) (hr : 0 ≤ r)
    (hrR : r < R)
    (domain : ∀ z∈ball (0:ℂ) (3*R), normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0) :
    polarLength (signedPolarDensity (hadamardMetricCoefficients g p)) r =
      2*Real.pi*r + (∫ t in (0:ℝ)..r, exponentialDiskPotential g p t)/2 := by
  have data := finite_exponential_metric_data g p isOpen_ball domain nonpositive
  have smoothC := radialMetricExtension_smooth positiveR data.1
  have symmetricC := radialMetricExtension_symmetric positiveR data.2.1
  have positiveC := radialMetricExtension_positive positiveR data.2.2.1
  have gaussC := radialMetricExtension_gauss positiveR data.2.2.2.1
  have originC (u v : ℂ) :
      radialMetricExtension (hadamardMetricCoefficients g p) R 0 u v = inner ℝ u v := by
    rw [radialMetricExtension_eq_on_inner _ positiveR (by simpa using positiveR.le)]
    exact hadamard_metric_at_origin g p u v
  have continuousV : Continuous (fun w => -2 * coefficientSectional
      (radialMetricExtension (hadamardMetricCoefficients g p) R) w 1 I) :=
    (planar_coefficientSectional_continuous smoothC symmetricC positiveC).const_mul (-2)
  have global := polar_length_gauss_bonnet smoothC symmetricC positiveC gaussC originC continuousV
    (gauss_metric_jacobi smoothC symmetricC positiveC gaussC originC) hr
  have sameLength : polarLength (signedPolarDensity
      (radialMetricExtension (hadamardMetricCoefficients g p) R)) r =
      polarLength (signedPolarDensity (hadamardMetricCoefficients g p)) r := by
    apply intervalIntegral.integral_congr
    intro θ _
    have hre : |(polarParameterCLM (r, θ)).re| < R := by
      simpa [abs_of_nonneg hr] using hrR
    exact (radialMetricExtension_density_germ _ positiveR hre).eq_of_nhds
  have samePotential : ∀ t ∈ uIcc (0:ℝ) r,
      polarDiskPotential (radialMetricExtension (hadamardMetricCoefficients g p) R)
        (fun w => -2 * coefficientSectional
          (radialMetricExtension (hadamardMetricCoefficients g p) R) w 1 I) t =
        exponentialDiskPotential g p t := by
    intro t ht
    rw [uIcc_of_le hr] at ht
    apply setIntegral_congr_fun measurableSet_ball
    intro w hw
    have hwR : w ∈ ball (0:ℂ) R := ball_subset_ball (ht.2.trans hrR.le) hw
    have germ : radialMetricExtension (hadamardMetricCoefficients g p) R =ᶠ[𝓝 w]
        hadamardMetricCoefficients g p := by
      filter_upwards [isOpen_ball.mem_nhds hwR] with q hq
      exact radialMetricExtension_eq_on_inner _ positiveR (mem_ball_zero_iff.mp hq).le
    have point : radialMetricExtension (hadamardMetricCoefficients g p) R w =
        hadamardMetricCoefficients g p w := germ.eq_of_nhds
    dsimp only
    rw [coefficientSectional_germ germ 1 I]
    unfold metricCartesianAreaDensity
    rw [point]
  rw [sameLength, intervalIntegral.integral_congr samePotential] at global
  exact global

/-- Monotonicity of the curvature mass of the exponential parameter disks. -/
theorem exponentialDiskPotential_monotoneOn
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R : ℝ} (positiveR : 0 < R)
    (domain : ∀ z∈ball (0:ℂ) (3*R), normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0) :
    MonotoneOn (exponentialDiskPotential g p) (Ico 0 R) := by
  have data := finite_exponential_metric_data g p isOpen_ball domain nonpositive
  have inner : ball (0:ℂ) R ⊆ ball (0:ℂ) (3*R) := ball_subset_ball (by linarith)
  have continuousK := finite_exponential_gaussian_continuous g p positiveR domain nonpositive
  have continuousB : ContinuousOn (hadamardMetricCoefficients g p) (ball (0:ℂ) R) :=
    data.1.continuousOn.mono inner
  have continuousArea : ContinuousOn (metricCartesianAreaDensity (hadamardMetricCoefficients g p))
      (ball (0:ℂ) R) :=
    ((((continuousB.clm_apply continuousOn_const).clm_apply continuousOn_const).mul
      ((continuousB.clm_apply continuousOn_const).clm_apply continuousOn_const)).sub
      (((continuousB.clm_apply continuousOn_const).clm_apply continuousOn_const).pow 2)).sqrt
  have continuousW : ContinuousOn (fun w => -2 * coefficientSectional
      (hadamardMetricCoefficients g p) w 1 I *
        metricCartesianAreaDensity (hadamardMetricCoefficients g p) w) (ball (0:ℂ) R) :=
    (continuousK.const_mul (-2)).mul continuousArea
  have nonnegW : ∀ w ∈ ball (0:ℂ) R, 0 ≤ -2 * coefficientSectional
      (hadamardMetricCoefficients g p) w 1 I *
        metricCartesianAreaDensity (hadamardMetricCoefficients g p) w := by
    intro w hw
    apply mul_nonneg _ (Real.sqrt_nonneg _)
    exact mul_nonneg_of_nonpos_of_nonpos (by norm_num)
      (finite_exponential_gaussian_nonpositive g p isOpen_ball domain nonpositive (inner hw))
  intro t₁ _ t₂ ht₂ hle
  have sub : closedBall (0:ℂ) t₂ ⊆ ball (0:ℂ) R := closedBall_subset_ball ht₂.2
  have integrable : IntegrableOn (fun w => -2 * coefficientSectional
      (hadamardMetricCoefficients g p) w 1 I *
        metricCartesianAreaDensity (hadamardMetricCoefficients g p) w) (ball (0:ℂ) t₂) :=
    ((continuousW.mono sub).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have nonneg : 0 ≤ᵐ[volume.restrict (ball (0:ℂ) t₂)] (fun w => -2 * coefficientSectional
      (hadamardMetricCoefficients g p) w 1 I *
        metricCartesianAreaDensity (hadamardMetricCoefficients g p) w) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    exact nonnegW w (ball_subset_closedBall.trans sub hw)
  exact setIntegral_mono_set integrable nonneg (ball_subset_ball hle).eventuallyLE

/-- **CM II (1.13)-type bound:** `L(r) ≤ 2π r + (r/2) P(r)`. -/
theorem exponential_polar_length_le
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R r : ℝ} (positiveR : 0 < R) (hr : 0 ≤ r)
    (hrR : r < R)
    (domain : ∀ z∈ball (0:ℂ) (3*R), normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0) :
    polarLength (signedPolarDensity (hadamardMetricCoefficients g p)) r ≤
      2*Real.pi*r + r/2 * exponentialDiskPotential g p r := by
  have monotone := exponentialDiskPotential_monotoneOn g p positiveR domain nonpositive
  have mono' : MonotoneOn (exponentialDiskPotential g p) (uIcc 0 r) := by
    rw [uIcc_of_le hr]
    exact monotone.mono (fun t ht => ⟨ht.1, ht.2.trans_lt hrR⟩)
  have hint : IntervalIntegrable (exponentialDiskPotential g p) volume 0 r :=
    mono'.intervalIntegrable
  have bound : (∫ t in (0:ℝ)..r, exponentialDiskPotential g p t) ≤
      r * exponentialDiskPotential g p r := by
    calc (∫ t in (0:ℝ)..r, exponentialDiskPotential g p t)
        ≤ ∫ t in (0:ℝ)..r, exponentialDiskPotential g p r :=
          intervalIntegral.integral_mono_on hr hint intervalIntegrable_const
            (fun t ht => monotone ⟨ht.1, ht.2.trans_lt hrR⟩ ⟨hr, hrR⟩ ht.2)
      _ = r * exponentialDiskPotential g p r := by simp
  rw [exponential_polar_length_formula g p positiveR hr hrR domain nonpositive]
  linarith

variable [SigmaCompactSpace M]
private local instance exponentialPolarMeasurableSpace : MeasurableSpace M := borel M
private local instance exponentialPolarBorelSpace : BorelSpace M := ⟨rfl⟩

/-- When `exp_p` is injective on `D_{3r}`, `P(r)` is the actual curvature mass of `exp_p(D_r)`. -/
theorem exponential_disk_potential_eq_mass
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {r : ℝ} (hr : 0 < r)
    (domain : ∀ z∈ball (0:ℂ) (3*r), normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0)
    (injective : InjOn (framedExpMap g p) (ball (0:ℂ) (3*r))) :
    exponentialDiskPotential g p r =
      ∫ x in framedExpMap g p '' ball (0:ℂ) r, -2*surfaceGaussianCurvature g x
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g := by
  let U : TopologicalSpace.Opens ℂ := ⟨ball (0:ℂ) (3*r), isOpen_ball⟩
  have localF : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (framedExpMap g p) U :=
    (finite_exponential_metric_data g p isOpen_ball domain nonpositive).2.2.2.2
  let Φ := injectiveLocalPartialChart U localF injective
  have Φdef : (Φ : ℂ → M) = framedExpMap g p := injectiveLocalPartialChart_coe U localF injective
  have source : ball (0:ℂ) (3*r) ⊆ Φ.source := by
    rw [injectiveLocalPartialChart_source]
    exact subset_rfl
  have mass := ball_chart_curvature_density_integral g Φ hr source measurableSet_ball subset_rfl
  rw [Φdef] at mass
  set_option backward.isDefEq.respectTransparency false in
    exact mass.symm

/-- **CM II (1.13).** If `exp_p` is injective on `D_{9s}` and `∫_{B_{9s}} |A|² ≤ C`, then the
metric circle of radius `2s` has length at most `(4π + C) s`. -/
theorem exponential_circle_length_le
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {s C : ℝ} (hs : 0 < s)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (9*s)})
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0)
    (injective : InjOn (framedExpMap g p) (ball (0:ℂ) (9*s)))
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (9*s)},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C) :
    polarLength (signedPolarDensity (hadamardMetricCoefficients g p)) (2*s) ≤ (4*Real.pi + C) * s := by
  have domain9 (z : ℂ) (hz : z ∈ ball (0:ℂ) (9*s)) : normalFrame g p z ∈ expDomain g p :=
    framed_exp_domain_of_compact_distance_ball g p compact hz
  have length := exponential_polar_length_le g p (R := 3*s) (r := 2*s) (by positivity)
    (by positivity) (by linarith) (fun z hz => domain9 z (by rwa [show 3*(3*s) = 9*s by ring] at hz))
    nonpositive
  have potential := exponential_disk_potential_eq_mass g p (r := 2*s) (by positivity)
    (fun z hz => domain9 z (ball_subset_ball (by linarith) hz)) nonpositive
    (injective.mono (ball_subset_ball (by linarith)))
  have subset : framedExpMap g p '' ball (0:ℂ) (2*s) ⊆
      {x | riemannianEDistOf g p x < ENNReal.ofReal (9*s)} := by
    rintro x ⟨z, hz, rfl⟩
    have hd := finite_exponential_distance_le_norm g p
      (fun w hw => domain9 w (ball_subset_ball (by linarith) hw)) hz
    refine lt_of_le_of_lt hd ?_
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      ((mem_ball_zero_iff.mp hz).trans (by linarith))
  have finite := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ,ℂ)) (M := M) g
  have integrable : IntegrableOn (fun x => -2*surfaceGaussianCurvature g x)
      {x | riemannianEDistOf g p x < ENNReal.ofReal (9*s)}
      (riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) :=
    ((continuous_const.mul (surfaceGaussianCurvature_continuous g)).continuousOn.integrableOn_compact
      compact).mono_set (fun x hx =>
        le_of_lt (show riemannianEDistOf g p x < ENNReal.ofReal (9*s) from hx))
  have monotone : (∫ x in framedExpMap g p '' ball (0:ℂ) (2*s), -2*surfaceGaussianCurvature g x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤
      ∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (9*s)},
        -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g :=
    setIntegral_mono_set integrable
      (Eventually.of_forall fun x => by
        change (0:ℝ)≤-2*surfaceGaussianCurvature g x
        linarith [surface_gaussian_nonpositive g nonpositive x])
      subset.eventuallyLE
  have hP : exponentialDiskPotential g p (2*s) ≤ C := by
    rw [potential]
    exact monotone.trans mass
  calc polarLength (signedPolarDensity (hadamardMetricCoefficients g p)) (2*s)
      ≤ 2*Real.pi*(2*s) + (2*s)/2 * exponentialDiskPotential g p (2*s) := length
    _ ≤ 2*Real.pi*(2*s) + (2*s)/2 * C := by gcongr
    _ = (4*Real.pi + C) * s := by ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.gauss_metric_jacobi
#print axioms TwoAxisHelicoid.exponential_polar_length_formula
#print axioms TwoAxisHelicoid.exponential_polar_length_le
#print axioms TwoAxisHelicoid.exponential_disk_potential_eq_mass
#print axioms TwoAxisHelicoid.exponential_circle_length_le
