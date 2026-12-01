import TwoAxisHelicoid.FiniteGaussSurfaceMass
import TwoAxisHelicoid.ActualFiniteGaussCurvature
import TwoAxisHelicoid.FiniteGaussMassLower
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Elliptic.ComplexPlane.HarmonicMeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Curvature mass of a finite Gauss chart controls the center curvature

In a finite Gauss chart (Weierstrass data `(1, G)` with `‖G‖ ≤ B`):

* the chart energy `∫_{D_ρ} 8 ‖G′‖² / (1 + |G|²)²` dominates `2 π ρ² ‖G′(0)‖² / (1 + B²)²`
  (`finite_gauss_energy_mass_center_lower`, mean value inequality for the holomorphic `G′`);
* the curvature scale `κ` at a chart point, `‖dN v‖ = κ ‖dX v‖`, is at most `4 ‖G′‖`
  (`actual_finite_gauss_curvature_scale_le`);
* the true curvature mass `∫ -2K` of the image of `D_ρ` in the surface equals the chart energy
  (`actual_finite_gauss_surface_mass_eq`).

Together: `π ρ² κ(0)² / (8 (1 + B²)²) ≤ ∫_{Φ(D_ρ)} -2K`
(`actual_finite_gauss_surface_mass_curvature_lower`). For `κ(0) = 1` this is the
normalized bound `actual_finite_gauss_surface_mass_lower`; here no normalization of the
center curvature is assumed, which is what the quantitative Choi--Schoen estimate needs.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Metric MeasureTheory
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Mean value lower bound for the Gauss energy of a chart disk. -/
theorem finite_gauss_energy_mass_center_lower {G : ℂ → ℂ} {r B ρ : ℝ} (positiveρ : 0 < ρ)
    (hρ : ρ < r) (analytic : AnalyticOnNhd ℂ G (ball 0 r)) (bound : ∀ z ∈ ball 0 r, ‖G z‖ ≤ B) :
    2 * Real.pi * ρ ^ 2 * ‖deriv G 0‖ ^ 2 / (1 + B ^ 2) ^ 2 ≤
      ∫ z in closedBall (0 : ℂ) ρ, finiteGaussEnergyDensity G z := by
  have sub : closedBall (0 : ℂ) ρ ⊆ ball (0 : ℂ) r := closedBall_subset_ball hρ
  have hB : 0 ≤ B := (norm_nonneg _).trans (bound 0 (mem_ball_self (positiveρ.trans hρ)))
  have harmonic : InnerProductSpace.HarmonicOnNhd (deriv G) (closedBall (0 : ℂ) ρ) :=
    fun z hz => (analytic.deriv z (sub hz)).harmonicAt
  have mv := DifferentialGeometry.Analysis.harmonic_norm_sq_le_integral_norm_sq positiveρ harmonic
  have hpos : 0 < Real.pi * ρ ^ 2 := by positivity
  have mv' : ‖deriv G 0‖ ^ 2 * (Real.pi * ρ ^ 2) ≤
      4 * ∫ y in closedBall (0 : ℂ) ρ, ‖deriv G y‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos] at mv
    exact mv
  have integrable₁ : IntegrableOn (fun y => 8 / (1 + B ^ 2) ^ 2 * ‖deriv G y‖ ^ 2)
      (closedBall (0 : ℂ) ρ) :=
    (continuousOn_const.mul ((analytic.deriv.continuousOn.mono sub).norm.pow 2)).integrableOn_compact
      (isCompact_closedBall _ _)
  have integrable₂ : IntegrableOn (finiteGaussEnergyDensity G) (closedBall (0 : ℂ) ρ) :=
    ((finiteGaussEnergyDensity_continuousOn analytic).mono sub).integrableOn_compact
      (isCompact_closedBall _ _)
  have pointwise : ∀ z ∈ closedBall (0 : ℂ) ρ,
      8 / (1 + B ^ 2) ^ 2 * ‖deriv G z‖ ^ 2 ≤ finiteGaussEnergyDensity G z := by
    intro z hz
    have square : normSq (G z) ≤ B ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (bound z (sub hz)) 2
    have positive : 0 < 1 + normSq (G z) := by linarith [normSq_nonneg (G z)]
    have upper : (1 + normSq (G z)) ^ 2 ≤ (1 + B ^ 2) ^ 2 :=
      pow_le_pow_left₀ positive.le (by linarith) 2
    unfold finiteGaussEnergyDensity
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos positive 2) upper
  have lowerInt : 8 / (1 + B ^ 2) ^ 2 * ∫ y in closedBall (0 : ℂ) ρ, ‖deriv G y‖ ^ 2 ≤
      ∫ z in closedBall (0 : ℂ) ρ, finiteGaussEnergyDensity G z := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on integrable₁ integrable₂ isClosed_closedBall.measurableSet pointwise
  have hden : 0 < (1 + B ^ 2) ^ 2 := by positivity
  have key : 2 * Real.pi * ρ ^ 2 * ‖deriv G 0‖ ^ 2 ≤
      8 * ∫ y in closedBall (0 : ℂ) ρ, ‖deriv G y‖ ^ 2 := by linarith
  calc 2 * Real.pi * ρ ^ 2 * ‖deriv G 0‖ ^ 2 / (1 + B ^ 2) ^ 2
      ≤ (8 * ∫ y in closedBall (0 : ℂ) ρ, ‖deriv G y‖ ^ 2) / (1 + B ^ 2) ^ 2 :=
        div_le_div_of_nonneg_right key hden.le
    _ = 8 / (1 + B ^ 2) ^ 2 * ∫ y in closedBall (0 : ℂ) ρ, ‖deriv G y‖ ^ 2 := by ring
    _ ≤ _ := lowerInt

/-- In a finite Gauss chart the curvature scale `κ` of a point, `‖dN v‖ = κ ‖dX v‖`, is at
most `4 ‖G′‖`. -/
theorem actual_finite_gauss_curvature_scale_le {G : ℂ → ℂ} {X : ℂ → Fin 3 → ℝ} {U : Set ℂ}
    (openU : IsOpen U) (analytic : AnalyticOnNhd ℂ G U)
    (derivative : ∀ z ∈ U, HasFDerivAt X (nullRealDerivative (finiteGaussTriple (G z) 1)) z)
    {z : ℂ} (hz : z ∈ U) {κ : ℝ}
    (scale : ∀ v : ℂ, ‖fderiv ℝ (euclideanUnitChartNormal X) z v‖ =
      κ * ‖coordinateToEuclidean (fderiv ℝ X z v)‖) :
    κ ≤ 4 * ‖deriv G z‖ := by
  have positive : 0 < 1 + normSq (G z) := by linarith [normSq_nonneg (G z)]
  have identity := actual_finite_gauss_normal_derivative openU analytic derivative hz 1
  have h := scale 1
  rw [identity, (derivative z hz).fderiv, finite_gauss_differential_speed, norm_one, mul_one,
    mul_one] at h
  have h2 := (div_eq_iff positive.ne').mp h
  have eq : κ = 4 * ‖deriv G z‖ / (1 + normSq (G z)) ^ 2 := by
    rw [eq_div_iff (pow_pos positive 2).ne']
    linear_combination (-2 : ℝ) * h2
  rw [eq]
  exact div_le_self (by positivity) (one_le_pow₀ (by linarith [normSq_nonneg (G z)]))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance finiteGaussCurvatureMassMeasurableSpace : MeasurableSpace M := borel M
private local instance finiteGaussCurvatureMassBorelSpace : BorelSpace M := ⟨rfl⟩

/-- The true curvature mass of the image of a chart disk equals the chart Gauss energy. -/
theorem actual_finite_gauss_surface_mass_eq
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {f : M → EuclideanSpace ℝ (Fin 3)}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞ f)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) f p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) f p w)=g.inner p v w)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    {G : ℂ → ℂ} {X : ℂ → Fin 3 → ℝ} {r ρ : ℝ}
    (positiveR : 0 < r) (small : ρ < r / 4)
    (domain : ball (0:ℂ) r ⊆ Φ.source)
    (analytic : AnalyticOnNhd ℂ G (ball (0:ℂ) r))
    (derivative : ∀ z∈ball (0:ℂ) r,
      HasFDerivAt X (nullRealDerivative (finiteGaussTriple (G z) 1)) z)
    (same : ∀ z∈ball (0:ℂ) r, f (Φ z) = coordinateToEuclidean (X z)) :
    (∫ p in Φ '' closedBall (0:ℂ) ρ, -2*surfaceGaussianCurvature g p
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) =
      ∫ z in closedBall (0:ℂ) ρ, finiteGaussEnergyDensity G z := by
  let N : TopologicalSpace.Opens ℂ := ⟨ball (0:ℂ) (r/4), isOpen_ball⟩
  have sub : (N : Set ℂ) ⊆ ball (0:ℂ) r := ball_subset_ball (by linarith)
  have within : (N : Set ℂ) ⊆ Φ.source := sub.trans domain
  have inside : closedBall (0:ℂ) ρ ⊆ N := closedBall_subset_ball small
  have metricEquality := actual_finite_gauss_metric_eq_partialChart g smooth isometric Φ within
    (analytic.mono sub) (fun z hz => derivative z (sub hz)) (fun z hz => same z (sub hz))
  have transformed := partialChart_intrinsic_curvature_integral g Φ within inside
  rw [← metricEquality] at transformed
  have chart := actual_finite_gauss_intrinsic_integral N (by positivity : (0:ℝ) < r/4)
    (fun _ hz => hz) (analytic.mono (ball_subset_ball (by linarith : 3*(r/4) ≤ r)))
    (analytic.mono sub) (fun z hz => derivative z (sub hz))
    isClosed_closedBall.measurableSet inside
  have density : (∫ z in closedBall (0:ℂ) ρ, jacobiPotentialDensity X z) =
      ∫ z in closedBall (0:ℂ) ρ, finiteGaussEnergyDensity G z :=
    setIntegral_congr_fun isClosed_closedBall.measurableSet fun z hz =>
      actual_finite_gauss_jacobi_potential isOpen_ball analytic derivative
        (closedBall_subset_ball (by linarith) hz)
  set_option backward.isDefEq.respectTransparency false in
    exact transformed.trans (chart.trans density)

/-- **Curvature mass controls the center curvature in a finite Gauss chart.** -/
theorem actual_finite_gauss_surface_mass_curvature_lower
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {f : M → EuclideanSpace ℝ (Fin 3)}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞ f)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) f p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) f p w)=g.inner p v w)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    {G : ℂ → ℂ} {X : ℂ → Fin 3 → ℝ} {r B ρ κ : ℝ}
    (positiveR : 0 < r) (positiveρ : 0 < ρ) (small : ρ < r / 4)
    (domain : ball (0:ℂ) r ⊆ Φ.source)
    (analytic : AnalyticOnNhd ℂ G (ball (0:ℂ) r))
    (bound : ∀ z∈ball (0:ℂ) r, ‖G z‖ ≤ B)
    (derivative : ∀ z∈ball (0:ℂ) r,
      HasFDerivAt X (nullRealDerivative (finiteGaussTriple (G z) 1)) z)
    (same : ∀ z∈ball (0:ℂ) r, f (Φ z) = coordinateToEuclidean (X z))
    (scale : ∀ v : ℂ, ‖fderiv ℝ (euclideanUnitChartNormal X) 0 v‖ =
      κ * ‖coordinateToEuclidean (fderiv ℝ X 0 v)‖) (nonnegative : 0 ≤ κ) :
    Real.pi * ρ ^ 2 * κ ^ 2 / (8 * (1 + B ^ 2) ^ 2) ≤
      ∫ p in Φ '' closedBall (0:ℂ) ρ, -2*surfaceGaussianCurvature g p
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g := by
  rw [actual_finite_gauss_surface_mass_eq g smooth isometric Φ positiveR small domain analytic
    derivative same]
  have hκ4 := actual_finite_gauss_curvature_scale_le isOpen_ball analytic derivative
    (mem_ball_self positiveR) scale
  have hmass := finite_gauss_energy_mass_center_lower positiveρ (by linarith) analytic bound
  have hsq : κ ^ 2 ≤ 16 * ‖deriv G 0‖ ^ 2 := by
    have h := mul_le_mul hκ4 hκ4 nonnegative (by positivity : (0:ℝ) ≤ 4 * ‖deriv G 0‖)
    nlinarith [h]
  have hB : 0 ≤ B := (norm_nonneg _).trans (bound 0 (mem_ball_self positiveR))
  calc Real.pi * ρ ^ 2 * κ ^ 2 / (8 * (1 + B ^ 2) ^ 2)
      ≤ Real.pi * ρ ^ 2 * (16 * ‖deriv G 0‖ ^ 2) / (8 * (1 + B ^ 2) ^ 2) := by gcongr
    _ = 2 * Real.pi * ρ ^ 2 * ‖deriv G 0‖ ^ 2 / (1 + B ^ 2) ^ 2 := by rw [← div_div]; ring
    _ ≤ _ := hmass

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_gauss_energy_mass_center_lower
#print axioms TwoAxisHelicoid.actual_finite_gauss_curvature_scale_le
#print axioms TwoAxisHelicoid.actual_finite_gauss_surface_mass_eq
#print axioms TwoAxisHelicoid.actual_finite_gauss_surface_mass_curvature_lower
