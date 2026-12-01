import TwoAxisHelicoid.FiniteGaussSurfaceMass
import TwoAxisHelicoid.FiniteGaussExponentialCover
import TwoAxisHelicoid.FiniteExponentialMassDomination

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Quantitative comparison of actual curvature masses on a stable
surface. Finite exponential existence suffices: injectivity has been
removed by compact path lifting and multiplicity-counted integration. -/
theorem finite_stable_gauss_mass_without_injectivity
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {f : M → EuclideanSpace ℝ (Fin 3)}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞ f)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) f p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) f p w)=g.inner p v w)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    {G : ℂ → ℂ} {X : ℂ → Fin 3 → ℝ} {r B ρ : ℝ}
    (positiveR : 0<r) (positiveB : 0<B) (positiveρ : 0<ρ)
    (small : ρ < min (r/4) (r^2/(128*B)))
    (short : ((1+B^2)/2)*ρ < 1/4)
    (chartDomain : ball (0:ℂ) r ⊆ Φ.source)
    (analytic : AnalyticOnNhd ℂ G (ball (0:ℂ) r))
    (boundGauss : ∀ z∈ball (0:ℂ) r,‖G z‖≤B)
    (derivative : ∀ z∈ball (0:ℂ) r,HasFDerivAt X (nullRealDerivative (finiteGaussTriple (G z) 1)) z)
    (same : ∀ z∈ball (0:ℂ) r,f (Φ z)=coordinateToEuclidean (X z))
    (normalization : ∀ v : ℂ,‖fderiv ℝ (euclideanUnitChartNormal X) 0 v‖=
      ‖coordinateToEuclidean (fderiv ℝ X 0 v)‖)
    {n : ℕ} (positiveN : 0<n)
    (domain : ∀ z∈ball (0:ℂ) (3*(3*(8*(4:ℝ)^n))),normalFrame g (Φ 0) z∈expDomain g (Φ 0))
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0)
    (stable : ∀ u : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ u → HasCompactSupport u →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2*surfaceGaussianCurvature g x) u)
    {D : ℝ} (nonnegativeD : 0≤D)
    (boundCutoff : ∀ x : ℝ,|deriv (default : ContDiffBump (0:ℝ)) x|≤D) :
    Real.pi*ρ^2/(8*(1+B^2)^2)≤324*(16*Real.pi/5)*D^2/(n:ℝ) := by

  have power : (1:ℝ)≤(4:ℝ)^n := one_le_pow₀ (by norm_num)
  have smallDomain (z : ℂ) (hz : z∈ball (0:ℂ) (1/4)) : normalFrame g (Φ 0) z∈expDomain g (Φ 0) :=
    domain z (ball_subset_ball (by linarith : (1:ℝ)/4≤3*(3*(8*(4:ℝ)^n))) hz)
  have radius : ρ < r := (small.trans_le (min_le_left _ _)).trans (by linarith : r/4<r)
  have inside := finite_gauss_patch_in_exponential_image g smooth isometric Φ positiveB.le
    radius short smallDomain nonpositive chartDomain analytic boundGauss derivative same
  have lower := actual_finite_gauss_surface_mass_lower g smooth isometric Φ positiveR
    positiveB positiveρ small chartDomain analytic boundGauss derivative same normalization
  have compactPatch : IsCompact (Φ '' closedBall (0:ℂ) ρ) :=
    (isCompact_closedBall (0:ℂ) ρ).image_of_continuousOn
      (Φ.contMDiffOn_toFun.continuousOn.mono ((closedBall_subset_ball radius).trans chartDomain))
  have upper := finite_exponential_patch_mass_without_injectivity g (Φ 0) positiveN domain
    nonpositive stable nonnegativeD boundCutoff compactPatch.isClosed.measurableSet
    (inside.trans (image_mono ball_subset_closedBall))
  exact lower.trans upper

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_stable_gauss_mass_without_injectivity
