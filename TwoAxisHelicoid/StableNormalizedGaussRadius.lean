import TwoAxisHelicoid.FiniteStableGaussMass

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

/-- A positive curvature mass fixes a finite cutoff scale at which the
stable upper estimate is strictly smaller. The cutoff bound is derived. -/
theorem exists_stable_mass_obstruction {c : ℝ} (positive : 0<c) :
    ∃ n : ℕ,0<n ∧ ∃ D : ℝ,0≤D ∧
      (∀ x : ℝ,|deriv (default : ContDiffBump (0:ℝ)) x|≤D) ∧
      324*(16*Real.pi/5)*D^2/(n:ℝ)<c := by
  obtain ⟨D,nonnegative,bound⟩ := exists_radial_bump_derivative_bound
  obtain ⟨n,large⟩ := exists_nat_gt (max 1 (324*(16*Real.pi/5)*D^2/c))
  have positiveN : 0<(n:ℝ) := zero_lt_one.trans ((le_max_left _ _).trans_lt large)
  refine ⟨n,by exact_mod_cast positiveN,D,nonnegative,bound,?_⟩
  apply (div_lt_iff₀ positiveN).mpr
  have upper := (div_lt_iff₀ positive).mp ((le_max_right _ _).trans_lt large)
  simpa only [mul_comm] using upper

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,ℂ) x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold 𝓘(ℝ,ℂ) M]
  [IsContinuousRiemannianBundle ℂ (fun x : M ↦ TangentSpace 𝓘(ℝ,ℂ) x)]

/-- Uniform finite radius obstruction for a normalized Gauss chart on an
actually stable surface. The scale depends only on the analytic chart
constants. Compactness of the intrinsic ball replaces exponential
existence, while no exponential injectivity is assumed. The normalized
chart must still be constructed from a general stable surface. -/
theorem stable_normalized_gauss_intrinsic_radius
    {r B ρ : ℝ} (positiveR : 0<r) (positiveB : 0<B) (positiveρ : 0<ρ)
    (small : ρ < min (r/4) (r^2/(128*B)))
    (short : ((1+B^2)/2)*ρ < 1/4) :
    ∃ n : ℕ,0<n ∧ ∀ (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M),
    IsMetricNorm (I := 𝓘(ℝ,ℂ)) (M := M) g →
    ∀ (f : M → EuclideanSpace ℝ (Fin 3)),
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞ f →
    (∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) f p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) f p w)=g.inner p v w) →
    ∀ (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞) (G : ℂ → ℂ) (X : ℂ → Fin 3 → ℝ),
    ball (0:ℂ) r ⊆ Φ.source → AnalyticOnNhd ℂ G (ball (0:ℂ) r) →
    (∀ z∈ball (0:ℂ) r,‖G z‖≤B) →
    (∀ z∈ball (0:ℂ) r,HasFDerivAt X (nullRealDerivative (finiteGaussTriple (G z) 1)) z) →
    (∀ z∈ball (0:ℂ) r,f (Φ z)=coordinateToEuclidean (X z)) →
    (∀ v : ℂ,‖fderiv ℝ (euclideanUnitChartNormal X) 0 v‖=
      ‖coordinateToEuclidean (fderiv ℝ X 0 v)‖) →
    (∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0) →
    (∀ u : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ u → HasCompactSupport u →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2*surfaceGaussianCurvature g x) u) →
    ¬ @IsCompact M PseudoEMetricSpace.toUniformSpace.toTopologicalSpace
      (closedEBall (Φ 0) (ENNReal.ofReal (3*(3*(8*(4:ℝ)^n))))) := by
  obtain ⟨n,positiveN,D,nonnegativeD,boundCutoff,less⟩ :=
    exists_stable_mass_obstruction (c := Real.pi*ρ^2/(8*(1+B^2)^2)) (by positivity)
  refine ⟨n,positiveN,?_⟩
  intro g metricNorm f smooth isometric Φ G X chartDomain analytic boundGauss derivative same
    normalization nonpositive stable compact
  have upper := finite_stable_gauss_mass_without_injectivity g smooth isometric Φ positiveR
    positiveB positiveρ small short chartDomain analytic boundGauss derivative same normalization
    positiveN (fun _ hz => framed_exp_domain_of_compact_ball g metricNorm (Φ 0) compact hz)
    nonpositive stable nonnegativeD boundCutoff
  exact (not_lt_of_ge upper) less

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.stable_normalized_gauss_intrinsic_radius
