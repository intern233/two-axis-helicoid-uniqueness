import TwoAxisHelicoid.QuantitativeSmallMassCurvature

/-!
# CM II (1.12): small curvature mass on an annulus bounds the curvature

If the curvature mass of the intrinsic annulus `B_{9s}(p) ∖ B_s(p)` is at most
`ε < ε₀ = smallMassThreshold`, then on `B̄_{8s}(p) ∖ B_{2s}(p)` the curvature scale satisfies
`κ² ≤ 16 ε / (ε₀ s²)` (`annulus_small_mass_curvature_bound`): every such point is the
center of an intrinsic ball of radius `s/2` inside the annulus, and the quantitative
Choi--Schoen estimate (`quantitative_small_mass_curvature_bound`) applies there.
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

/-- The intrinsic annulus `{x | a ≤ d(p,x) < b}`. -/
def intrinsicAnnulus {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) (a b : ℝ) : Set M :=
  {x | ENNReal.ofReal a ≤ riemannianEDistOf g p x ∧ riemannianEDistOf g p x < ENNReal.ofReal b}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]
private local instance annulusCurvatureMeasurableSpace : MeasurableSpace M := borel M
private local instance annulusCurvatureBorelSpace : BorelSpace M := ⟨rfl⟩

/-- **CM II (1.12).** Curvature bound on `B̄_{8s} ∖ B_{2s}` from small curvature mass on
`B_{9s} ∖ B_s`. -/
theorem annulus_small_mass_curvature_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    (p : M) {s ε : ℝ} (positiveS : 0 < s)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (9*s)})
    (annulus : (∫ x in intrinsicAnnulus g p s (9*s), -2*surfaceGaussianCurvature g x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ ε)
    (small : ε < smallMassThreshold)
    {x : M} (lower : ENNReal.ofReal (2*s) ≤ riemannianEDistOf g p x)
    (upper : riemannianEDistOf g p x ≤ ENNReal.ofReal (8*s)) :
    surfaceCurvatureScale Y x ^ 2 ≤ 16 * ε / (smallMassThreshold * s ^ 2) := by
  let := intrinsicSurfaceMetric g
  have hd (a b : M) : riemannianEDistOf g a b = ENNReal.ofReal (dist a b) := by
    rw [← intrinsicSurfaceMetric_edist, edist_dist]
  have hx2 : 2*s ≤ dist p x := by
    rw [hd] at lower
    exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp lower
  have hx8 : dist p x ≤ 8*s := by
    rw [hd] at upper
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp upper
  have ballSubset : {y | riemannianEDistOf g x y ≤ ENNReal.ofReal (2*(s/4))} ⊆
      intrinsicAnnulus g p s (9*s) := by
    intro y hy
    have hxy : dist x y ≤ s/2 := by
      change riemannianEDistOf g x y ≤ ENNReal.ofReal (2*(s/4)) at hy
      rw [hd, show 2*(s/4) = s/2 by ring] at hy
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hy
    have t1 := dist_triangle p x y
    have t2 := dist_triangle p y x
    rw [dist_comm y x] at t2
    refine ⟨?_, ?_⟩
    · rw [hd]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · rw [hd]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  have annulusSubset : intrinsicAnnulus g p s (9*s) ⊆
      {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (9*s)} := fun y hy => hy.2.le
  have compactX : IsCompact {y | riemannianEDistOf g x y ≤ ENNReal.ofReal (2*(s/4))} :=
    compact.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g x (by positivity))
      (ballSubset.trans annulusSubset)
  have finite := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ,ℂ)) (M := M) g
  have integrable : IntegrableOn (fun y => -2*surfaceGaussianCurvature g y)
      (intrinsicAnnulus g p s (9*s)) (riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) :=
    ((continuous_const.mul (surfaceGaussianCurvature_continuous g)).continuousOn.integrableOn_compact
      compact).mono_set annulusSubset
  have monotone : (∫ y in {y | riemannianEDistOf g x y ≤ ENNReal.ofReal (2*(s/4))},
      -2*surfaceGaussianCurvature g y ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤
      ∫ y in intrinsicAnnulus g p s (9*s),
        -2*surfaceGaussianCurvature g y ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g :=
    setIntegral_mono_set integrable
      (Eventually.of_forall fun y => by
        change (0:ℝ)≤-2*surfaceGaussianCurvature g y
        linarith [surface_gaussian_nonpositive g nonpositive y])
      ballSubset.eventuallyLE
  have bound := quantitative_small_mass_curvature_bound g smooth isometric regular minimal
    nonpositive x (R := s/4) (by positivity) compactX (by linarith)
  have hpos : 0 < smallMassThreshold * (s/4) ^ 2 :=
    mul_pos smallMassThreshold_pos (by positivity)
  calc surfaceCurvatureScale Y x ^ 2
      ≤ (∫ y in {y | riemannianEDistOf g x y ≤ ENNReal.ofReal (2*(s/4))},
          -2*surfaceGaussianCurvature g y ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) /
          (smallMassThreshold * (s/4) ^ 2) := bound
    _ ≤ ε / (smallMassThreshold * (s/4) ^ 2) :=
        div_le_div_of_nonneg_right (monotone.trans annulus) hpos.le
    _ = 16 * ε / (smallMassThreshold * s ^ 2) := by
        rw [div_eq_div_iff hpos.ne' (mul_pos smallMassThreshold_pos (by positivity)).ne']
        ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.annulus_small_mass_curvature_bound
