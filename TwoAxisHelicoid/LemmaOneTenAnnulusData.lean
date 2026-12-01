import TwoAxisHelicoid.AnnulusCurvatureBound
import TwoAxisHelicoid.ExponentialPolarLength
import TwoAxisHelicoid.GaussPolarImmersion
import TwoAxisHelicoid.GaussPolarRadialCurve

/-!
# CM II Lemma 1.10, analytic part: the almost flat annulus

`IsNormalIntrinsicBall g p r` says that `exp_p` is a normal parametrization of `B_r(p)`
(injective on `D_r`, `d(p, exp z) = |z|`, onto `B_r(p)`): this is CM's "`B_r(p)` is a disk
disjoint from the cut locus". Under it, with total curvature mass `∫_{B_{9s}} |A|² ≤ C` and
annular mass `∫_{B_{9s} ∖ B_s} |A|² ≤ ε < ε₀`, the exponential parametrization
`F = Y ∘ exp_p` of `D_{9s}` satisfies (`lemma_one_ten_annulus_data`):

* (1.12) `κ ≤ K = √(16 ε / (ε₀ s²))` on the parameter annulus `2s ≤ |z| ≤ 8s`;
* (1.13) the metric circle of radius `2s` has length at most `(4π + C) s`;
* (1.14) the unit normal oscillates by at most `δ = K (12 + 4π + C) s` on that annulus;
* (1.16)–(1.17) along every radial segment, with `e = N(2s)`,
  `(t - 2s)(1 - δ) - K (t - 2s)² - 2s ≤ ‖Π_e (F(t u) - F(0))‖`; and `‖F(z) - F(0)‖ ≤ |z|`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology
open scoped Manifold ContDiff Topology RealInnerProductSpace TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- `exp_p` is a normal parametrization of the intrinsic ball `B_r(p)`: CM's "`B_r(p)` is a
disk disjoint from the cut locus of `p`". -/
structure IsNormalIntrinsicBall {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) (r : ℝ) : Prop where
  injective : InjOn (framedExpMap g p) (ball (0:ℂ) r)
  distance : ∀ z ∈ ball (0:ℂ) r,
    riemannianEDistOf g p (framedExpMap g p z) = ENNReal.ofReal ‖z‖
  surjective : ∀ x, riemannianEDistOf g p x < ENNReal.ofReal r →
    ∃ z ∈ ball (0:ℂ) r, framedExpMap g p z = x

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]
private local instance lemmaOneTenDataMeasurableSpace : MeasurableSpace M := borel M
private local instance lemmaOneTenDataBorelSpace : BorelSpace M := ⟨rfl⟩

/-- **CM II Lemma 1.10, analytic part (1.12)–(1.17).** -/
theorem lemma_one_ten_annulus_data
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    (p : M) {s C ε : ℝ} (hs : 0 < s)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (27*s)})
    (normal : IsNormalIntrinsicBall g p (9*s))
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (9*s)},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C)
    (annulus : (∫ x in intrinsicAnnulus g p s (9*s), -2*surfaceGaussianCurvature g x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ ε)
    (small : ε < smallMassThreshold) :
    GaussPolarImmersion (Y ∘ framedExpMap g p) (hadamardMetricCoefficients g p)
        (fun z => surfaceCurvatureScale Y (framedExpMap g p z)) (9*s) ∧
      (∀ z : ℂ, 2*s ≤ ‖z‖ → ‖z‖ ≤ 8*s → surfaceCurvatureScale Y (framedExpMap g p z) ≤
        Real.sqrt (16 * ε / (smallMassThreshold * s ^ 2))) ∧
      polarLength (signedPolarDensity (hadamardMetricCoefficients g p)) (2*s) ≤
        (4*Real.pi + C) * s ∧
      (∀ z w : ℂ, 2*s ≤ ‖z‖ → ‖z‖ ≤ 8*s → 2*s ≤ ‖w‖ → ‖w‖ ≤ 8*s →
        ‖euclideanUnitChartNormal (Y ∘ framedExpMap g p) z -
          euclideanUnitChartNormal (Y ∘ framedExpMap g p) w‖ ≤
          Real.sqrt (16 * ε / (smallMassThreshold * s ^ 2)) * ((12 + 4*Real.pi + C) * s)) := by
  have domain27 (z : ℂ) (hz : z ∈ ball (0:ℂ) (27*s)) : normalFrame g p z ∈ expDomain g p :=
    framed_exp_domain_of_compact_distance_ball g p compact hz
  have compact9 : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (9*s)} :=
    compact.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g p (by positivity))
      (fun x hx => le_trans (show riemannianEDistOf g p x ≤ ENNReal.ofReal (9*s) from hx)
        (ENNReal.ofReal_le_ofReal (by linarith)))
  have immersion := exponential_gaussPolarImmersion g smooth isometric regular minimal p
    (R := 9*s) (by positivity)
    (fun z hz => domain27 z (by rwa [show 3*(9*s) = 27*s by ring] at hz)) nonpositive
  have curvature : ∀ z : ℂ, 2*s ≤ ‖z‖ → ‖z‖ ≤ 8*s →
      surfaceCurvatureScale Y (framedExpMap g p z) ≤
        Real.sqrt (16 * ε / (smallMassThreshold * s ^ 2)) := by
    intro z hz2 hz8
    have hzR : z ∈ ball (0:ℂ) (9*s) := mem_ball_zero_iff.mpr (by linarith)
    have hd := normal.distance z hzR
    have bound := annulus_small_mass_curvature_bound g smooth isometric regular minimal
      nonpositive p hs compact9 annulus small (x := framedExpMap g p z)
      (by rw [hd]; exact ENNReal.ofReal_le_ofReal hz2)
      (by rw [hd]; exact ENNReal.ofReal_le_ofReal hz8)
    have habs := Real.abs_le_sqrt bound
    rwa [abs_of_nonneg (surfaceCurvatureScale_nonnegative Y _)] at habs
  have length := exponential_circle_length_le g p hs compact9 nonpositive normal.injective mass
  refine ⟨immersion, curvature, length, ?_⟩
  intro z w hz2 hz8 hw2 hw8
  have osc := immersion.normal_oscillation hs (by linarith) curvature ⟨hz2, hz8⟩ ⟨hw2, hw8⟩
  have K0 : 0 ≤ Real.sqrt (16 * ε / (smallMassThreshold * s ^ 2)) := Real.sqrt_nonneg _
  refine osc.trans ?_
  apply mul_le_mul_of_nonneg_left _ K0
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.lemma_one_ten_annulus_data
