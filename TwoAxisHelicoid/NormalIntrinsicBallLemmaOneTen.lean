import TwoAxisHelicoid.NormalIntrinsicBallCovering
import TwoAxisHelicoid.CorollaryOneEighteen

/-!
# CM II Lemma 1.10 and Corollary 1.18 with the normal-ball hypothesis discharged

`lemma_one_ten_of_planar_core` and `corollary_one_eighteen_of_planar_core` assume that the relevant
intrinsic balls are normal (`IsNormalIntrinsicBall`). This file replaces that assumption by

* injectivity of the exponential map alone (the ball is disjoint from the cut locus):
  `normal_intrinsic_ball_lemma_one_ten_of_injOn`,
  `normal_intrinsic_ball_corollary_one_eighteen_of_injOn`;
* on a complete surface (closed intrinsic balls compact), CM's hypothesis "`B_{9s}` (resp.
  `B_{2s}`) is a disk", as "contained in a simply connected open set":
  `normal_intrinsic_ball_lemma_one_ten_of_simply_connected`,
  `normal_intrinsic_ball_corollary_one_eighteen_of_simply_connected`;
* on a complete simply connected surface, nothing at all:
  `normal_intrinsic_ball_lemma_one_ten_of_simply_connected_space`,
  `normal_intrinsic_ball_corollary_one_eighteen_of_simply_connected_space`.

`normal_intrinsic_ball_cover_of_simply_connected` is the family of normal balls `B_s(x)`,
`x ∈ B_s(p)`, consumed by Corollary 1.18.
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

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]

/-- The normal balls `B_s(x)`, `x ∈ B_s(p)`, of Corollary 1.18 on a complete surface with `K ≤ 0`,
when `B_{2s}(p)` lies in a simply connected open set. -/
theorem normal_intrinsic_ball_cover_of_simply_connected
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    (proper : ∀ (x : M) (R : ℝ), IsCompact {y | riemannianEDistOf g x y ≤ ENNReal.ofReal R})
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    {s : ℝ} (hs : 0 < s) {V : Set M} (hV : IsOpen V) [SimplyConnectedSpace V]
    (inside : {x | riemannianEDistOf g p x < ENNReal.ofReal (2*s)} ⊆ V) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s → IsNormalIntrinsicBall g x s := by
  intro x hx
  refine normal_intrinsic_ball_of_simply_connected_subset g x (proper x) nonpositive hV ?_
  intro y hy
  apply inside
  change riemannianEDistOf g p y < ENNReal.ofReal (2*s)
  rw [two_mul, ENNReal.ofReal_add hs.le hs.le]
  exact (riemannianEDistOf_triangle g p x y).trans_lt (ENNReal.add_lt_add hx hy)

private local instance normalIntrinsicBallLemmaOneTenMeasurableSpace : MeasurableSpace M :=
  borel M
private local instance normalIntrinsicBallLemmaOneTenBorelSpace : BorelSpace M := ⟨rfl⟩

/-- **CM II Lemma 1.10** (with `C_H s⁻¹`) for a ball `B_{9s}(p)` disjoint from the cut locus:
injectivity of `exp_p` on `D_{9s}` replaces the normal-ball hypothesis. -/
theorem normal_intrinsic_ball_lemma_one_ten_of_injOn {C_H : ℝ} (core : PlanarLemmaOneTenCore C_H)
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (embedded : Function.Injective Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    (p : M) {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (27*s)})
    (injective : InjOn (framedExpMap g p) (ball (0:ℂ) (9*s)))
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (9*s)},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C)
    (annulus : (∫ x in intrinsicAnnulus g p s (9*s), -2*surfaceGaussianCurvature g x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ lemmaOneTenEpsilon C) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s → surfaceCurvatureScale Y x ≤ C_H / s :=
  lemma_one_ten_of_planar_core core g smooth isometric embedded regular minimal nonpositive p hs hC
    compact (normal_intrinsic_ball_nine_of_injOn g p hs compact nonpositive injective) mass annulus

/-- **CM II Corollary 1.18** for balls disjoint from the cut locus: injectivity of each `exp_x`,
`x ∈ B_s(p)`, on `D_s` replaces the normal-ball hypothesis. -/
theorem normal_intrinsic_ball_corollary_one_eighteen_of_injOn {C_H : ℝ}
    (core : PlanarLemmaOneTenCore C_H) (hCH : 0 ≤ C_H) (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (embedded : Function.Injective Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    {C_I : ℝ} (hCI : 0 ≤ C_I) :
    ∃ C_P : ℝ, ∀ (p : M) (s : ℝ), 0 < s →
      IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (4*s)} →
      (∀ x, riemannianEDistOf g p x < ENNReal.ofReal s →
        InjOn (framedExpMap g x) (ball (0:ℂ) s)) →
      (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (2*s)},
        -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C_I →
      ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s →
        surfaceCurvatureScale Y x ^ 2 ≤ C_P / s ^ 2 := by
  obtain ⟨C_P, bound⟩ := corollary_one_eighteen_of_planar_core core hCH g smooth isometric
    embedded regular minimal nonpositive hCI
  exact ⟨C_P, fun p s hs compact injective mass => bound p s hs compact
    (normal_intrinsic_ball_cover_of_injOn g p hs compact nonpositive injective) mass⟩

/-- **CM II Lemma 1.10** on a complete surface (closed intrinsic balls around `p` compact) for a
ball `B_{9s}(p)` contained in a simply connected open set (CM: "`B_{9s}` is a disk"). -/
theorem normal_intrinsic_ball_lemma_one_ten_of_simply_connected {C_H : ℝ}
    (core : PlanarLemmaOneTenCore C_H)
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (embedded : Function.Injective Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    (p : M) (proper : ∀ R : ℝ, IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C) {V : Set M} (hV : IsOpen V) [SimplyConnectedSpace V]
    (inside : {x | riemannianEDistOf g p x < ENNReal.ofReal (9*s)} ⊆ V)
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (9*s)},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C)
    (annulus : (∫ x in intrinsicAnnulus g p s (9*s), -2*surfaceGaussianCurvature g x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ lemmaOneTenEpsilon C) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s → surfaceCurvatureScale Y x ≤ C_H / s :=
  lemma_one_ten_of_planar_core core g smooth isometric embedded regular minimal nonpositive p hs hC
    (proper (27*s)) (normal_intrinsic_ball_of_simply_connected_subset g p proper nonpositive hV inside)
    mass annulus

/-- **CM II Corollary 1.18** on a complete surface (all closed intrinsic balls compact) for balls
`B_{2s}(p)` contained in a simply connected open set (CM: "`B_{2s}` is a disk"). -/
theorem normal_intrinsic_ball_corollary_one_eighteen_of_simply_connected {C_H : ℝ}
    (core : PlanarLemmaOneTenCore C_H) (hCH : 0 ≤ C_H) (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (embedded : Function.Injective Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    (proper : ∀ (x : M) (R : ℝ), IsCompact {y | riemannianEDistOf g x y ≤ ENNReal.ofReal R})
    {C_I : ℝ} (hCI : 0 ≤ C_I) :
    ∃ C_P : ℝ, ∀ (p : M) (s : ℝ), 0 < s → ∀ V : Set M, IsOpen V → SimplyConnectedSpace V →
      {x | riemannianEDistOf g p x < ENNReal.ofReal (2*s)} ⊆ V →
      (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (2*s)},
        -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C_I →
      ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s →
        surfaceCurvatureScale Y x ^ 2 ≤ C_P / s ^ 2 := by
  obtain ⟨C_P, bound⟩ := corollary_one_eighteen_of_planar_core core hCH g smooth isometric
    embedded regular minimal nonpositive hCI
  refine ⟨C_P, fun p s hs V hV simplyConnected inside mass => ?_⟩
  have : SimplyConnectedSpace V := simplyConnected
  exact bound p s hs (proper p (4*s))
    (normal_intrinsic_ball_cover_of_simply_connected g p proper nonpositive hs hV inside) mass

/-- **CM II Lemma 1.10** on a complete simply connected surface: no normal-ball or compactness
hypothesis remains. -/
theorem normal_intrinsic_ball_lemma_one_ten_of_simply_connected_space [SimplyConnectedSpace M]
    {C_H : ℝ} (core : PlanarLemmaOneTenCore C_H)
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (embedded : Function.Injective Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    (p : M) (proper : ∀ R : ℝ, IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (9*s)},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C)
    (annulus : (∫ x in intrinsicAnnulus g p s (9*s), -2*surfaceGaussianCurvature g x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ lemmaOneTenEpsilon C) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s → surfaceCurvatureScale Y x ≤ C_H / s :=
  lemma_one_ten_of_planar_core core g smooth isometric embedded regular minimal nonpositive p hs hC
    (proper (27*s)) (normal_intrinsic_ball_of_simply_connected_space g p proper nonpositive (9*s))
    mass annulus

/-- **CM II Corollary 1.18** on a complete simply connected surface: only the total curvature
bound on `B_{2s}(p)` remains. -/
theorem normal_intrinsic_ball_corollary_one_eighteen_of_simply_connected_space
    [SimplyConnectedSpace M] {C_H : ℝ}
    (core : PlanarLemmaOneTenCore C_H) (hCH : 0 ≤ C_H) (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (embedded : Function.Injective Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    (proper : ∀ (x : M) (R : ℝ), IsCompact {y | riemannianEDistOf g x y ≤ ENNReal.ofReal R})
    {C_I : ℝ} (hCI : 0 ≤ C_I) :
    ∃ C_P : ℝ, ∀ (p : M) (s : ℝ), 0 < s →
      (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (2*s)},
        -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C_I →
      ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s →
        surfaceCurvatureScale Y x ^ 2 ≤ C_P / s ^ 2 := by
  obtain ⟨C_P, bound⟩ := corollary_one_eighteen_of_planar_core core hCH g smooth isometric
    embedded regular minimal nonpositive hCI
  exact ⟨C_P, fun p s hs mass => bound p s hs (proper p (4*s))
    (fun x _ => normal_intrinsic_ball_of_simply_connected_space g x (proper x) nonpositive s) mass⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.normal_intrinsic_ball_cover_of_simply_connected
#print axioms TwoAxisHelicoid.normal_intrinsic_ball_lemma_one_ten_of_injOn
#print axioms TwoAxisHelicoid.normal_intrinsic_ball_corollary_one_eighteen_of_injOn
#print axioms TwoAxisHelicoid.normal_intrinsic_ball_lemma_one_ten_of_simply_connected
#print axioms TwoAxisHelicoid.normal_intrinsic_ball_corollary_one_eighteen_of_simply_connected
#print axioms TwoAxisHelicoid.normal_intrinsic_ball_lemma_one_ten_of_simply_connected_space
#print axioms TwoAxisHelicoid.normal_intrinsic_ball_corollary_one_eighteen_of_simply_connected_space
