import TwoAxisHelicoid.LemmaOneTenAssembly
import TwoAxisHelicoid.MinimalNonpositiveCurvature

/-!
# CM II Lemma 1.10 and Corollary 1.18 without the curvature-sign hypothesis

Every theorem of TwoAxisHelicoid/LemmaOneTenAssembly carries, besides the chart-level minimal hypothesis
`minimal`, the hypothesis `nonpositive` (`K ≤ 0`). It is implied by `smooth`, `isometric`,
`regular` and `minimal` through the Gauss equation (`minimal_nonpos_curv_sectional`,
TwoAxisHelicoid/MinimalNonpositiveCurvature). The versions below drop it; the statements are otherwise
those of TwoAxisHelicoid/LemmaOneTenAssembly, with `lemma110_assembly_` renamed to `minimal_nonpos_curv_`.

For incomplete disks (CM's literal setting) the single remaining input is still
`LemmaOneTenDiskCutLocusFree`, now applied to the derived sign.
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

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]

private local instance minimalNonposCurvAssemblyMeasurableSpace : MeasurableSpace M := borel M
private local instance minimalNonposCurvAssemblyBorelSpace : BorelSpace M := ⟨rfl⟩

/-- **CM II Lemma 1.10 without the curvature-sign hypothesis** (`κ ≤ 3072 / s` on `B_s(p)`) for a
normal intrinsic ball `B_{9s}(p)` of an embedded minimal surface, with `ε = lemmaOneTenEpsilon C`.
`K ≤ 0` is derived from minimality (`minimal_nonpos_curv_sectional`). -/
theorem minimal_nonpos_curv_lemma_one_ten
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (embedded : Function.Injective Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (p : M) {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (27*s)})
    (normal : IsNormalIntrinsicBall g p (9*s))
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (9*s)},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C)
    (annulus : (∫ x in intrinsicAnnulus g p s (9*s), -2*surfaceGaussianCurvature g x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ lemmaOneTenEpsilon C) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s → surfaceCurvatureScale Y x ≤ 3072 / s :=
  lemma110_assembly_lemma_one_ten g smooth isometric embedded regular minimal
    (minimal_nonpos_curv_sectional g smooth isometric regular minimal) p hs hC compact normal mass
    annulus

/-- **CM II Lemma 1.10 without the curvature-sign hypothesis**, for a ball `B_{9s}(p)` avoiding the
cut locus (`exp_p` injective on `D_{9s}`), with `B̄_{27s}(p)` compact. -/
theorem minimal_nonpos_curv_lemma_one_ten_of_injOn
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (embedded : Function.Injective Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (p : M) {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (27*s)})
    (injective : InjOn (framedExpMap g p) (ball (0:ℂ) (9*s)))
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (9*s)},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C)
    (annulus : (∫ x in intrinsicAnnulus g p s (9*s), -2*surfaceGaussianCurvature g x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ lemmaOneTenEpsilon C) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s → surfaceCurvatureScale Y x ≤ 3072 / s :=
  lemma110_assembly_lemma_one_ten_of_injOn g smooth isometric embedded regular minimal
    (minimal_nonpos_curv_sectional g smooth isometric regular minimal) p hs hC compact injective
    mass annulus

/-- **CM II Lemma 1.10 without the curvature-sign hypothesis**, on a surface complete at `p`, for a
ball `B_{9s}(p)` inside a simply connected open set. -/
theorem minimal_nonpos_curv_lemma_one_ten_of_complete
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (embedded : Function.Injective Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (p : M) (complete : ∀ R : ℝ, IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C) {V : Set M} (hV : IsOpen V) [SimplyConnectedSpace V]
    (inside : {x | riemannianEDistOf g p x < ENNReal.ofReal (9*s)} ⊆ V)
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (9*s)},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C)
    (annulus : (∫ x in intrinsicAnnulus g p s (9*s), -2*surfaceGaussianCurvature g x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ lemmaOneTenEpsilon C) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s → surfaceCurvatureScale Y x ≤ 3072 / s :=
  lemma110_assembly_lemma_one_ten_of_complete g smooth isometric embedded regular minimal
    (minimal_nonpos_curv_sectional g smooth isometric regular minimal) p complete hs hC hV inside
    mass annulus

/-- **CM II Lemma 1.10 without the curvature-sign hypothesis, "`B_{9s}` is a disk"**: on a surface
complete at `p`, if the open intrinsic ball `B_{9s}(p)` is simply connected. -/
theorem minimal_nonpos_curv_lemma_one_ten_of_complete_disk
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (embedded : Function.Injective Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (p : M) (complete : ∀ R : ℝ, IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    [SimplyConnectedSpace {x | riemannianEDistOf g p x < ENNReal.ofReal (9*s)}]
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (9*s)},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C)
    (annulus : (∫ x in intrinsicAnnulus g p s (9*s), -2*surfaceGaussianCurvature g x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ lemmaOneTenEpsilon C) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s → surfaceCurvatureScale Y x ≤ 3072 / s :=
  lemma110_assembly_lemma_one_ten_of_complete_disk g smooth isometric embedded regular minimal
    (minimal_nonpos_curv_sectional g smooth isometric regular minimal) p complete hs hC mass
    annulus

/-- **CM II Lemma 1.10 without the curvature-sign hypothesis**, on a complete simply connected
surface: only the two curvature-mass hypotheses remain. -/
theorem minimal_nonpos_curv_lemma_one_ten_of_simply_connected_space [SimplyConnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (embedded : Function.Injective Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (p : M) (complete : ∀ R : ℝ, IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (9*s)},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C)
    (annulus : (∫ x in intrinsicAnnulus g p s (9*s), -2*surfaceGaussianCurvature g x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ lemmaOneTenEpsilon C) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s → surfaceCurvatureScale Y x ≤ 3072 / s :=
  lemma110_assembly_lemma_one_ten_of_simply_connected_space g smooth isometric embedded regular
    minimal (minimal_nonpos_curv_sectional g smooth isometric regular minimal) p complete hs hC
    mass annulus

/-- **CM II Lemma 1.10 for an incomplete embedded minimal disk, without the curvature-sign
hypothesis**, from the single missing input `LemmaOneTenDiskCutLocusFree` (whose `K ≤ 0` premise
is now supplied by `minimal_nonpos_curv_sectional`). -/
theorem minimal_nonpos_curv_lemma_one_ten_of_disk (cutFree : LemmaOneTenDiskCutLocusFree.{u})
    [SimplyConnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (embedded : Function.Injective Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (p : M) {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (27*s)})
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (9*s)},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C)
    (annulus : (∫ x in intrinsicAnnulus g p s (9*s), -2*surfaceGaussianCurvature g x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ lemmaOneTenEpsilon C) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s → surfaceCurvatureScale Y x ≤ 3072 / s :=
  lemma110_assembly_lemma_one_ten_of_disk cutFree g smooth isometric embedded regular minimal
    (minimal_nonpos_curv_sectional g smooth isometric regular minimal) p hs hC compact mass annulus

/-- **CM II Corollary 1.18 without the curvature-sign hypothesis**, with
`C_P = lemma110AssemblyCorollaryConstant 3072 C_I`: if every `B_s(x)`, `x ∈ B_s(p)`, is a normal
intrinsic ball, `B̄_{4s}(p)` is compact and `∫_{B_{2s}(p)} |A|² ≤ C_I`, then `κ² ≤ C_P s⁻²` on
`B_s(p)`. -/
theorem minimal_nonpos_curv_corollary_one_eighteen
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (embedded : Function.Injective Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {C_I : ℝ} (hCI : 0 ≤ C_I) (p : M) {s : ℝ} (hs : 0 < s)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (4*s)})
    (normal : ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s → IsNormalIntrinsicBall g x s)
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (2*s)},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C_I) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s →
      surfaceCurvatureScale Y x ^ 2 ≤ lemma110AssemblyCorollaryConstant 3072 C_I / s ^ 2 :=
  lemma110_assembly_corollary_one_eighteen g smooth isometric embedded regular minimal
    (minimal_nonpos_curv_sectional g smooth isometric regular minimal) hCI p hs compact normal mass

/-- **CM II Corollary 1.18 without the curvature-sign hypothesis**, for balls avoiding the cut
locus: each `exp_x`, `x ∈ B_s(p)`, is injective on `D_s`, and `B̄_{4s}(p)` is compact. -/
theorem minimal_nonpos_curv_corollary_one_eighteen_of_injOn
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (embedded : Function.Injective Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {C_I : ℝ} (hCI : 0 ≤ C_I) (p : M) {s : ℝ} (hs : 0 < s)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (4*s)})
    (injective : ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s →
      InjOn (framedExpMap g x) (ball (0:ℂ) s))
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (2*s)},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C_I) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s →
      surfaceCurvatureScale Y x ^ 2 ≤ lemma110AssemblyCorollaryConstant 3072 C_I / s ^ 2 :=
  lemma110_assembly_corollary_one_eighteen_of_injOn g smooth isometric embedded regular minimal
    (minimal_nonpos_curv_sectional g smooth isometric regular minimal) hCI p hs compact injective
    mass

/-- **CM II Corollary 1.18 without the curvature-sign hypothesis**, on a surface complete at `p`, for
a ball `B_{2s}(p)` inside a simply connected open set. -/
theorem minimal_nonpos_curv_corollary_one_eighteen_of_complete
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (embedded : Function.Injective Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {C_I : ℝ} (hCI : 0 ≤ C_I) (p : M)
    (complete : ∀ R : ℝ, IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    {s : ℝ} (hs : 0 < s) {V : Set M} (hV : IsOpen V) [SimplyConnectedSpace V]
    (inside : {x | riemannianEDistOf g p x < ENNReal.ofReal (2*s)} ⊆ V)
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (2*s)},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C_I) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s →
      surfaceCurvatureScale Y x ^ 2 ≤ lemma110AssemblyCorollaryConstant 3072 C_I / s ^ 2 :=
  lemma110_assembly_corollary_one_eighteen_of_complete g smooth isometric embedded regular minimal
    (minimal_nonpos_curv_sectional g smooth isometric regular minimal) hCI p complete hs hV inside
    mass

/-- **CM II Corollary 1.18 without the curvature-sign hypothesis, "`B_{2s}` is a disk"**: on a
surface complete at `p`, if the open intrinsic ball `B_{2s}(p)` is simply connected. -/
theorem minimal_nonpos_curv_corollary_one_eighteen_of_complete_disk
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (embedded : Function.Injective Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {C_I : ℝ} (hCI : 0 ≤ C_I) (p : M)
    (complete : ∀ R : ℝ, IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    {s : ℝ} (hs : 0 < s)
    [SimplyConnectedSpace {x | riemannianEDistOf g p x < ENNReal.ofReal (2*s)}]
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (2*s)},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C_I) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s →
      surfaceCurvatureScale Y x ^ 2 ≤ lemma110AssemblyCorollaryConstant 3072 C_I / s ^ 2 :=
  lemma110_assembly_corollary_one_eighteen_of_complete_disk g smooth isometric embedded regular
    minimal (minimal_nonpos_curv_sectional g smooth isometric regular minimal) hCI p complete hs
    mass

/-- **CM II Corollary 1.18 without the curvature-sign hypothesis**, on a complete simply connected
surface: only the total curvature bound on `B_{2s}(p)` remains. -/
theorem minimal_nonpos_curv_corollary_one_eighteen_of_simply_connected_space [SimplyConnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (embedded : Function.Injective Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {C_I : ℝ} (hCI : 0 ≤ C_I) (p : M)
    (complete : ∀ R : ℝ, IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    {s : ℝ} (hs : 0 < s)
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (2*s)},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C_I) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s →
      surfaceCurvatureScale Y x ^ 2 ≤ lemma110AssemblyCorollaryConstant 3072 C_I / s ^ 2 :=
  lemma110_assembly_corollary_one_eighteen_of_simply_connected_space g smooth isometric embedded
    regular minimal (minimal_nonpos_curv_sectional g smooth isometric regular minimal) hCI p
    complete hs mass

/-- **CM II Corollary 1.18 for an incomplete embedded minimal disk, without the curvature-sign
hypothesis**, from the single missing input `LemmaOneTenDiskCutLocusFree`. -/
theorem minimal_nonpos_curv_corollary_one_eighteen_of_disk
    (cutFree : LemmaOneTenDiskCutLocusFree.{u}) [SimplyConnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (embedded : Function.Injective Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {C_I : ℝ} (hCI : 0 ≤ C_I) (p : M) {s : ℝ} (hs : 0 < s)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (4*s)})
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (2*s)},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C_I) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s →
      surfaceCurvatureScale Y x ^ 2 ≤ lemma110AssemblyCorollaryConstant 3072 C_I / s ^ 2 :=
  lemma110_assembly_corollary_one_eighteen_of_disk cutFree g smooth isometric embedded regular
    minimal (minimal_nonpos_curv_sectional g smooth isometric regular minimal) hCI p hs compact
    mass

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.minimal_nonpos_curv_lemma_one_ten
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_lemma_one_ten_of_injOn
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_lemma_one_ten_of_complete
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_lemma_one_ten_of_complete_disk
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_lemma_one_ten_of_simply_connected_space
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_lemma_one_ten_of_disk
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_corollary_one_eighteen
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_corollary_one_eighteen_of_injOn
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_corollary_one_eighteen_of_complete
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_corollary_one_eighteen_of_complete_disk
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_corollary_one_eighteen_of_simply_connected_space
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_corollary_one_eighteen_of_disk
