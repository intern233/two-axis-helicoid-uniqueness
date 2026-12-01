import TwoAxisHelicoid.LemmaOneTenAssemblyCorollary
import TwoAxisHelicoid.LemmaOneTenRadoClosure
import TwoAxisHelicoid.NormalIntrinsicBallLemmaOneTen

/-!
# CM II Lemma 1.10 and Corollary 1.18: assembly

Three strict-built pieces are combined here.

* T1–T5 (TwoAxisHelicoid/LemmaOneTenTopology*, `GaussPolarImmersion.lemma110_top_level_disk`) and Radó plus
  Heinz (TwoAxisHelicoid/LemmaOneTenRado*, `lemma110_rado_planar_core_holds`) prove the planar core with
  Heinz constant `3072`: `lemma110_assembly_planar_core : PlanarLemmaOneTenCore 3072`.
* `lemma_one_ten_of_planar_core` and the explicit-constant pigeonhole
  `lemma110_assembly_corollary_one_eighteen_of_core` turn it into CM II Lemma 1.10
  (`κ ≤ 3072 / s` on `B_s(p)`, with `ε = lemmaOneTenEpsilon C`) and CM II Corollary 1.18
  (`κ² ≤ C_P / s²` on `B_s(p)` with `C_P = lemma110AssemblyCorollaryConstant 3072 C_I`, which
  depends only on `C_I`). Both still take the normal-ball hypothesis `IsNormalIntrinsicBall`.
* S3 (TwoAxisHelicoid/NormalIntrinsicBall*) discharges the normal-ball hypothesis:
  - `_of_injOn`: `exp_p` injective on `D_{9s}` (resp. every `exp_x` injective on `D_s`), i.e.
    the balls avoid the cut locus. This is CM II Lemma 1.1's hypothesis.
  - `_of_complete`: the surface is complete at `p` (every closed intrinsic ball about `p` is
    compact) and `B_{9s}(p)` (resp. `B_{2s}(p)`) lies in a simply connected open set.
  - `_of_complete_disk`: the surface is complete at `p` and the open ball `B_{9s}(p)`
    (resp. `B_{2s}(p)`) is itself simply connected. This is CM's "`B_{9s}` is a disk".
  - `_of_simply_connected_space`: a complete simply connected surface. No normal-ball or
    compactness hypothesis remains; only the curvature masses do.

CM's literal setting is an embedded minimal disk with boundary, which is not complete. There the
single missing input is `LemmaOneTenDiskCutLocusFree`: on a simply connected surface with
`K ≤ 0`, an intrinsic ball `B_r(p)` with compact closed `3r`-ball avoids the cut locus. It is true
by Gauss–Bonnet but not formalized (the covering argument of S3 needs completeness). Lemma 1.10
and Corollary 1.18 for incomplete disks are proved from it (`_of_disk`).

Hypotheses kept from the reduction in every version: `smooth`, `isometric`, `embedded`
(injective `Y`), `regular`, `minimal`, `nonpositive` (`K ≤ 0`, implied by minimality through the
Gauss equation, but taken as a hypothesis throughout the Lemma 1.10 chain), and for Lemma 1.10 a
compact closed `27s`-ball about `p` (the Gauss polar parametrization of `D_{9s}` uses the
exponential map on `D_{27s}`). In the complete versions that compactness comes from completeness.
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

/-- **The planar Radó core of CM II Lemma 1.10 holds with Heinz constant `C_H = 3072`**
(T1–T5: TwoAxisHelicoid/LemmaOneTenTopology*; Radó and Heinz: TwoAxisHelicoid/LemmaOneTenRado*). -/
theorem lemma110_assembly_planar_core : PlanarLemmaOneTenCore 3072 :=
  lemma110_rado_planar_core_holds

/-- **The remaining input for incomplete disks** (step S3 of CM II Lemma 1.10 in CM's literal
setting, an embedded minimal disk with boundary, which is not a complete surface). On a simply
connected surface with `K ≤ 0`, an intrinsic ball `B_r(p)` whose closed `3r`-ball is compact
avoids the cut locus of `p`: `exp_p` is injective on `D_r`.

This is true. The surface is a plane: it is simply connected, and `K ≤ 0` rules out the sphere.
Two distinct geodesic segments from `p` of length `< r` with the same endpoint contain a simple
geodesic bigon or loop. That curve bounds a disk with `∫ K ≤ 0` and at most two corners, each of
exterior angle `< π`, which contradicts Gauss–Bonnet. It is not formalized: the covering argument
of TwoAxisHelicoid/NormalIntrinsicBallCovering needs completeness. -/
def LemmaOneTenDiskCutLocusFree : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M]
    [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [SimplyConnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) (r : ℝ),
    IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (3*r)} →
    (∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0) →
    InjOn (framedExpMap g p) (ball (0:ℂ) r)

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]

omit [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] in
/-- On a connected surface, completeness at one point (every closed intrinsic ball about `p` is
compact) gives compact closed intrinsic balls about every point. -/
theorem lemma110_assembly_proper_everywhere (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {p : M}
    (complete : ∀ R : ℝ, IsCompact {y | riemannianEDistOf g p y ≤ ENNReal.ofReal R})
    (x : M) (R : ℝ) : IsCompact {y | riemannianEDistOf g x y ≤ ENNReal.ofReal R} := by
  let := intrinsicSurfaceMetric g
  have hd (a b : M) : riemannianEDistOf g a b = ENNReal.ofReal (dist a b) := by
    rw [← intrinsicSurfaceMetric_edist, edist_dist]
  have near : riemannianEDistOf g p x < ENNReal.ofReal (dist p x + 1) := by
    rw [hd]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  rcases le_or_gt 0 R with hR | hR
  · exact normal_intrinsic_ball_compact_of_near g (by positivity) hR (complete _) near
  · have same : {y | riemannianEDistOf g x y ≤ ENNReal.ofReal R} =
        {y | riemannianEDistOf g x y ≤ ENNReal.ofReal 0} := by
      rw [ENNReal.ofReal_of_nonpos hR.le, ENNReal.ofReal_zero]
    rw [same]
    exact normal_intrinsic_ball_compact_of_near g (by positivity) le_rfl (complete _) near

private local instance lemma110AssemblyMeasurableSpace : MeasurableSpace M := borel M
private local instance lemma110AssemblyBorelSpace : BorelSpace M := ⟨rfl⟩

/-! ### CM II Lemma 1.10 -/

/-- **CM II Lemma 1.10** (`κ ≤ 3072 / s` on `B_s(p)`) for a normal intrinsic ball `B_{9s}(p)` of an
embedded minimal surface, with `ε = lemmaOneTenEpsilon C`. -/
theorem lemma110_assembly_lemma_one_ten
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
    (normal : IsNormalIntrinsicBall g p (9*s))
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (9*s)},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C)
    (annulus : (∫ x in intrinsicAnnulus g p s (9*s), -2*surfaceGaussianCurvature g x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ lemmaOneTenEpsilon C) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s → surfaceCurvatureScale Y x ≤ 3072 / s :=
  lemma_one_ten_of_planar_core lemma110_assembly_planar_core g smooth isometric embedded regular
    minimal nonpositive p hs hC compact normal mass annulus

/-- **CM II Lemma 1.10** for a ball `B_{9s}(p)` avoiding the cut locus (`exp_p` injective on
`D_{9s}`, the hypothesis of CM II Lemma 1.1), with `B̄_{27s}(p)` compact. -/
theorem lemma110_assembly_lemma_one_ten_of_injOn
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
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s → surfaceCurvatureScale Y x ≤ 3072 / s :=
  normal_intrinsic_ball_lemma_one_ten_of_injOn lemma110_assembly_planar_core g smooth isometric
    embedded regular minimal nonpositive p hs hC compact injective mass annulus

/-- **CM II Lemma 1.10** on a surface complete at `p` (every closed intrinsic ball about `p`
compact), for a ball `B_{9s}(p)` inside a simply connected open set. -/
theorem lemma110_assembly_lemma_one_ten_of_complete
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
    (p : M) (complete : ∀ R : ℝ, IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C) {V : Set M} (hV : IsOpen V) [SimplyConnectedSpace V]
    (inside : {x | riemannianEDistOf g p x < ENNReal.ofReal (9*s)} ⊆ V)
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (9*s)},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C)
    (annulus : (∫ x in intrinsicAnnulus g p s (9*s), -2*surfaceGaussianCurvature g x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ lemmaOneTenEpsilon C) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s → surfaceCurvatureScale Y x ≤ 3072 / s :=
  normal_intrinsic_ball_lemma_one_ten_of_simply_connected lemma110_assembly_planar_core g smooth
    isometric embedded regular minimal nonpositive p complete hs hC hV inside mass annulus

/-- **CM II Lemma 1.10, "`B_{9s}` is a disk"**: on a surface complete at `p`, if the open intrinsic
ball `B_{9s}(p)` is simply connected. -/
theorem lemma110_assembly_lemma_one_ten_of_complete_disk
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
    (p : M) (complete : ∀ R : ℝ, IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    [SimplyConnectedSpace {x | riemannianEDistOf g p x < ENNReal.ofReal (9*s)}]
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (9*s)},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C)
    (annulus : (∫ x in intrinsicAnnulus g p s (9*s), -2*surfaceGaussianCurvature g x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ lemmaOneTenEpsilon C) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s → surfaceCurvatureScale Y x ≤ 3072 / s :=
  lemma110_assembly_lemma_one_ten_of_complete g smooth isometric embedded regular minimal
    nonpositive p complete hs hC (intrinsic_open_ball_isOpen g p (9*s)) (fun _ h => h) mass annulus

/-- **CM II Lemma 1.10** on a complete simply connected surface: only the two curvature-mass
hypotheses remain. -/
theorem lemma110_assembly_lemma_one_ten_of_simply_connected_space [SimplyConnectedSpace M]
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
    (p : M) (complete : ∀ R : ℝ, IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (9*s)},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C)
    (annulus : (∫ x in intrinsicAnnulus g p s (9*s), -2*surfaceGaussianCurvature g x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ lemmaOneTenEpsilon C) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s → surfaceCurvatureScale Y x ≤ 3072 / s :=
  normal_intrinsic_ball_lemma_one_ten_of_simply_connected_space lemma110_assembly_planar_core g
    smooth isometric embedded regular minimal nonpositive p complete hs hC mass annulus

/-- **CM II Lemma 1.10 for an incomplete embedded minimal disk** (CM's literal setting: a simply
connected surface; here `B̄_{27s}(p)` is compact, where CM only assumes `B_{9s} ⊂ Σ`), from the
single missing input `LemmaOneTenDiskCutLocusFree`. -/
theorem lemma110_assembly_lemma_one_ten_of_disk (cutFree : LemmaOneTenDiskCutLocusFree.{u})
    [SimplyConnectedSpace M]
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
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (9*s)},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C)
    (annulus : (∫ x in intrinsicAnnulus g p s (9*s), -2*surfaceGaussianCurvature g x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ lemmaOneTenEpsilon C) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s → surfaceCurvatureScale Y x ≤ 3072 / s :=
  lemma110_assembly_lemma_one_ten_of_injOn g smooth isometric embedded regular minimal nonpositive
    p hs hC compact
    (cutFree M g p (9*s) (by rwa [show 3*(9*s) = 27*s by ring]) nonpositive) mass annulus

/-! ### CM II Corollary 1.18, with the explicit constant `lemma110AssemblyCorollaryConstant 3072 C_I` -/

/-- **CM II Corollary 1.18** with `C_P = lemma110AssemblyCorollaryConstant 3072 C_I` (depending only
on `C_I`): if every `B_s(x)`, `x ∈ B_s(p)`, is a normal intrinsic ball, `B̄_{4s}(p)` is compact and
`∫_{B_{2s}(p)} |A|² ≤ C_I`, then `κ² ≤ C_P s⁻²` on `B_s(p)`. -/
theorem lemma110_assembly_corollary_one_eighteen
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
    {C_I : ℝ} (hCI : 0 ≤ C_I) (p : M) {s : ℝ} (hs : 0 < s)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (4*s)})
    (normal : ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s → IsNormalIntrinsicBall g x s)
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (2*s)},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C_I) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s →
      surfaceCurvatureScale Y x ^ 2 ≤ lemma110AssemblyCorollaryConstant 3072 C_I / s ^ 2 :=
  lemma110_assembly_corollary_one_eighteen_of_core lemma110_assembly_planar_core (by norm_num) g
    smooth isometric embedded regular minimal nonpositive hCI p hs compact normal mass

/-- **CM II Corollary 1.18** for balls avoiding the cut locus: each `exp_x`, `x ∈ B_s(p)`, is
injective on `D_s`, and `B̄_{4s}(p)` is compact. -/
theorem lemma110_assembly_corollary_one_eighteen_of_injOn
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
    {C_I : ℝ} (hCI : 0 ≤ C_I) (p : M) {s : ℝ} (hs : 0 < s)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (4*s)})
    (injective : ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s →
      InjOn (framedExpMap g x) (ball (0:ℂ) s))
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (2*s)},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C_I) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s →
      surfaceCurvatureScale Y x ^ 2 ≤ lemma110AssemblyCorollaryConstant 3072 C_I / s ^ 2 :=
  lemma110_assembly_corollary_one_eighteen g smooth isometric embedded regular minimal nonpositive
    hCI p hs compact (normal_intrinsic_ball_cover_of_injOn g p hs compact nonpositive injective) mass

/-- **CM II Corollary 1.18** on a surface complete at `p`, for a ball `B_{2s}(p)` inside a simply
connected open set. -/
theorem lemma110_assembly_corollary_one_eighteen_of_complete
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
    {C_I : ℝ} (hCI : 0 ≤ C_I) (p : M)
    (complete : ∀ R : ℝ, IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    {s : ℝ} (hs : 0 < s) {V : Set M} (hV : IsOpen V) [SimplyConnectedSpace V]
    (inside : {x | riemannianEDistOf g p x < ENNReal.ofReal (2*s)} ⊆ V)
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (2*s)},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C_I) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s →
      surfaceCurvatureScale Y x ^ 2 ≤ lemma110AssemblyCorollaryConstant 3072 C_I / s ^ 2 :=
  lemma110_assembly_corollary_one_eighteen g smooth isometric embedded regular minimal nonpositive
    hCI p hs (complete (4*s))
    (normal_intrinsic_ball_cover_of_simply_connected g p
      (lemma110_assembly_proper_everywhere g complete) nonpositive hs hV inside) mass

/-- **CM II Corollary 1.18, "`B_{2s}` is a disk"**: on a surface complete at `p`, if the open
intrinsic ball `B_{2s}(p)` is simply connected. -/
theorem lemma110_assembly_corollary_one_eighteen_of_complete_disk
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
    {C_I : ℝ} (hCI : 0 ≤ C_I) (p : M)
    (complete : ∀ R : ℝ, IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    {s : ℝ} (hs : 0 < s)
    [SimplyConnectedSpace {x | riemannianEDistOf g p x < ENNReal.ofReal (2*s)}]
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (2*s)},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C_I) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s →
      surfaceCurvatureScale Y x ^ 2 ≤ lemma110AssemblyCorollaryConstant 3072 C_I / s ^ 2 :=
  lemma110_assembly_corollary_one_eighteen_of_complete g smooth isometric embedded regular minimal
    nonpositive hCI p complete hs (intrinsic_open_ball_isOpen g p (2*s)) (fun _ h => h) mass

/-- **CM II Corollary 1.18** on a complete simply connected surface: only the total curvature bound
on `B_{2s}(p)` remains. -/
theorem lemma110_assembly_corollary_one_eighteen_of_simply_connected_space [SimplyConnectedSpace M]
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
    {C_I : ℝ} (hCI : 0 ≤ C_I) (p : M)
    (complete : ∀ R : ℝ, IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    {s : ℝ} (hs : 0 < s)
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (2*s)},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C_I) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s →
      surfaceCurvatureScale Y x ^ 2 ≤ lemma110AssemblyCorollaryConstant 3072 C_I / s ^ 2 :=
  lemma110_assembly_corollary_one_eighteen g smooth isometric embedded regular minimal nonpositive
    hCI p hs (complete (4*s))
    (fun x _ => normal_intrinsic_ball_of_simply_connected_space g x
      (lemma110_assembly_proper_everywhere g complete x) nonpositive s) mass

/-- **CM II Corollary 1.18 for an incomplete embedded minimal disk** (CM's literal setting: a simply
connected surface; here `B̄_{4s}(p)` is compact, where CM only assumes `B_{2s} ⊂ Σ`), from the
single missing input `LemmaOneTenDiskCutLocusFree`. -/
theorem lemma110_assembly_corollary_one_eighteen_of_disk
    (cutFree : LemmaOneTenDiskCutLocusFree.{u}) [SimplyConnectedSpace M]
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
    {C_I : ℝ} (hCI : 0 ≤ C_I) (p : M) {s : ℝ} (hs : 0 < s)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (4*s)})
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (2*s)},
      -2*surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C_I) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s →
      surfaceCurvatureScale Y x ^ 2 ≤ lemma110AssemblyCorollaryConstant 3072 C_I / s ^ 2 :=
  lemma110_assembly_corollary_one_eighteen_of_injOn g smooth isometric embedded regular minimal
    nonpositive hCI p hs compact
    (fun x hx => cutFree M g x s
      (normal_intrinsic_ball_compact_of_near g hs.le (by positivity)
        (by rwa [show s + 3*s = 4*s by ring]) hx) nonpositive) mass

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.lemma110_assembly_planar_core
#print axioms TwoAxisHelicoid.lemma110_assembly_proper_everywhere
#print axioms TwoAxisHelicoid.lemma110_assembly_lemma_one_ten
#print axioms TwoAxisHelicoid.lemma110_assembly_lemma_one_ten_of_injOn
#print axioms TwoAxisHelicoid.lemma110_assembly_lemma_one_ten_of_complete
#print axioms TwoAxisHelicoid.lemma110_assembly_lemma_one_ten_of_complete_disk
#print axioms TwoAxisHelicoid.lemma110_assembly_lemma_one_ten_of_simply_connected_space
#print axioms TwoAxisHelicoid.lemma110_assembly_lemma_one_ten_of_disk
#print axioms TwoAxisHelicoid.lemma110_assembly_corollary_one_eighteen
#print axioms TwoAxisHelicoid.lemma110_assembly_corollary_one_eighteen_of_injOn
#print axioms TwoAxisHelicoid.lemma110_assembly_corollary_one_eighteen_of_complete
#print axioms TwoAxisHelicoid.lemma110_assembly_corollary_one_eighteen_of_complete_disk
#print axioms TwoAxisHelicoid.lemma110_assembly_corollary_one_eighteen_of_simply_connected_space
#print axioms TwoAxisHelicoid.lemma110_assembly_corollary_one_eighteen_of_disk
