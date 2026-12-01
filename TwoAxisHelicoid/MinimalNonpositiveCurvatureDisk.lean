import TwoAxisHelicoid.DiskCutLocusFreeLocal
import TwoAxisHelicoid.MinimalNonpositiveCurvatureAssembly

/-!
# Unconditional incomplete-disk CM II Lemma 1.10, Corollary 1.18, and normal intrinsic balls

Combines `TwoAxisHelicoid.DiskCutLocusFreeLocal` (cut-locus-free intrinsic balls inside an incomplete
topological disk with `K ≤ 0`, without geodesic completeness) with
`TwoAxisHelicoid.MinimalNonpositiveCurvatureAssembly` (`K ≤ 0` from minimality via the Gauss equation) to
discharge the cut-locus hypothesis completely for incomplete embedded minimal disks:

* `minimal_nonpos_curv_disk_normal_ball` (and `_of_plane`, `_of_closed_disk`): local
  `IsNormalIntrinsicBall g p r` inside an open topological disk `V ≃ₜ ball (0:ℂ) 1` (or `V ≃ₜ ℂ`,
  or closed topological disk `closedBall (0:ℂ) 1 ≃ₜ closure V`) containing `B_r(p)` with compact
  `B̄_R(p)` (`r ≤ R`), ready for CM II Lemma 2.15 (B);
* `minimal_nonpos_curv_disk_lemma_one_ten` (and `_of_plane`, `_of_closed_disk`, `_global`,
  `_global_plane`): unconditional incomplete-disk CM II Lemma 1.10 (`κ ≤ 3072 / s` on `B_s(p)`);
* `minimal_nonpos_curv_disk_corollary_one_eighteen` (and `_of_plane`, `_of_closed_disk`,
  `_global`, `_global_plane`): unconditional incomplete-disk CM II Corollary 1.18
  (`κ² ≤ lemma110AssemblyCorollaryConstant 3072 C_I / s²` on `B_s(p)`);
* `minimal_nonpos_curv_disk_cut_locus_free_of_classification`: reduces the abstract
  `SimplyConnectedSpace M` statement `LemmaOneTenDiskCutLocusFree` purely to the topological
  classification of noncompact simply connected 2-manifolds (`Nonempty (M ≃ₜ ℂ)`), handling the
  compact case unconditionally.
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

private local instance minimalNonposCurvDiskMeasurableSpace : MeasurableSpace M := borel M
private local instance minimalNonposCurvDiskBorelSpace : BorelSpace M := ⟨rfl⟩

/-! ### Local normal intrinsic balls on incomplete embedded minimal disks (CM II Lemma 2.15 (B)) -/

/-- **Unconditional local normal intrinsic ball on an incomplete minimal surface** (for CM II
Lemma 2.15 (B)): if `B_r(p)` lies in an open topological disk `V ≃ₜ ball (0:ℂ) 1` and `B̄_R(p)` is
compact for some `R ≥ r`, then `B_r(p)` is a normal intrinsic ball. -/
theorem minimal_nonpos_curv_disk_normal_ball
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w) = g.inner p v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (p : M) {r R : ℝ} (hrR : r ≤ R)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    {V : Set M} (openV : IsOpen V) (hV : V ≃ₜ ball (0:ℂ) 1)
    (insideV : {x | riemannianEDistOf g p x < ENNReal.ofReal r} ⊆ V) :
    IsNormalIntrinsicBall g p r :=
  disk_cut_locus_free_local_normal_ball g p hrR compact
    (minimal_nonpos_curv_sectional g smooth isometric regular minimal) openV hV insideV

/-- **Unconditional local normal intrinsic ball** inside an open planar chart `V ≃ₜ ℂ`. -/
theorem minimal_nonpos_curv_disk_normal_ball_of_plane
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w) = g.inner p v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (p : M) {r R : ℝ} (hrR : r ≤ R)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    {V : Set M} (openV : IsOpen V) (hV : V ≃ₜ ℂ)
    (insideV : {x | riemannianEDistOf g p x < ENNReal.ofReal r} ⊆ V) :
    IsNormalIntrinsicBall g p r :=
  minimal_nonpos_curv_disk_normal_ball g smooth isometric regular minimal p hrR compact openV
    (hV.trans Homeomorph.unitBall) insideV

/-- **Unconditional local normal intrinsic ball** inside a closed topological disk
`D : closedBall (0:ℂ) 1 ≃ₜ closure V`. -/
theorem minimal_nonpos_curv_disk_normal_ball_of_closed_disk
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w) = g.inner p v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (p : M) {r R : ℝ} (hrR : r ≤ R)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R})
    {V : Set M} (openV : IsOpen V) (D : closedBall (0:ℂ) 1 ≃ₜ closure V)
    (interior : ∀ z : closedBall (0:ℂ) 1, z.1 ∈ ball (0:ℂ) 1 ↔ (D z).1 ∈ V)
    (insideV : {x | riemannianEDistOf g p x < ENNReal.ofReal r} ⊆ V) :
    IsNormalIntrinsicBall g p r := by
  obtain ⟨hV⟩ := disk_cut_free_local_open_disk_of_closed_disk D interior
  exact minimal_nonpos_curv_disk_normal_ball g smooth isometric regular minimal p hrR compact openV
    hV insideV

/-! ### Unconditional incomplete-disk CM II Lemma 1.10 -/

/-- **Unconditional incomplete-disk CM II Lemma 1.10** (`κ ≤ 3072 / s` on `B_s(p)`): for an
embedded minimal surface with `B_{9s}(p)` contained in an open topological disk
`V ≃ₜ ball (0:ℂ) 1` and compact closed ball `B̄_{27s}(p)`. -/
theorem minimal_nonpos_curv_disk_lemma_one_ten
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w) = g.inner p v w)
    (embedded : Function.Injective Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (p : M) {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (27 * s)})
    {V : Set M} (openV : IsOpen V) (hV : V ≃ₜ ball (0:ℂ) 1)
    (insideV : {x | riemannianEDistOf g p x < ENNReal.ofReal (9 * s)} ⊆ V)
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (9 * s)},
      -2 * surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C)
    (annulus : (∫ x in intrinsicAnnulus g p s (9 * s), -2 * surfaceGaussianCurvature g x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ lemmaOneTenEpsilon C) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s → surfaceCurvatureScale Y x ≤ 3072 / s :=
  minimal_nonpos_curv_lemma_one_ten_of_injOn g smooth isometric embedded regular minimal p hs hC
    compact
    (disk_cut_locus_free_local g p (by linarith) compact
      (minimal_nonpos_curv_sectional g smooth isometric regular minimal) openV hV insideV)
    mass annulus

/-- **Unconditional incomplete-disk CM II Lemma 1.10** inside an open planar chart `V ≃ₜ ℂ`. -/
theorem minimal_nonpos_curv_disk_lemma_one_ten_of_plane
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w) = g.inner p v w)
    (embedded : Function.Injective Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (p : M) {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (27 * s)})
    {V : Set M} (openV : IsOpen V) (hV : V ≃ₜ ℂ)
    (insideV : {x | riemannianEDistOf g p x < ENNReal.ofReal (9 * s)} ⊆ V)
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (9 * s)},
      -2 * surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C)
    (annulus : (∫ x in intrinsicAnnulus g p s (9 * s), -2 * surfaceGaussianCurvature g x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ lemmaOneTenEpsilon C) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s → surfaceCurvatureScale Y x ≤ 3072 / s :=
  minimal_nonpos_curv_disk_lemma_one_ten g smooth isometric embedded regular minimal p hs hC compact
    openV (hV.trans Homeomorph.unitBall) insideV mass annulus

/-- **Unconditional incomplete-disk CM II Lemma 1.10** inside a closed topological disk
`D : closedBall (0:ℂ) 1 ≃ₜ closure V`. -/
theorem minimal_nonpos_curv_disk_lemma_one_ten_of_closed_disk
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w) = g.inner p v w)
    (embedded : Function.Injective Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (p : M) {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (27 * s)})
    {V : Set M} (openV : IsOpen V) (D : closedBall (0:ℂ) 1 ≃ₜ closure V)
    (interior : ∀ z : closedBall (0:ℂ) 1, z.1 ∈ ball (0:ℂ) 1 ↔ (D z).1 ∈ V)
    (insideV : {x | riemannianEDistOf g p x < ENNReal.ofReal (9 * s)} ⊆ V)
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (9 * s)},
      -2 * surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C)
    (annulus : (∫ x in intrinsicAnnulus g p s (9 * s), -2 * surfaceGaussianCurvature g x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ lemmaOneTenEpsilon C) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s → surfaceCurvatureScale Y x ≤ 3072 / s := by
  obtain ⟨hV⟩ := disk_cut_free_local_open_disk_of_closed_disk D interior
  exact minimal_nonpos_curv_disk_lemma_one_ten g smooth isometric embedded regular minimal p hs hC
    compact openV hV insideV mass annulus

/-- **Unconditional incomplete-disk CM II Lemma 1.10** on a global topological disk
`M ≃ₜ ball (0:ℂ) 1`. -/
theorem minimal_nonpos_curv_disk_lemma_one_ten_global
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w) = g.inner p v w)
    (embedded : Function.Injective Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (hM : M ≃ₜ ball (0:ℂ) 1)
    (p : M) {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (27 * s)})
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (9 * s)},
      -2 * surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C)
    (annulus : (∫ x in intrinsicAnnulus g p s (9 * s), -2 * surfaceGaussianCurvature g x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ lemmaOneTenEpsilon C) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s → surfaceCurvatureScale Y x ≤ 3072 / s :=
  minimal_nonpos_curv_disk_lemma_one_ten g smooth isometric embedded regular minimal p hs hC compact
    isOpen_univ ((Homeomorph.Set.univ M).trans hM) (subset_univ _) mass annulus

/-- **Unconditional incomplete-disk CM II Lemma 1.10** on a global topological plane `M ≃ₜ ℂ`. -/
theorem minimal_nonpos_curv_disk_lemma_one_ten_global_plane
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w) = g.inner p v w)
    (embedded : Function.Injective Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (hM : M ≃ₜ ℂ)
    (p : M) {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (27 * s)})
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (9 * s)},
      -2 * surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C)
    (annulus : (∫ x in intrinsicAnnulus g p s (9 * s), -2 * surfaceGaussianCurvature g x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ lemmaOneTenEpsilon C) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s → surfaceCurvatureScale Y x ≤ 3072 / s :=
  minimal_nonpos_curv_disk_lemma_one_ten_global g smooth isometric embedded regular minimal
    (hM.trans Homeomorph.unitBall) p hs hC compact mass annulus

/-! ### Unconditional incomplete-disk CM II Corollary 1.18 -/

/-- **Unconditional incomplete-disk CM II Corollary 1.18** with explicit constant
`C_P = lemma110AssemblyCorollaryConstant 3072 C_I`: for an embedded minimal surface with `B_{2s}(p)`
contained in an open topological disk `V ≃ₜ ball (0:ℂ) 1` and compact closed ball `B̄_{4s}(p)`. -/
theorem minimal_nonpos_curv_disk_corollary_one_eighteen
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w) = g.inner p v w)
    (embedded : Function.Injective Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {C_I : ℝ} (hCI : 0 ≤ C_I) (p : M) {s : ℝ} (hs : 0 < s)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (4 * s)})
    {V : Set M} (openV : IsOpen V) (hV : V ≃ₜ ball (0:ℂ) 1)
    (insideV : {x | riemannianEDistOf g p x < ENNReal.ofReal (2 * s)} ⊆ V)
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (2 * s)},
      -2 * surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C_I) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s →
      surfaceCurvatureScale Y x ^ 2 ≤ lemma110AssemblyCorollaryConstant 3072 C_I / s ^ 2 := by
  have nonpos := minimal_nonpos_curv_sectional g smooth isometric regular minimal
  refine minimal_nonpos_curv_corollary_one_eighteen_of_injOn g smooth isometric embedded regular
    minimal hCI p hs compact ?_ mass
  intro x hx
  have hcomp_x : IsCompact {y | riemannianEDistOf g x y ≤ ENNReal.ofReal (3 * s)} :=
    normal_intrinsic_ball_compact_of_near g hs.le (by positivity)
      (by rwa [show s + 3 * s = 4 * s by ring]) hx
  have hsub_x : {y | riemannianEDistOf g x y < ENNReal.ofReal s} ⊆ V := by
    intro y hy
    apply insideV
    change riemannianEDistOf g p y < ENNReal.ofReal (2 * s)
    rw [two_mul, ENNReal.ofReal_add hs.le hs.le]
    exact (riemannianEDistOf_triangle g p x y).trans_lt (ENNReal.add_lt_add hx hy)
  exact disk_cut_locus_free_local g x (by linarith) hcomp_x nonpos openV hV hsub_x

/-- **Unconditional incomplete-disk CM II Corollary 1.18** inside an open planar chart `V ≃ₜ ℂ`. -/
theorem minimal_nonpos_curv_disk_corollary_one_eighteen_of_plane
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w) = g.inner p v w)
    (embedded : Function.Injective Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {C_I : ℝ} (hCI : 0 ≤ C_I) (p : M) {s : ℝ} (hs : 0 < s)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (4 * s)})
    {V : Set M} (openV : IsOpen V) (hV : V ≃ₜ ℂ)
    (insideV : {x | riemannianEDistOf g p x < ENNReal.ofReal (2 * s)} ⊆ V)
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (2 * s)},
      -2 * surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C_I) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s →
      surfaceCurvatureScale Y x ^ 2 ≤ lemma110AssemblyCorollaryConstant 3072 C_I / s ^ 2 :=
  minimal_nonpos_curv_disk_corollary_one_eighteen g smooth isometric embedded regular minimal hCI p
    hs compact openV (hV.trans Homeomorph.unitBall) insideV mass

/-- **Unconditional incomplete-disk CM II Corollary 1.18** inside a closed topological disk
`D : closedBall (0:ℂ) 1 ≃ₜ closure V`. -/
theorem minimal_nonpos_curv_disk_corollary_one_eighteen_of_closed_disk
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w) = g.inner p v w)
    (embedded : Function.Injective Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {C_I : ℝ} (hCI : 0 ≤ C_I) (p : M) {s : ℝ} (hs : 0 < s)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (4 * s)})
    {V : Set M} (openV : IsOpen V) (D : closedBall (0:ℂ) 1 ≃ₜ closure V)
    (interior : ∀ z : closedBall (0:ℂ) 1, z.1 ∈ ball (0:ℂ) 1 ↔ (D z).1 ∈ V)
    (insideV : {x | riemannianEDistOf g p x < ENNReal.ofReal (2 * s)} ⊆ V)
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (2 * s)},
      -2 * surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C_I) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s →
      surfaceCurvatureScale Y x ^ 2 ≤ lemma110AssemblyCorollaryConstant 3072 C_I / s ^ 2 := by
  obtain ⟨hV⟩ := disk_cut_free_local_open_disk_of_closed_disk D interior
  exact minimal_nonpos_curv_disk_corollary_one_eighteen g smooth isometric embedded regular minimal
    hCI p hs compact openV hV insideV mass

/-- **Unconditional incomplete-disk CM II Corollary 1.18** on a global topological disk
`M ≃ₜ ball (0:ℂ) 1`. -/
theorem minimal_nonpos_curv_disk_corollary_one_eighteen_global
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w) = g.inner p v w)
    (embedded : Function.Injective Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (hM : M ≃ₜ ball (0:ℂ) 1)
    {C_I : ℝ} (hCI : 0 ≤ C_I) (p : M) {s : ℝ} (hs : 0 < s)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (4 * s)})
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (2 * s)},
      -2 * surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C_I) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s →
      surfaceCurvatureScale Y x ^ 2 ≤ lemma110AssemblyCorollaryConstant 3072 C_I / s ^ 2 :=
  minimal_nonpos_curv_disk_corollary_one_eighteen g smooth isometric embedded regular minimal hCI p
    hs compact isOpen_univ ((Homeomorph.Set.univ M).trans hM) (subset_univ _) mass

/-- **Unconditional incomplete-disk CM II Corollary 1.18** on a global topological plane
`M ≃ₜ ℂ`. -/
theorem minimal_nonpos_curv_disk_corollary_one_eighteen_global_plane
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w) = g.inner p v w)
    (embedded : Function.Injective Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (hM : M ≃ₜ ℂ)
    {C_I : ℝ} (hCI : 0 ≤ C_I) (p : M) {s : ℝ} (hs : 0 < s)
    (compact : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (4 * s)})
    (mass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (2 * s)},
      -2 * surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤ C_I) :
    ∀ x, riemannianEDistOf g p x < ENNReal.ofReal s →
      surfaceCurvatureScale Y x ^ 2 ≤ lemma110AssemblyCorollaryConstant 3072 C_I / s ^ 2 :=
  minimal_nonpos_curv_disk_corollary_one_eighteen_global g smooth isometric embedded regular minimal
    (hM.trans Homeomorph.unitBall) hCI p hs compact mass

/-! ### Reduction of abstract `LemmaOneTenDiskCutLocusFree` to 2-manifold classification -/

/-- **Reduction of `LemmaOneTenDiskCutLocusFree` to the topological classification of noncompact
simply connected 2-manifolds:** the compact case is closed unconditionally by Cartan–Hadamard
(`disk_cut_locus_free_local_of_compact_simply_connected`), and the noncompact case is closed
unconditionally once `M` is identified homeomorphically with `ℂ`
(`disk_cut_locus_free_local_global_plane`). -/
theorem minimal_nonpos_curv_disk_cut_locus_free_of_classification
    (classify : ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℝ,ℂ) ∞ N]
      [T2Space N] [SigmaCompactSpace N] [SimplyConnectedSpace N] [NoncompactSpace N],
      Nonempty (N ≃ₜ ℂ)) :
    LemmaOneTenDiskCutLocusFree.{u} := by
  intro N _ _ _ _ _ _ _ g p r compact nonpositive
  by_cases hcomp : CompactSpace N
  · exact disk_cut_locus_free_local_of_compact_simply_connected g p r nonpositive
  · have : NoncompactSpace N := ⟨fun hc => hcomp ⟨hc⟩⟩
    obtain ⟨hN⟩ := classify N
    rcases le_or_gt r 0 with hr | hr
    · intro x hx
      exfalso
      have := mem_ball_zero_iff.mp hx
      linarith [norm_nonneg x]
    · exact disk_cut_locus_free_local_global_plane g p (by linarith) compact nonpositive hN

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.minimal_nonpos_curv_disk_normal_ball
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_disk_normal_ball_of_plane
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_disk_normal_ball_of_closed_disk
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_disk_lemma_one_ten
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_disk_lemma_one_ten_of_plane
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_disk_lemma_one_ten_of_closed_disk
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_disk_lemma_one_ten_global
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_disk_lemma_one_ten_global_plane
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_disk_corollary_one_eighteen
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_disk_corollary_one_eighteen_of_plane
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_disk_corollary_one_eighteen_of_closed_disk
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_disk_corollary_one_eighteen_global
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_disk_corollary_one_eighteen_global_plane
#print axioms TwoAxisHelicoid.minimal_nonpos_curv_disk_cut_locus_free_of_classification
