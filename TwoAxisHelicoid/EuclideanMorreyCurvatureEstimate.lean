import TwoAxisHelicoid.StableUniversalCurvatureEstimate
import TwoAxisHelicoid.EuclideanMorreyIntrinsicGeometry
import TwoAxisHelicoid.OpenSurfaceCoordinateAtlas

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Manifold Bundle MeasureTheory Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped Topology ContDiff Manifold TwoAxisHelicoid.PlateauOperators

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private local instance (N : TopologicalSpace.Opens ℂ) : LocallyCompactSpace N :=
  N.isOpen.locallyCompactSpace
private local instance (N : TopologicalSpace.Opens ℂ) : SigmaCompactSpace N := by infer_instance

variable {γ : freeLoop (EuclideanSpace ℝ (Fin 3))}
  {u : C(closedDisk,EuclideanSpace ℝ (Fin 3))} {U : ℂ → EuclideanSpace ℝ (Fin 3)}

/-- A universal pointwise intrinsic curvature estimate for the actual
regular part of the ordinary Morrey disk. Minimality, Gaussian curvature,
the induced metric and Jacobi stability are proved from the disk. Neither
embeddedness of the disk nor a global normal field is a premise.

The compact ball lies in the regular open part, so this statement makes
no assertion across a branch point or across the disk boundary. -/
theorem euclidean_morrey_regular_intrinsic_curvature_estimate
    (embedded : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γ)
    (hu : IsMorreyDisk (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) γ u)
    (extension : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) u U)
    (N : TopologicalSpace.Opens ℂ) [PreconnectedSpace N]
    (inside : (N : Set ℂ)⊆Metric.ball (0:ℂ) 1)
    (regular : ∀ z∈N,Injective (fderiv ℝ (surfaceCartesianEquiv ∘ U) z))
    (q : N) {R : ℝ} (positive : 0<R)
    (compact : IsCompact {p : N |
      riemannianEDistOf (euclideanMorreyRegularMetric hu extension N inside regular) q p≤ENNReal.ofReal (2*R)}) :
    R*surfaceCurvatureScale (fun p : N => surfaceCartesianEquiv (U p)) q≤
      universalStableCurvatureConstant := by
  let g := euclideanMorreyRegularMetric hu extension N inside regular
  let Y : N → Fin 3 → ℝ := fun p => surfaceCartesianEquiv (U p)
  have smoothU := (euclidean_morrey_regular_restriction hu extension N inside regular).1
  have smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y :=
    surfaceCartesianEquiv.contDiff.contMDiff.comp smoothU
  have actual : coordinateToEuclidean ∘ Y=(fun p : N => U p) := by
    funext p
    exact surfaceEuclidean_toCartesian (U p)
  have isometric (p : N) (v w : TangentSpace 𝓘(ℝ,ℂ) p) :
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w := by
    rw [actual]
    rfl
  have harmonic (z : ℂ) (hz : z∈N) : HarmonicAt (surfaceCartesianEquiv ∘ U) z :=
    (euclidean_morrey_extension_harmonic hu extension (inside hz)).comp_CLM
      surfaceCartesianEquiv.toContinuousLinearMap
  have smoothX (z : ℂ) (hz : z∈N) : ContDiffAt ℝ ∞ (surfaceCartesianEquiv ∘ U) z :=
    (analyticAt_pi_iff.mpr (fun j => _root_.HarmonicAt.analyticAt
      ((euclidean_morrey_extension_coordinate_data hu extension (inside hz)).1 j))).contDiffAt
  have reg := open_surface_regular_atlas N smoothX regular
  have mean (z : ℂ) (hz : z∈N) : coordinateMeanCurvature (surfaceCartesianEquiv ∘ U) z=0 := by
    have conformal := (euclidean_morrey_extension_coordinate_data hu extension (inside hz)).2
    have differentiable := (smoothX z hz).differentiableAt (by simp)
    obtain ⟨equal,orthogonal⟩ := (conformalCoordinateDerivatives_iff_dot differentiable).mp conformal
    exact conformal_harmonic_coordinate_mean_curvature_zero (harmonic z hz) rfl equal.symm orthogonal
  have minimal := open_surface_minimal_atlas N mean
  have curvature := euclidean_morrey_intrinsic_curvature hu extension N inside regular
  have stable (f : N → ℝ) (sf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f) (cf : HasCompactSupport f) :
      0 ≤ intrinsicJacobiEnergy g (fun p => -2*surfaceGaussianCurvature g p) f := by
    have potential : (fun p => -2*surfaceGaussianCurvature g p)=
        euclideanSecondFormNormSq g (fun p : N => U p) := funext (fun p => (curvature.1 p).symm)
    rw [potential]
    exact euclidean_morrey_intrinsic_stability embedded hu extension N inside regular sf cf
  exact stable_immersed_universal_curvature_estimate g smooth isometric reg minimal
    curvature.2 stable q R positive compact

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.euclidean_morrey_regular_intrinsic_curvature_estimate
