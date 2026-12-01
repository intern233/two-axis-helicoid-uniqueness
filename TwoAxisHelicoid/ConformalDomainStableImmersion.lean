import TwoAxisHelicoid.ConformalDomainIntrinsicStability
import TwoAxisHelicoid.WeightedStableCurvatureEstimate

/-!
The regular part of a Morrey disk of the conformal domain metric lying in
`{δ = 1}` as an actual stable minimal immersion, in exactly the form used
by the intrinsic stable estimates: an isometric smooth immersion with
regular minimal charts, nonpositive curvature, and intrinsic Jacobi
stability with the Gaussian potential. As an application, the weighted
universal curvature estimate holds on its compact regular intrinsic balls.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Manifold Bundle MeasureTheory Topology InnerProductSpace Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Topology ContDiff Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private local instance (N : TopologicalSpace.Opens ℂ) : LocallyCompactSpace N :=
  N.isOpen.locallyCompactSpace
private local instance (N : TopologicalSpace.Opens ℂ) : SigmaCompactSpace N := by infer_instance

variable {δ : EuclideanSpace ℝ (Fin 3) → ℝ}
  (hδ : ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ,ℝ) ∞ δ)
  (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (hU : ∀ x,x∈U ↔ 0<δ x)

/-- Every open regular part of a Morrey disk of the conformal domain metric
lying in the flat level `{δ = 1}` is an actual stable minimal immersion:
all hypotheses of the intrinsic stable curvature and thin-slab estimates
are supplied. -/
theorem canonical_domain_regular_stable_immersion
    (flat : ∃ C ρ : ℝ,0<ρ ∧ ∀ x : EuclideanSpace ℝ (Fin 3),δ x=1 →
      ∀ w : EuclideanSpace ℝ (Fin 3),‖w‖≤ρ → 1-C*‖w‖^4≤δ (x+w))
    {γU : freeLoop U} {q : C(closedDisk,U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q)
    (core : ∀ z∈closedBall (0:ℂ) 1,δ (Q z)=1)
    (harmonic : ∀ z∈ball (0:ℂ) 1,HarmonicAt (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z)
    (N : TopologicalSpace.Opens ℂ) (inside : (N : Set ℂ)⊆ball (0:ℂ) 1)
    (regular : ∀ z∈N,Function.Injective
      (fderiv ℝ (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z)) :
    let g := canonicalDomainRegularMetric hQ N inside regular
    let Y : N → Fin 3 → ℝ := fun x => surfaceCartesianEquiv (Q x : EuclideanSpace ℝ (Fin 3))
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y ∧
    (∀ (p : N) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=
        g.inner p v w) ∧
    (∀ p,RegularImmersionChart Y (chartAt ℂ p)) ∧
    (∀ p,coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=0) ∧
    (∀ (p : N) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      g.inner p (riemannOp (LeviCivita g) p v w w) v≤0) ∧
    ∀ φ : N → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ φ → HasCompactSupport φ →
      0 ≤ intrinsicJacobiEnergy g (fun p => -2*surfaceGaussianCurvature g p) φ := by
  intro g Y
  have smoothU : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞
      (fun x : N => (Q x : EuclideanSpace ℝ (Fin 3))) :=
    euclidean_chart_restriction_smooth N _ (canonical_domain_extension_smoothOn hQ N inside)
  have smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y :=
    surfaceCartesianEquiv.contDiff.contMDiff.comp smoothU
  have actual : coordinateToEuclidean ∘ Y=(fun x : N => (Q x : EuclideanSpace ℝ (Fin 3))) := by
    funext x
    exact surfaceEuclidean_toCartesian _
  have isometric (x : N) (v w : TangentSpace 𝓘(ℝ,ℂ) x) :
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x w)=
        g.inner x v w := by
    rw [actual]
    rfl
  have harmonicX (z : ℂ) (hz : z∈N) :
      HarmonicAt (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z :=
    (harmonic z (inside hz)).comp_CLM surfaceCartesianEquiv.toContinuousLinearMap
  have coordinate (z : ℂ) (hz : z∈N) :=
    euclidean_coordinate_data_of_harmonic_conformal (harmonic z (inside hz))
      (canonical_domain_morrey_bridge hδ U hU hq hQ (inside hz)).2.1
  have smoothX (z : ℂ) (hz : z∈N) :
      ContDiffAt ℝ ∞ (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z :=
    (analyticAt_pi_iff.mpr (fun j => _root_.HarmonicAt.analyticAt
      ((coordinate z hz).1 j))).contDiffAt
  have mean (z : ℂ) (hz : z∈N) :
      coordinateMeanCurvature (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z=
        0 := by
    have differentiable := (smoothX z hz).differentiableAt (by simp)
    obtain ⟨equal,orthogonal⟩ :=
      (conformalCoordinateDerivatives_iff_dot differentiable).mp (coordinate z hz).2
    exact conformal_harmonic_coordinate_mean_curvature_zero (harmonicX z hz) rfl equal.symm
      orthogonal
  have reg := open_surface_regular_atlas N smoothX regular
  have minimal := open_surface_minimal_atlas N mean
  have intrinsic := canonical_domain_regular_intrinsic_stability hδ U hU flat hq hQ core harmonic
    N inside regular
  exact ⟨smooth,isometric,reg,minimal,intrinsic.2.1,intrinsic.2.2⟩

/-- The weighted universal intrinsic curvature estimate on compact
intrinsic balls of a connected open regular part of the barrier disk
(with weight `c = 1`). -/
theorem canonical_domain_regular_weighted_curvature_estimate
    (flat : ∃ C ρ : ℝ,0<ρ ∧ ∀ x : EuclideanSpace ℝ (Fin 3),δ x=1 →
      ∀ w : EuclideanSpace ℝ (Fin 3),‖w‖≤ρ → 1-C*‖w‖^4≤δ (x+w))
    {γU : freeLoop U} {q : C(closedDisk,U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q)
    (core : ∀ z∈closedBall (0:ℂ) 1,δ (Q z)=1)
    (harmonic : ∀ z∈ball (0:ℂ) 1,HarmonicAt (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z)
    (N : TopologicalSpace.Opens ℂ) [PreconnectedSpace N] (inside : (N : Set ℂ)⊆ball (0:ℂ) 1)
    (regular : ∀ z∈N,Function.Injective
      (fderiv ℝ (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z))
    (p : N) {R : ℝ} (positive : 0<R)
    (compact : IsCompact {x : N |
      riemannianEDistOf (canonicalDomainRegularMetric hQ N inside regular) p x≤
        ENNReal.ofReal (2*R)}) :
    R*surfaceCurvatureScale (fun x : N => surfaceCartesianEquiv (Q x : EuclideanSpace ℝ (Fin 3))) p≤
      universalWeightedStableCurvatureConstant := by
  obtain ⟨smooth,isometric,reg,minimal,nonpositive,stable⟩ :=
    canonical_domain_regular_stable_immersion hδ U hU flat hq hQ core harmonic N inside regular
  apply weighted_stable_immersed_universal_curvature_estimate _ smooth isometric reg minimal
    nonpositive 1 (by norm_num) _ p R positive compact
  intro f smoothf compactf
  simpa only [mul_one] using stable f smoothf compactf

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.canonical_domain_regular_stable_immersion
#print axioms TwoAxisHelicoid.canonical_domain_regular_weighted_curvature_estimate
