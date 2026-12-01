import TwoAxisHelicoid.EuclideanMorreyIntrinsicStability
import TwoAxisHelicoid.EuclideanMorreyStableExists

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Manifold Bundle InnerProductSpace MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Topology ContDiff Manifold BigOperators

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private local instance (N : TopologicalSpace.Opens ℂ) : LocallyCompactSpace N :=
  N.isOpen.locallyCompactSpace
private local instance (N : TopologicalSpace.Opens ℂ) : SigmaCompactSpace N := by infer_instance

variable {γ : freeLoop (EuclideanSpace ℝ (Fin 3))}
  {u : C(closedDisk,EuclideanSpace ℝ (Fin 3))} {U : ℂ → EuclideanSpace ℝ (Fin 3)}

/-- The actual Morrey disk has nonpositive induced curvature and its
second fundamental form supplies exactly the intrinsic Jacobi potential. -/
theorem euclidean_morrey_intrinsic_curvature
    (hu : IsMorreyDisk (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) γ u)
    (extension : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) u U)
    (N : TopologicalSpace.Opens ℂ) (inside : (N : Set ℂ)⊆Metric.ball (0:ℂ) 1)
    (regular : ∀ z∈N,Function.Injective (fderiv ℝ (surfaceCartesianEquiv ∘ U) z)) :
    let g := euclideanMorreyRegularMetric hu extension N inside regular
    (∀ q : N,euclideanSecondFormNormSq g (fun p : N => U p) q=
      -2*surfaceGaussianCurvature g q) ∧
    (∀ (q : N) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      g.inner q (riemannOp (LeviCivita g) q v w w) v≤0) := by
  intro g
  have smooth := (euclidean_morrey_regular_restriction hu extension N inside regular).1
  have isometric (q : N) (v w : TangentSpace 𝓘(ℝ,ℂ) q) :
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) (fun p : N => U p) q v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) (fun p : N => U p) q w)=g.inner q v w := rfl
  have mean := euclidean_morrey_intrinsic_zero_mean hu extension N inside regular
  refine ⟨fun q => euclidean_minimal_secondForm_potential g smooth isometric q (mean q),?_⟩
  intro q v w
  rw [g.symm,←rm04_eq_inner_riem]
  exact euclidean_zero_mean_nonpositive_curvature g smooth isometric q (normalFrame g q)
    (mean q) v w

/-- Every smooth embedded Euclidean loop supplies an actual ordinary
Morrey disk with a nonempty regular part and genuine intrinsic stability
for its own metric and curvature. Embeddedness of the disk and avoidance
of another surface are not asserted here. -/
theorem euclidean_loop_has_intrinsically_stable_disk
    (γ : freeLoop (EuclideanSpace ℝ (Fin 3)))
    (embedded : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γ) :
    ∃ (u : C(closedDisk,EuclideanSpace ℝ (Fin 3))) (U : ℂ → EuclideanSpace ℝ (Fin 3))
      (hu : IsMorreyDisk (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) γ u)
      (extension : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) u U)
      (N : TopologicalSpace.Opens ℂ)
      (inside : (N : Set ℂ)⊆Metric.ball (0:ℂ) 1)
      (regular : ∀ z∈N,Function.Injective (fderiv ℝ (surfaceCartesianEquiv ∘ U) z)),
      Nonempty N ∧
      let g := euclideanMorreyRegularMetric hu extension N inside regular
      (∀ q : N,euclideanSecondFormNormSq g (fun p : N => U p) q=
        -2*surfaceGaussianCurvature g q) ∧
      (∀ (q : N) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
        g.inner q (riemannOp (LeviCivita g) q v w w) v≤0) ∧
      ∀ φ : N → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ φ → HasCompactSupport φ →
        0 ≤ intrinsicJacobiEnergy g (euclideanSecondFormNormSq g (fun q : N => U q)) φ := by
  obtain ⟨u,U,hu,extension⟩ := euclidean_morrey_smooth_disk_exists γ embedded
  obtain ⟨openΩ,nonempty,_⟩ := euclidean_morrey_regular_locus hu extension
    (smooth_embedded_loop_nonconstant embedded)
  let N : TopologicalSpace.Opens ℂ :=
    ⟨{z∈Metric.ball (0:ℂ) 1 | Function.Injective (fderiv ℝ (surfaceCartesianEquiv ∘ U) z)},openΩ⟩
  have inside : (N : Set ℂ)⊆Metric.ball (0:ℂ) 1 := fun _ h => h.1
  have regular : ∀ z∈N,Function.Injective (fderiv ℝ (surfaceCartesianEquiv ∘ U) z) := fun _ h => h.2
  refine ⟨u,U,hu,extension,N,inside,regular,?_,?_⟩
  · obtain ⟨z,hz⟩ := nonempty
    exact ⟨⟨z,hz⟩⟩
  · have curvature := euclidean_morrey_intrinsic_curvature hu extension N inside regular
    exact ⟨curvature.1,curvature.2,fun _ smooth compact =>
      euclidean_morrey_intrinsic_stability embedded hu extension N inside regular smooth compact⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.euclidean_loop_has_intrinsically_stable_disk
