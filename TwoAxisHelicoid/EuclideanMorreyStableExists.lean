import TwoAxisHelicoid.EuclideanMorreySmooth
import TwoAxisHelicoid.EuclideanMorreyRegularLocus
import TwoAxisHelicoid.EuclideanMorreyPatchStability

set_option autoImplicit false
namespace TwoAxisHelicoid
open Set Metric InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open scoped Topology Manifold ContDiff

/-- An embedded circle has distinct image points. -/
theorem smooth_embedded_loop_nonconstant
    {γ : freeLoop (EuclideanSpace ℝ (Fin 3))}
    (embedded : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γ) :
    ∃ a b, γ a ≠ γ b := by
  refine ⟨0,((1/2:ℝ):loopCircle),?_⟩
  intro equal
  have halfZero : ((1/2:ℝ):loopCircle)=0 := (embedded.embedding.injective equal).symm
  have impossible := (AddCircle.coe_eq_zero_iff_of_mem_Ico
    (by norm_num : (1/2:ℝ)∈Ico 0 1)).mp halfZero
  norm_num at impossible

/-- A smooth embedded Euclidean boundary loop supplies an actual ordinary
Morrey disk, its boundary-smooth extension, its nonempty regular locus,
locally finite branch set, and stability on that locus. The disk and its
extension are constructed, rather than included as hypotheses. This
theorem does not assert that the disk is embedded or lies in a prescribed
complement of another minimal surface. -/
theorem euclidean_smooth_loop_has_stable_spanning_disk
    (γ : freeLoop (EuclideanSpace ℝ (Fin 3)))
    (embedded : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γ) :
    ∃ (u : C(closedDisk,EuclideanSpace ℝ (Fin 3)))
      (U : ℂ → EuclideanSpace ℝ (Fin 3)),
      IsMorreyDisk (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) γ u ∧
      SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) u U ∧
      let X := surfaceCartesianEquiv ∘ U
      let Ω := {z∈ball (0:ℂ) 1 | Function.Injective (fderiv ℝ X z)}
      IsOpen Ω ∧ Ω.Nonempty ∧
      (∀ K : Set ℂ, IsCompact K → K⊆ball (0:ℂ) 1 →
        {z∈K | ¬Function.Injective (fderiv ℝ X z)}.Finite) ∧
      (∀ v : ℝ × ℝ → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
        tsupport (scalarComplexLift v)⊆Ω →
        0≤planarQuadraticEnergy (fun p => jacobiPotentialDensity X (planeComplex p)) v) ∧
      (∀ (L : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ) (C : ℝ),
        (∀ θ, L (γ θ)≤C) → ∀ z∈closedBall (0:ℂ) 1, L (U z)≤C) := by
  obtain ⟨u,U,hu,extension⟩ := euclidean_morrey_smooth_disk_exists γ embedded
  refine ⟨u,U,hu,extension,?_⟩
  intro X Ω
  obtain ⟨openΩ,nonempty,finiteBranches⟩ := euclidean_morrey_regular_locus hu extension
    (smooth_embedded_loop_nonconstant embedded)
  refine ⟨openΩ,nonempty,finiteBranches,?_,?_⟩
  · intro v smooth compact support
    exact euclidean_morrey_regular_patch_stable hu extension openΩ
      (fun _ h => h.1) (fun _ h => h.2) smooth compact support
  · intro L C boundary
    exact euclidean_morrey_halfspace hu extension L boundary

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.euclidean_smooth_loop_has_stable_spanning_disk
