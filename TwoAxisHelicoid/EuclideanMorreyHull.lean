import TwoAxisHelicoid.EuclideanMorreyCoordinateData
import TwoAxisHelicoid.HarmonicStrictDiskHull

set_option autoImplicit false
namespace TwoAxisHelicoid
open Set Metric Filter InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open scoped Topology Manifold ContDiff

/-- A continuous weakly monotone circle phase of either signed degree
one is onto; this is derived from its lift, not assumed of a Plateau trace. -/
theorem weak_circle_phase_surjective {σ : C(loopCircle,loopCircle)}
    (phase : IsWeaklyMonotoneOnce σ) : Function.Surjective σ := by
  obtain ⟨ψ,continuousψ,lift,sign⟩ := phase
  intro θ
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective θ
  rcases sign with ⟨monotone,period⟩ | ⟨antitone,period⟩
  · let f : CircleDeg1Lift := ⟨⟨ψ,monotone⟩,period⟩
    have onto : Function.Surjective f := f.continuous_iff_surjective.mp continuousψ
    obtain ⟨t,ht⟩ := onto a
    exact ⟨(t:loopCircle),(lift t).symm.trans
      (congrArg (fun x : ℝ => (x:loopCircle)) ht)⟩
  · let f : CircleDeg1Lift := ⟨⟨fun t => -ψ t,antitone.neg⟩,by
      intro t
      change -ψ (t+1)= -ψ t+1
      rw [period]
      ring⟩
    have onto : Function.Surjective f := f.continuous_iff_surjective.mp continuousψ.neg
    obtain ⟨t,ht⟩ := onto (-a)
    have equal : ψ t=a := neg_injective ht
    exact ⟨(t:loopCircle),(lift t).symm.trans
      (congrArg (fun x : ℝ => (x:loopCircle)) equal)⟩

/-- Every actual boundary point of a smooth extension lies on the
prescribed boundary loop, including collapsed phase intervals. -/
theorem morrey_extension_boundary_image
    {γ : freeLoop (EuclideanSpace ℝ (Fin 3))}
    {u : C(closedDisk,EuclideanSpace ℝ (Fin 3))}
    (hu : IsMorreyDisk (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) γ u)
    {U : ℂ → EuclideanSpace ℝ (Fin 3)}
    (extension : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) u U)
    {z : ℂ} (boundary : z∈sphere (0:ℂ) 1) : U z∈range γ := by
  let ξ : Circle := ⟨z,boundary⟩
  obtain ⟨θ,hθ⟩ := (AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero).surjective ξ
  have boundaryParameter : (diskBoundary θ:ℂ)=z := by
    have equal := congrArg (fun q : Circle => (q:ℂ)) hθ
    simpa only [AddCircle.homeomorphCircle_apply] using! equal
  obtain ⟨σ,_,trace⟩ := hu.trace
  refine ⟨σ θ,?_⟩
  have value : u (diskBoundary θ)=γ (σ θ) := congrArg (fun F : freeLoop _ => F θ) trace
  rw [←boundaryParameter]
  exact (extension.1 (diskBoundary θ)).trans value |>.symm

theorem morrey_extension_continuous_closedDisk
    {u : C(closedDisk,EuclideanSpace ℝ (Fin 3))} {U : ℂ → EuclideanSpace ℝ (Fin 3)}
    (extension : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) u U) :
    ContinuousOn U (closedBall (0:ℂ) 1) := by
  obtain ⟨_,N,_,inside,smooth⟩ := extension
  exact smooth.continuousOn.mono inside

/-- The actual ordinary Morrey disk preserves every halfspace containing
its boundary loop. No embeddedness is used or asserted here. -/
theorem euclidean_morrey_halfspace
    {γ : freeLoop (EuclideanSpace ℝ (Fin 3))}
    {u : C(closedDisk,EuclideanSpace ℝ (Fin 3))}
    (hu : IsMorreyDisk (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) γ u)
    {U : ℂ → EuclideanSpace ℝ (Fin 3)}
    (extension : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) u U)
    (L : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ) {C : ℝ}
    (boundary : ∀ θ, L (γ θ) ≤ C) : ∀ z∈closedBall (0:ℂ) 1, L (U z) ≤ C := by
  apply harmonic_closed_disk_linear_bound zero_lt_one
    (morrey_extension_continuous_closedDisk extension)
    (fun z hz => euclidean_morrey_extension_harmonic hu extension hz) L
  intro z hz
  obtain ⟨θ,equal⟩ := morrey_extension_boundary_image hu extension hz
  rw [←equal]
  exact boundary θ

/-- The actual ordinary Morrey disk remains in any affine slab
containing the prescribed boundary loop. -/
theorem euclidean_morrey_slab
    {γ : freeLoop (EuclideanSpace ℝ (Fin 3))}
    {u : C(closedDisk,EuclideanSpace ℝ (Fin 3))}
    (hu : IsMorreyDisk (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) γ u)
    {U : ℂ → EuclideanSpace ℝ (Fin 3)}
    (extension : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) u U)
    (L : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ) {c δ : ℝ}
    (boundary : ∀ θ, |L (γ θ)-c| ≤ δ) :
    ∀ z∈closedBall (0:ℂ) 1, |L (U z)-c| ≤ δ := by
  apply harmonic_closed_disk_slab_bound zero_lt_one
    (morrey_extension_continuous_closedDisk extension)
    (fun z hz => euclidean_morrey_extension_harmonic hu extension hz) L
  intro z hz
  obtain ⟨θ,equal⟩ := morrey_extension_boundary_image hu extension hz
  rw [←equal]
  exact boundary θ

/-- A nonconstant prescribed loop has a nonconstant actual disk trace.
The conclusion is proved even though the trace phase need not be injective. -/
theorem morrey_extension_nonconstant_boundary
    {γ : freeLoop (EuclideanSpace ℝ (Fin 3))}
    {u : C(closedDisk,EuclideanSpace ℝ (Fin 3))}
    (hu : IsMorreyDisk (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) γ u)
    {U : ℂ → EuclideanSpace ℝ (Fin 3)}
    (extension : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) u U)
    (nonconstant : ∃ a b, γ a≠γ b) :
    ∃ x∈sphere (0:ℂ) 1, ∃ y∈sphere (0:ℂ) 1, U x≠U y := by
  obtain ⟨a,b,different⟩ := nonconstant
  obtain ⟨σ,phase,trace⟩ := hu.trace
  obtain ⟨α,hα⟩ := weak_circle_phase_surjective phase a
  obtain ⟨β,hβ⟩ := weak_circle_phase_surjective phase b
  have value (θ : loopCircle) : U (diskBoundary θ)=γ (σ θ) :=
    (extension.1 (diskBoundary θ)).trans (congrArg (fun F : freeLoop _ => F θ) trace)
  refine ⟨diskBoundary α,?_,diskBoundary β,?_,?_⟩
  · exact mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _)
  · exact mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _)
  · rw [value,value,hα,hβ]
    exact different

/-- The interior of the actual ordinary disk stays strictly inside a
bounding sphere. This is sphere confinement, not avoidance of an
arbitrary minimal surface. -/
theorem euclidean_morrey_strict_ball
    {γ : freeLoop (EuclideanSpace ℝ (Fin 3))}
    {u : C(closedDisk,EuclideanSpace ℝ (Fin 3))}
    (hu : IsMorreyDisk (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) γ u)
    {U : ℂ → EuclideanSpace ℝ (Fin 3)}
    (extension : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) u U)
    (nonconstant : ∃ a b, γ a≠γ b) (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ}
    (nonnegative : 0≤R) (boundary : ∀ θ, dist (γ θ) c≤R) :
    ∀ z∈ball (0:ℂ) 1, dist (U z) c<R := by
  apply harmonic_closed_disk_strict_ball_bound zero_lt_one nonnegative
    (morrey_extension_continuous_closedDisk extension)
    (fun z hz => euclidean_morrey_extension_harmonic hu extension hz) c
    ?_ (morrey_extension_nonconstant_boundary hu extension nonconstant)
  intro z hz
  obtain ⟨θ,equal⟩ := morrey_extension_boundary_image hu extension hz
  rw [←equal]
  exact boundary θ

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.euclidean_morrey_halfspace
#print axioms TwoAxisHelicoid.euclidean_morrey_slab
#print axioms TwoAxisHelicoid.euclidean_morrey_strict_ball
