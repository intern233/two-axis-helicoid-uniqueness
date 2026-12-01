import TwoAxisHelicoid.EuclideanMorreyHull
import TwoAxisHelicoid.HarmonicRegularLocus

set_option autoImplicit false
namespace TwoAxisHelicoid
open Set Metric InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open scoped Topology Manifold ContDiff

/-- The actual parameterized Morrey disk has nonconstant interior
coordinates. This follows from its prescribed nonconstant boundary,
without assuming an immersion. -/
theorem euclidean_morrey_coordinates_nonconstant
    {γ : freeLoop (EuclideanSpace ℝ (Fin 3))}
    {u : C(closedDisk,EuclideanSpace ℝ (Fin 3))}
    (hu : IsMorreyDisk (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) γ u)
    {U : ℂ → EuclideanSpace ℝ (Fin 3)}
    (extension : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) u U)
    (nonconstant : ∃ a b, γ a≠γ b) :
    ∃ x∈ball (0:ℂ) 1, ∃ y∈ball (0:ℂ) 1,
      surfaceCartesianEquiv (U x)≠surfaceCartesianEquiv (U y) := by
  by_contra missing
  have equal : ∀ x∈ball (0:ℂ) 1, ∀ y∈ball (0:ℂ) 1,
      surfaceCartesianEquiv (U x)=surfaceCartesianEquiv (U y) := by
    simpa only [not_exists,not_and,not_not] using missing
  have constant : EqOn U (fun _ => U 0) (ball (0:ℂ) 1) := by
    intro x hx
    exact surfaceCartesianEquiv.injective (equal x hx 0 (mem_ball_self zero_lt_one))
  have onBoundary := constant.of_subset_closure
    (morrey_extension_continuous_closedDisk extension) continuousOn_const ball_subset_closedBall
    (by rw [closure_ball (0:ℂ) one_ne_zero])
  obtain ⟨x,hx,y,hy,different⟩ := morrey_extension_nonconstant_boundary hu extension nonconstant
  exact different ((onBoundary (sphere_subset_closedBall hx)).trans
    (onBoundary (sphere_subset_closedBall hy)).symm)

/-- The actual Euclidean Morrey disk has a nonempty open regular locus,
and only finitely many branch points in any compact interior region. -/
theorem euclidean_morrey_regular_locus
    {γ : freeLoop (EuclideanSpace ℝ (Fin 3))}
    {u : C(closedDisk,EuclideanSpace ℝ (Fin 3))}
    (hu : IsMorreyDisk (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) γ u)
    {U : ℂ → EuclideanSpace ℝ (Fin 3)}
    (extension : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) u U)
    (nonconstant : ∃ a b, γ a≠γ b) :
    let X := surfaceCartesianEquiv ∘ U
    IsOpen {z∈ball (0:ℂ) 1 | Function.Injective (fderiv ℝ X z)} ∧
    {z∈ball (0:ℂ) 1 | Function.Injective (fderiv ℝ X z)}.Nonempty ∧
    ∀ K : Set ℂ, IsCompact K → K⊆ball (0:ℂ) 1 →
      {z∈K | ¬Function.Injective (fderiv ℝ X z)}.Finite := by
  intro X
  have harmonic (z : ℂ) (hz : z∈ball (0:ℂ) 1) :
      ∀ j, HarmonicAt (fun w => X w j) z :=
    (euclidean_morrey_extension_coordinate_data hu extension hz).1
  have conformal (z : ℂ) (hz : z∈ball (0:ℂ) 1) : ConformalCoordinateDerivatives X z :=
    (euclidean_morrey_extension_coordinate_data hu extension hz).2
  have varied := euclidean_morrey_coordinates_nonconstant hu extension nonconstant
  have connected : IsConnected (ball (0:ℂ) 1) :=
    ⟨⟨0,mem_ball_self zero_lt_one⟩,(convex_ball (0:ℂ) 1).isPreconnected⟩
  have openNonempty := harmonic_conformal_regular_locus_open_nonempty isOpen_ball
    connected.isPreconnected harmonic conformal varied
  exact ⟨openNonempty.1,openNonempty.2,fun K compact inside =>
    harmonic_conformal_finite_branch_points isOpen_ball connected harmonic conformal varied
      compact inside⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.euclidean_morrey_regular_locus
