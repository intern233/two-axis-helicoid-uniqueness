import TwoAxisHelicoid.PaperNormalAxisFixedPoint
import TwoAxisHelicoid.PaperCenteredEndDisks
import TwoAxisHelicoid.PuncturedMinimalUnitNormal
import TwoAxisHelicoid.FlatMinimalSurfacePlane

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Matrix
open scoped Topology ContDiff RealInnerProductSpace

/-- A raw two-axis paper surface has genuinely nonzero actual
curvature somewhere. The obstruction to being a plane is derived from
the actual additional normal-axis intersection, which in turn came
from the topology of the two real reflections. -/
theorem paper_two_axis_has_positive_curvature (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t,0,0] : Fin 3 → ℝ)∈range s.position)
    (vertical : ∀ t : ℝ, (![0,0,t] : Fin 3 → ℝ)∈range s.position) :
    ∃ p : s.carrier, 0<surfaceCurvatureScale s.position p := by
  classical
  let : ConnectedSpace s.carrier :=
    s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  by_contra no
  have zero (p : s.carrier) : surfaceCurvatureScale s.position p=0 :=
    le_antisymm (le_of_not_gt fun h => no ⟨p,h⟩) (surfaceCurvatureScale_nonnegative _ _)
  obtain ⟨N,continuous,unit,perpendicular⟩ := punctured_minimal_immersion_continuous_unit_normal
    s.topologicalType s.smooth s.immersion s.minimal
  obtain ⟨o,origin⟩ := horizontal 0
  obtain ⟨p,px⟩ := horizontal 1
  obtain ⟨q,qz⟩ := vertical 1
  obtain ⟨t,tnonzero,y,ynormal⟩ := paper_normal_axis_nonzero_intersection s horizontal vertical
  obtain ⟨_,plane⟩ := minimal_zero_curvature_affine_plane s.closedEmbedding.isEmbedding
    s.regular_charts s.minimal continuous unit perpendicular zero o
  let n := surfaceCartesianEquiv (N o)
  have inner_formula (w : Fin 3 → ℝ) : ⟪N o,coordinateToEuclidean w⟫=n ⬝ᵥ w := by
    rw [show N o=coordinateToEuclidean n from (surfaceEuclidean_toCartesian (N o)).symm]
    rw [coordinateToEuclidean_apply,coordinateToEuclidean_apply,
      EuclideanSpace.inner_toLp_toLp,star_trivial,dotProduct_comm]
  have hx := plane p
  have hz := plane q
  have hy := plane y
  rw [px,origin,inner_formula,inner_formula] at hx
  rw [qz,origin,inner_formula,inner_formula] at hz
  rw [ynormal,origin,inner_formula,inner_formula] at hy
  norm_num [dotProduct,Fin.sum_univ_three] at hx hz hy
  have ny : n 1=0 := hy.resolve_right tnonzero
  have nzero : n=0 := by
    ext j
    fin_cases j <;> simp [hx,ny,hz]
  have normzero : N o=0 := by
    apply surfaceCartesianEquiv.injective
    simpa only [map_zero] using nzero
  have one := unit o
  simp only [normzero,norm_zero] at one
  norm_num at one

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_two_axis_has_positive_curvature
