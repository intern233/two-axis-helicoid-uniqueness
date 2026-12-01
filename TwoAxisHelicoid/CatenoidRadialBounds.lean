import TwoAxisHelicoid.CatenoidSpatialFoliation
import TwoAxisHelicoid.NullEuclideanMetric

namespace TwoAxisHelicoid
open Complex Matrix Set Metric Filter Topology
open scoped Topology

theorem physical_norm_catenoid_radius (P : Fin 3 → ℝ) :
    ‖coordinateToEuclidean P‖^2=catenoidSpatialRadius P^2+(P 2)^2 := by
  rw [catenoidSpatialRadius_squared,EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_succ,coordinateToEuclidean_apply]
  change (P 0)^2+((P 1)^2+((P 2)^2+0))=(P 0)^2+(P 1)^2+(P 2)^2
  ring

theorem catenoidLeafScale_le_physical_norm (P : Fin 3 → ℝ) :
    catenoidLeafScale P≤‖coordinateToEuclidean P‖ := by
  have radius : 0≤catenoidSpatialRadius P := norm_nonneg _
  have first : catenoidLeafScale P≤catenoidSpatialRadius P := by
    change catenoidSpatialRadius P/Real.cosh _≤catenoidSpatialRadius P
    apply (div_le_iff₀ (Real.cosh_pos _)).mpr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.one_le_cosh _) radius
  apply first.trans
  apply (sq_le_sq₀ radius (norm_nonneg _)).mp
  rw [physical_norm_catenoid_radius]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The physical thin slab outside an actual ball lies in the domain
of the constructed catenoid foliation. -/
theorem thin_slab_outside_ball_in_catenoid_cone {P : Fin 3 → ℝ} {r : ℝ}
    (positive : 0<r) (thin : |P 2|≤r/100) (outside : r≤‖coordinateToEuclidean P‖) :
    P∈CatenoidThinCone := by
  have squared : r^2≤catenoidSpatialRadius P^2+(P 2)^2 := by
    rw [←physical_norm_catenoid_radius]
    exact (sq_le_sq₀ positive.le (norm_nonneg _)).mpr outside
  have height : (P 2)^2≤r^2/10000 := by
    have bound := (sq_le_sq₀ (abs_nonneg (P 2)) (by positivity : 0≤r/100)).mpr thin
    nlinarith [sq_abs (P 2)]
  have radius : 0≤catenoidSpatialRadius P := norm_nonneg _
  have lower : r/2<catenoidSpatialRadius P := by
    by_contra bad
    have bound := (sq_le_sq₀ radius (by positivity : 0≤r/2)).mpr (le_of_not_gt bad)
    nlinarith [sq_pos_of_pos positive]
  constructor
  · linarith
  · linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thin_slab_outside_ball_in_catenoid_cone
