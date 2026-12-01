import TwoAxisHelicoid.HorizontalProjectionNormBounds
import TwoAxisHelicoid.CompactSlabUnboundedRegion

namespace TwoAxisHelicoid
open Complex Set Metric Topology Matrix
open scoped Topology RealInnerProductSpace

/-- The second center after placing the first center at the origin
and the common horizontal axis along the first coordinate. -/
noncomputable def horizontalBridgeCenter (B : ℝ) : Fin 3 → ℝ := ![5*B/2,0,0]

/-- A transverse ray starting at the actual two-sphere intersection
point. Its third coordinate is constant, so the comparison centers
remain in the same horizontal plane. -/
def transverseBridgeRay (P : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  ![P 0,(1+t)*P 1,P 2]

theorem bridge_cartesian_norm_sq (P : Fin 3 → ℝ) :
    ‖coordinateToEuclidean P‖^2=(P 0)^2+(P 1)^2+(P 2)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_succ,coordinateToEuclidean_apply]
  change (P 0)^2+((P 1)^2+((P 2)^2+0))=_
  ring

theorem bridge_coordinate_abs_le_norm (P : Fin 3 → ℝ) (j : Fin 3) :
    |P j|≤‖coordinateToEuclidean P‖ := by
  simpa only [coordinateToEuclidean_apply,Real.norm_eq_abs] using
    PiLp.norm_apply_le (coordinateToEuclidean P) j

theorem bridge_coordinate_dist_le (P Q : Fin 3 → ℝ) (j : Fin 3) :
    |P j-Q j|≤dist (coordinateToEuclidean P) (coordinateToEuclidean Q) := by
  rw [dist_eq_norm,←map_sub]
  exact bridge_coordinate_abs_le_norm (P-Q) j

theorem transverseBridgeRay_zero (P : Fin 3 → ℝ) : transverseBridgeRay P 0=P := by
  ext j
  fin_cases j <;> simp [transverseBridgeRay]

theorem transverseBridgeRay_continuous (P : Fin 3 → ℝ) :
    Continuous (transverseBridgeRay P) := by
  apply continuous_pi
  intro j
  fin_cases j
  · exact continuous_const
  · exact (continuous_const.add continuous_id).mul continuous_const
  · exact continuous_const

/-- The two actual sphere equations determine the axial coordinate
and force a definite transverse displacement in a thin slab. -/
theorem two_sphere_bridge_coordinates {P : Fin 3 → ℝ} {r B : ℝ}
    (positive : 0<r) (gap : 16*r<B)
    (thin : |P 2|≤r/200)
    (first : ‖coordinateToEuclidean P‖=B)
    (second : ‖coordinateToEuclidean (P-horizontalBridgeCenter B)‖=2*B) :
    P 0=13*B/20 ∧ 3*B/4 < |P 1| := by
  have bp : 0<B := by linarith
  have firstSq := bridge_cartesian_norm_sq P
  have secondSq := bridge_cartesian_norm_sq (P-horizontalBridgeCenter B)
  rw [first] at firstSq
  rw [second] at secondSq
  change (2*B)^2=(P 0-5*B/2)^2+(P 1-0)^2+(P 2-0)^2 at secondSq
  have factor : B*(P 0-13*B/20)=0 := by nlinarith
  have axial : P 0=13*B/20 := sub_eq_zero.mp
    ((mul_eq_zero.mp factor).resolve_left bp.ne')
  have height : |P 2|≤B/100 := by linarith
  have heightSq : (P 2)^2≤B^2/10000 := by
    have h := (sq_le_sq₀ (abs_nonneg (P 2)) (by positivity : 0≤B/100)).mpr height
    nlinarith [sq_abs (P 2)]
  refine ⟨axial,?_⟩
  by_contra small
  have lateral : |P 1|≤3*B/4 := le_of_not_gt small
  have lateralSq : (P 1)^2≤9*B^2/16 := by
    have h := (sq_le_sq₀ (abs_nonneg (P 1)) (by positivity : 0≤3*B/4)).mpr lateral
    nlinarith [sq_abs (P 1)]
  rw [axial] at firstSq
  nlinarith [sq_pos_of_pos bp]

theorem transverseBridgeRay_abs_transverse (P : Fin 3 → ℝ) {t : ℝ} (nonnegative : 0≤t) :
    |P 1|≤|(transverseBridgeRay P t) 1| := by
  change |P 1|≤|(1+t)*P 1|
  rw [abs_mul,abs_of_nonneg (by linarith : 0≤1+t)]
  nlinarith [abs_nonneg (P 1)]

/-- The transverse ray moves away from the second center, for the
actual physical Euclidean distance. -/
theorem transverseBridgeRay_second_distance {P : Fin 3 → ℝ} {B t : ℝ}
    (positive : 0<B) (nonnegative : 0≤t)
    (second : ‖coordinateToEuclidean (P-horizontalBridgeCenter B)‖=2*B) :
    2*B≤‖coordinateToEuclidean (transverseBridgeRay P t-horizontalBridgeCenter B)‖ := by
  have initial := bridge_cartesian_norm_sq (P-horizontalBridgeCenter B)
  rw [second] at initial
  have ray := bridge_cartesian_norm_sq (transverseBridgeRay P t-horizontalBridgeCenter B)
  have coordinate := transverseBridgeRay_abs_transverse P nonnegative
  have square : (P 1)^2≤((transverseBridgeRay P t) 1)^2 := by
    have h := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr coordinate
    simpa only [sq_abs] using h
  apply (sq_le_sq₀ (by positivity : 0≤2*B) (norm_nonneg _)).mp
  change (2*B)^2=(P 0-5*B/2)^2+(P 1-0)^2+(P 2-0)^2 at initial
  change ‖coordinateToEuclidean (transverseBridgeRay P t-horizontalBridgeCenter B)‖^2=
    (P 0-5*B/2)^2+((1+t)*P 1-0)^2+(P 2-0)^2 at ray
  change (P 1)^2≤((1+t)*P 1)^2 at square
  nlinarith

/-- The actual horizontal ray is connected and unbounded. Both
facts are proved from its explicit coordinate expression. -/
theorem transverseBridgeRay_connected_unbounded {P : Fin 3 → ℝ} (nonzero : P 1≠0) :
    IsPreconnected ((coordinateToEuclidean ∘ transverseBridgeRay P) '' Ici (0:ℝ)) ∧
      ¬Bornology.IsBounded ((coordinateToEuclidean ∘ transverseBridgeRay P) '' Ici (0:ℝ)) := by
  have continuous := coordinateToEuclidean.continuous.comp (transverseBridgeRay_continuous P)
  refine ⟨isPreconnected_Ici.image _ continuous.continuousOn,?_⟩
  intro bounded
  obtain ⟨C,bound⟩ := bounded.exists_norm_le
  have positive : 0 < |P 1| := abs_pos.mpr nonzero
  let t := (|C|+1)/|P 1|
  have tp : 0≤t := div_nonneg (by positivity) positive.le
  have inequality := (bridge_coordinate_abs_le_norm (transverseBridgeRay P t) 1).trans
    (bound _ ⟨t,tp,rfl⟩)
  change |(1+t)*P 1|≤C at inequality
  rw [abs_mul,abs_of_nonneg (by linarith : 0≤1+t)] at inequality
  have value : (1+t)*|P 1|=|P 1|+|C|+1 := by
    dsimp [t]
    field_simp [positive.ne']
    ring
  rw [value] at inequality
  linarith [le_abs_self C]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.two_sphere_bridge_coordinates
#print axioms TwoAxisHelicoid.transverseBridgeRay_connected_unbounded
