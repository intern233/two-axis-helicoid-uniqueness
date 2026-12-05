import TwoAxisHelicoid.PaperEveryExteriorOfTheActualProperTwoAxisProjectionIsConnectedEvenAtCriticalCylinders
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex Matrix InnerProductSpace
open scoped RealInnerProductSpace Topology Matrix
/-- Pythagoras in the precise two-axis projection and the remaining ambient
height. -/
theorem actual_common_perpendicular_height_and_projection_give_the_full_squared_physical_distance
    (x y:E3):dist x y ^2 = ‖physicalTwoAxisAmbientProjection x-physicalTwoAxisAmbientProjection y‖^2+
      (x 1-y 1)^2:=by
  rw [dist_eq_norm,EuclideanSpace.norm_sq_eq,Complex.sq_norm,Complex.normSq_apply,Fin.sum_univ_three]
  change _=(x 0-y 0)*(x 0-y 0)+(x 2-y 2)*(x 2-y 2)+(x 1-y 1)^2
  simp [Real.norm_eq_abs,show ∀j:Fin 3,(x-y) j=x j-y j from fun _=>rfl,sq_abs]
  ring
theorem distance_is_between_the_projected_distance_and_projected_distance_plus_true_height_difference
    (x y:E3):let p:=‖physicalTwoAxisAmbientProjection x-physicalTwoAxisAmbientProjection y‖
    p≤dist x y ∧ dist x y≤p+|x 1-y 1|:=by
  intro p
  have sq:=actual_common_perpendicular_height_and_projection_give_the_full_squared_physical_distance x y
  change dist x y^2=p^2+(x 1-y 1)^2 at sq
  have pn:0≤p:=norm_nonneg _
  constructor
  · nlinarith only [sq,pn,dist_nonneg (x:=x) (y:=y),sq_nonneg (x 1-y 1)]
  · nlinarith only [sq,pn,dist_nonneg (x:=x) (y:=y),sq_abs (x 1-y 1),abs_nonneg (x 1-y 1),mul_nonneg pn (abs_nonneg (x 1-y 1))]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.distance_is_between_the_projected_distance_and_projected_distance_plus_true_height_difference
