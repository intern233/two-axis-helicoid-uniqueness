import TwoAxisHelicoid.OrientationCircleInvolution
import TwoAxisHelicoid.PlaneOrientationRay
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex
open scoped Topology
/-- A continuous circle map of degree minus one has two different fixed
points, as detected by consecutive integer values of the lift discrepancy
on the same half-open unit interval. -/
theorem a_degree_minus_one_circle_map_has_at_least_two_distinct_fixed_points
    {f:OrientationCircle→OrientationCircle}(degree:HasOrientationCircleDegree f (-1)):
    ∃u v:OrientationCircle,u≠v ∧ f u=u ∧ f v=v:=by
  obtain ⟨F,cF,lift,period⟩:=degree
  let G:=fun x:ℝ=>F x-x
  have cc:Continuous G:=cF.sub continuous_id
  have drop:G 1=G 0-2:=by
    dsimp only [G]
    have e:=period 0
    simp only [zero_add,Int.cast_neg,Int.cast_one] at e
    linarith
  let n:ℤ:=⌊G 0⌋
  have hi:(n:ℝ)≤G 0:=Int.floor_le _
  have lo:G 0<(n:ℝ)+1:=Int.lt_floor_add_one _
  have pick(k:ℤ)(low:G 1<(k:ℝ))(up:(k:ℝ)≤G 0):
      ∃x∈Ico (0:ℝ) 1,G x=k ∧ f (x:OrientationCircle)=(x:OrientationCircle):=by
    obtain ⟨x,hx,e⟩:=intermediate_value_Icc' (show (0:ℝ)≤1 by norm_num) cc.continuousOn ⟨low.le,up⟩
    have ne:x≠1:=by rintro rfl;exact low.ne e
    have fx:F x=x+(k:ℝ):=by change F x-x=(k:ℝ) at e;linarith only [e]
    exact ⟨x,⟨hx.1,lt_of_le_of_ne hx.2 ne⟩,e,by rw [←lift,fx,AddCircle.coe_add,orientationCircle_int_zero,add_zero]⟩
  obtain ⟨x,hx,ex,fx⟩:=pick n (by linarith only [drop,lo]) hi
  obtain ⟨y,hy,ey,fy⟩:=pick (n-1) (by push_cast;linarith only [drop,lo]) (by push_cast;linarith only [hi])
  refine ⟨x,y,?_,fx,fy⟩
  intro eq
  have same:x=y:=(AddCircle.coe_eq_coe_iff_of_mem_Ico (a:=0) (p:=1) (by simpa only [zero_add] using hx) (by simpa only [zero_add] using hy)).mp eq
  rw [same,ey] at ex
  push_cast at ex
  linarith only [ex]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_degree_minus_one_circle_map_has_at_least_two_distinct_fixed_points
