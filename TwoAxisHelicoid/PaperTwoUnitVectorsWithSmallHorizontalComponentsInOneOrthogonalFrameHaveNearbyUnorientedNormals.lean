import TwoAxisHelicoid.PaperHorizontalProjectionInAGraphFrameIsContractive
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Matrix Set Filter Topology Metric Function InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Uniform small horizontal parts in one orthogonal frame imply agreement
of the unoriented true directions, with an explicit bound in Euclidean norm. -/
theorem small_horizontal_parts_of_unit_vectors_in_the_same_frame_control_their_unoriented_distance
    (T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ))(orth:∀u v,T u ⬝ᵥ T v=u ⬝ᵥ v)
    (x y:E3)(xu:‖x‖=1)(yu:‖y‖=1){ε δ:ℝ}(ep:0≤ε)(dp:0≤δ)
    (hx:‖graphFrameHorizontal T x‖≤ε)(hy:‖graphFrameHorizontal T y‖≤δ):
    ‖x-y‖≤2*(ε+δ) ∨ ‖x+y‖≤2*(ε+δ):=by
  let C:E3→L[ℝ]E3:=coordinateToEuclidean.comp (T.toContinuousLinearMap.comp surfaceCartesianEquiv.toContinuousLinearMap)
  have iso(v:E3):‖C v‖=‖v‖:=(orthogonal_coord_norm_eq orth _).trans (congrArg norm (surfaceEuclidean_toCartesian v))
  let Z:Fin 3→ℝ:=![0,0,1]
  let e:=coordinateToEuclidean Z
  have near(v:E3)(vu:‖v‖=1){k:ℝ}(kp:0≤k)(small:‖graphFrameHorizontal T v‖≤k):
      ‖C v-e‖≤2*k ∨ ‖C v+e‖≤2*k:=by
    let a:=T (surfaceCartesianEquiv v)
    have H:(a 0)^2+(a 1)^2≤k^2:=by
      have sq:‖graphFrameHorizontal T v‖^2≤k^2:=(sq_le_sq₀ (norm_nonneg _) kp).mpr small
      rw [Complex.sq_norm,Complex.normSq_apply] at sq
      change a 0*a 0+a 1*a 1≤k^2 at sq
      nlinarith only [sq]
    have A:(a 0)^2+(a 1)^2+(a 2)^2=1:=by
      have sq:=norm_coord_sq a
      have id:‖coordinateToEuclidean a‖=1:=(iso v).trans vu
      rw [id,one_pow] at sq
      exact sq.symm
    have t:(a 2)^2≤1:=by nlinarith only [A,sq_nonneg (a 0),sq_nonneg (a 1)]
    have bound:|a 2|≤1:=abs_le_of_sq_le_sq (by simpa only [one_pow] using t) zero_le_one
    rcases le_total 0 (a 2) with pos|neg
    · left
      apply le_of_sq_le_sq _ (by positivity)
      change ‖coordinateToEuclidean a-coordinateToEuclidean Z‖^2≤_
      rw [←map_sub,norm_coord_sq]
      simp only [Pi.sub_apply,show Z 0=0 from rfl,show Z 1=0 from rfl,show Z 2=1 from rfl,sub_zero]
      nlinarith only [A,H,mul_nonneg pos (sub_nonneg.mpr (abs_le.mp bound).2),sq_nonneg k]
    · right
      apply le_of_sq_le_sq _ (by positivity)
      change ‖coordinateToEuclidean a+coordinateToEuclidean Z‖^2≤_
      rw [←map_add,norm_coord_sq]
      simp only [Pi.add_apply,show Z 0=0 from rfl,show Z 1=0 from rfl,show Z 2=1 from rfl,add_zero]
      nlinarith only [A,H,mul_nonneg (neg_nonneg.mpr neg) (by linarith only [(abs_le.mp bound).1]:0≤1+a 2),sq_nonneg k]
  have diff:‖x-y‖=‖C x-C y‖:=by rw [←map_sub,iso]
  have plus:‖x+y‖=‖C x+C y‖:=by rw [←map_add,iso]
  have join(x y q:E3):‖x-y‖≤‖x-q‖+‖y-q‖:=by simpa only [dist_eq_norm,norm_sub_rev q y] using dist_triangle x q y
  rcases near x xu ep hx with a|a <;> rcases near y yu dp hy with b|b
  · left;rw [diff];linarith only [a,b,join (C x) (C y) e]
  · right;rw [plus];have c:=join (C x) (-(C y)) e
    rw [sub_neg_eq_add,norm_sub_rev (-(C y)) e,sub_neg_eq_add,add_comm e] at c
    linarith only [a,b,c]
  · right;rw [plus];have c:=join (C y) (-(C x)) e
    rw [sub_neg_eq_add,norm_sub_rev (-(C x)) e,sub_neg_eq_add,add_comm e,add_comm (C y)] at c
    linarith only [a,b,c]
  · left;rw [diff];have c:=join (C x) (C y) (-e)
    simp only [sub_neg_eq_add] at c
    linarith only [a,b,c]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.small_horizontal_parts_of_unit_vectors_in_the_same_frame_control_their_unoriented_distance
