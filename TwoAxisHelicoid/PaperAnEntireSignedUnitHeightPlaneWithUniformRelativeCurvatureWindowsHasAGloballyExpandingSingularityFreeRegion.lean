import TwoAxisHelicoid.PaperAnyOrdinarySequenceOfShallowNormalProjectionBarriersControlsAllMaterialCurvatureAlongAWholeAffinePlaneWithUniformRelativeThickness
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- The finite origin-offset excludes a slab of uniform positive absolute width
and also excludes a cone of positive relative width at infinity. -/
theorem relative_balls_free_of_singularities_at_all_points_of_a_unit_offset_plane_exclude_a_global_expanding_slab
    {S:Set E3}{m:E3}(unit:‖m‖=1){σ ε:ℝ}(sg:σ=1 ∨ σ= -1)(ep:0<ε)(el:ε≤1)
    (wins:∀y:E3,inner ℝ y m=σ→∀r:ℝ,0<r→12*r<‖y‖→Disjoint S (ball y (ε*r/4))):
    ∀v∈S,(ε/194)*(1+‖v‖)≤|inner ℝ v m-σ|:=by
  intro v vs
  let h:=inner ℝ v m-σ
  let y:=v-h • m
  have lev:inner ℝ y m=σ:=by
    change inner ℝ (v-(inner ℝ v m-σ) • m) m=σ
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,unit,one_pow,mul_one];ring
  have sigAbs:|σ|=1:=by rcases sg with e|e <;> rw [e] <;> norm_num
  have low:1≤‖y‖:=by
    have t:=abs_real_inner_le_norm y m
    rw [lev,sigAbs,unit,mul_one] at t;exact t
  have yp:0<‖y‖:=zero_lt_one.trans_le low
  have eq:dist v y=|h|:=by rw [dist_eq_norm,show v-y=h • m by dsimp [y];abel,norm_smul,Real.norm_eq_abs,unit,mul_one]
  have dis:=wins y lev (‖y‖/24) (by positivity) (by linarith)
  have far:ε*(‖y‖/24)/4≤|h|:=by
    by_contra! bad
    exact Set.disjoint_left.mp dis vs (mem_ball.mpr (eq ▸ bad))
  have tri:=dist_triangle v y 0
  rw [eq,dist_zero_right,dist_zero_right] at tri
  have e1:ε≤ε*‖y‖:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left low ep.le
  change ε/194*(1+‖v‖)≤|h|
  nlinarith only [far,e1,mul_le_mul_of_nonneg_left tri ep.le,
    mul_le_mul_of_nonneg_right el (abs_nonneg h),abs_nonneg h]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.relative_balls_free_of_singularities_at_all_points_of_a_unit_offset_plane_exclude_a_global_expanding_slab
