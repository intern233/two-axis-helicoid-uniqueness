import TwoAxisHelicoid.PaperEveryTransverseMaterialLiftOfOneProjectedCircleHasUniformTruePhysicalSpeedOverOneFullTurn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Topology Complex
open scoped Topology unitInterval
/-- A path on the exact unit circle joins any prescribed pair of points
at speed at most twice their Euclidean chord, including coincident and
antipodal endpoints. -/
theorem the_shorter_planar_arc_between_two_unit_circle_points_has_speed_bounded_by_twice_the_chord
    (z w:sphere (0:ℂ) 1):
    ∃β:C(unitInterval,sphere (0:ℂ) 1),β 0=z ∧ β 1=w ∧ ∀u t,
      dist (β u) (β t)≤(2*dist z w)*dist u t:=by
  let q:ℂ:=(w:ℂ)/(z:ℂ)
  let θ:=q.arg
  have zn:‖(z:ℂ)‖=1:=mem_sphere_zero_iff_norm.mp z.property
  have wn:‖(w:ℂ)‖=1:=mem_sphere_zero_iff_norm.mp w.property
  have nz:(z:ℂ)≠0:=norm_pos_iff.mp (zn.symm ▸ zero_lt_one)
  have qn:‖q‖=1:=by simp only [q,norm_div,zn,wn,div_one]
  have polar:Complex.exp ((θ:ℂ)*Complex.I)=q:=by
    simpa only [qn,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I q
  have radius:|θ|≤Real.pi:=Complex.abs_arg_le_pi q
  have tri:=Real.mul_abs_le_abs_sin (x:=θ/2) (by rw [abs_div,abs_of_pos (by norm_num:0<(2:ℝ))];linarith)
  have chord:dist z w=2*|Real.sin (θ/2)|:=by
    have eq:(Complex.I*(θ:ℂ))=(θ:ℂ)*Complex.I:=mul_comm _ _
    have id:q-1=((w:ℂ)-(z:ℂ))/(z:ℂ):=by dsimp [q];field_simp
    have h:=Complex.norm_exp_I_mul_ofReal_sub_one θ
    rw [eq,polar,id,norm_div,zn,div_one,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num:0<(2:ℝ))] at h
    exact (dist_comm (z:ℂ) (w:ℂ)).trans ((dist_eq_norm _ _).trans h)
  have speed:|θ|≤2*dist z w:=by
    rw [abs_div,abs_of_pos (by norm_num:0<(2:ℝ))] at tri
    have tot:|θ|/Real.pi≤|Real.sin (θ/2)|:=by convert tri using 1;ring
    have a:|θ|≤|Real.sin (θ/2)| *Real.pi:=(div_le_iff₀ Real.pi_pos).mp tot
    rw [chord]
    nlinarith only [a,mul_nonneg (abs_nonneg (Real.sin (θ/2))) (sub_nonneg.mpr Real.pi_lt_four.le)]
  let f(t:unitInterval):ℂ:=(z:ℂ)*circleMap 0 1 (θ*(t:ℝ))
  have fc:Continuous f:=continuous_const.mul ((lipschitzWith_circleMap (0:ℂ) 1).continuous.comp (continuous_const.mul continuous_subtype_val))
  have sphereVal(t:unitInterval):f t∈sphere (0:ℂ) 1:=mem_sphere_zero_iff_norm.mpr (by simp [f,zn,norm_circleMap_zero])
  let β:C(unitInterval,sphere (0:ℂ) 1):=⟨fun t=>⟨f t,sphereVal t⟩,fc.subtype_mk _⟩
  refine ⟨β,Subtype.ext ?_,Subtype.ext ?_,?_⟩
  · change f 0=(z:ℂ)
    simp [f,circleMap]
  · change f 1=(w:ℂ)
    change (z:ℂ)*circleMap 0 1 (θ*1)=(w:ℂ)
    rw [mul_one,circleMap,Complex.ofReal_one,one_mul,zero_add,polar]
    dsimp [q];field_simp
  · intro u t
    change dist (f u) (f t)≤_
    rw [dist_eq_norm,show f u-f t=(z:ℂ)*(circleMap 0 1 (θ*(u:ℝ))-circleMap 0 1 (θ*(t:ℝ))) by dsimp only [f];ring,
      norm_mul,zn,one_mul,←dist_eq_norm]
    have h:=(lipschitzWith_circleMap (0:ℂ) 1).dist_le_mul (θ*(u:ℝ)) (θ*(t:ℝ))
    rw [Real.dist_eq,←mul_sub,abs_mul] at h
    norm_num at h
    exact h.trans (mul_le_mul_of_nonneg_right speed (abs_nonneg _))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_shorter_planar_arc_between_two_unit_circle_points_has_speed_bounded_by_twice_the_chord
