import TwoAxisHelicoid.PaperOneGrowingLogarithmicDiskStepThroughMovingShallowPrimaryMarksCostsOnlyOneUniversalHeightFactorRegardlessOfTheAbsoluteLengthOfTheStep
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
theorem through_every_moving_family_of_marks_on_one_true_nonflat_primary_leaf_one_can_lift_logarithmic_angular_displacements_up_to_N_times_J_over_five_with_height_at_most_one_harnack_factor_per_step
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    let C:=minimalGraphSeparationHarnackConstant
    ∃A≥(1:ℝ),∃B>0,∃d>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (h x) →
      ∀N J:ℕ,0<N → 0<J → ∀{T:Type*}[TopologicalSpace T],∀p:C(T,E3),∀θ:C(T,ℝ),(∀t,|θ t|≤(N:ℝ)*J/5) →
      (∀t,p t∈D.atlas.leaf x ∧ B<Real.exp (-(N:ℝ))*‖P (p t)‖ ∧ 0<h (p t) ∧ A^N*(C^J*h (p t))<d*(Real.exp (-(N:ℝ))*‖P (p t)‖)) →
      ∃F:C(T,E3),(∀t,θ t=0 → F t=p t) ∧ ∀t,F t∈D.atlas.leaf x ∧ P (F t)=Complex.exp ((θ t:ℂ)*I)*P (p t) ∧ h (F t)∈Ioc (0:ℝ) (C^J*h (p t)):=by
  intro P h C
  obtain ⟨A,a1,B,bp,d,dp,step⟩:=on_actual_primary_leaves_growing_logarithmic_steps_of_length_N_over_five_through_moving_marks_cost_only_one_universal_height_factor D flat normal
  refine ⟨A,a1,B,bp,d,dp,?_⟩
  intro x xr nf N J np jp T _ p θ size marks
  have c1:1≤C:=sector_harnack_constant_one_le
  have jr:0<(J:ℝ):=by exact_mod_cast jp
  have jn:(J:ℂ)≠0:=by exact_mod_cast jp.ne'
  let v:C(T,ℂ):=⟨fun t=>((θ t/(J:ℝ):ℝ):ℂ)*I,by fun_prop⟩
  have dim(t:T):‖v t‖≤(N:ℝ)/5:=by
    change ‖((θ t/(J:ℝ):ℝ):ℂ)*I‖≤_
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos jr,div_le_iff₀ jr]
    exact (size t).trans_eq (by ring)
  have build(i:ℕ)(ile:i≤J):∃f:C(T,E3),(∀t,θ t=0 → f t=p t) ∧ ∀t,f t∈D.atlas.leaf x ∧
      P (f t)=Complex.exp ((i:ℂ)*v t)*P (p t) ∧ h (f t)∈Ioc (0:ℝ) (C^i*h (p t)):=by
    induction i with
    | zero =>
      refine ⟨p,fun _ _=>rfl,fun t=>⟨(marks t).1,?_,(marks t).2.2.1,?_⟩⟩ <;> simp
    | succ i ih =>
      have il:=Nat.le_trans (Nat.le_succ i) ile
      obtain ⟨f,center,good⟩:=ih il
      have rad(t:T):‖P (f t)‖=‖P (p t)‖:=by
        rw [(good t).2.1,norm_mul,Complex.norm_exp]
        simp [v,Complex.mul_re,Complex.mul_im]
      obtain ⟨g,zero,more⟩:=step x xr nf N np f v dim (by
        intro t
        rw [rad]
        refine ⟨(good t).1,(marks t).2.1,(good t).2.2.1,?_⟩
        apply lt_of_le_of_lt _ (marks t).2.2.2
        exact mul_le_mul_of_nonneg_left ((good t).2.2.2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ c1 il) (marks t).2.2.1.le)) (pow_nonneg (zero_le_one.trans a1) _))
      refine ⟨g,fun t tz=>(zero t (by simp [v,tz])).trans (center t tz),?_⟩
      intro t
      obtain ⟨m,pr,hp,up⟩:=more t
      refine ⟨m,?_,hp,up.trans ((mul_le_mul_of_nonneg_left (good t).2.2.2 (zero_le_one.trans c1)).trans_eq ?_)⟩
      · rw [pr,(good t).2.1,←mul_assoc,←Complex.exp_add]
        congr 2
        push_cast
        ring
      · rw [pow_succ];ring
  obtain ⟨F,center,all⟩:=build J le_rfl
  refine ⟨F,center,fun t=>⟨(all t).1,?_,(all t).2.2⟩⟩
  rw [(all t).2.1]
  congr 2
  change (J:ℂ)*(((θ t/(J:ℝ):ℝ):ℂ)*I)=_
  push_cast
  field_simp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.through_every_moving_family_of_marks_on_one_true_nonflat_primary_leaf_one_can_lift_logarithmic_angular_displacements_up_to_N_times_J_over_five_with_height_at_most_one_harnack_factor_per_step
