import TwoAxisHelicoid.PaperOneUniformLogarithmicUnitStepLiftsJointlyFromAnyMovingFamilyOfShallowPointsOnTheSameTruePrimaryLeafWithOneRelativeHeightBound
set_option maxHeartbeats 950000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
/-- The constants are independent of the disk radius and of its marked sheet.
The full disk lifts whenever its worst inner radius and worst iterated
height stay within the geometric unit-step thresholds. -/
theorem moving_marks_on_one_actual_nonflat_primary_leaf_admit_joint_logarithmic_steps_of_integer_radius_with_explicit_inner_radius_and_heights
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃A≥(1:ℝ),∃B>0,∃d>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (h x) →
      ∀N:ℕ,0<N → ∀{T:Type*}[TopologicalSpace T],∀p:C(T,E3),∀u:C(T,ℂ),(∀t,‖u t‖≤N) →
      (∀t,p t∈D.atlas.leaf x ∧ B<Real.exp (-(N:ℝ))*‖P (p t)‖ ∧ 0<h (p t) ∧ A^N*h (p t)<d*(Real.exp (-(N:ℝ))*‖P (p t)‖)) →
      ∃F:C(T,E3),(∀t,u t=0 → F t=p t) ∧ ∀t,F t∈D.atlas.leaf x ∧ P (F t)=Complex.exp (u t)*P (p t) ∧ h (F t)∈Ioc (0:ℝ) (A^N*h (p t)):=by
  intro P h
  obtain ⟨A,a1,B,bp,d,dp,step⟩:=each_uniform_logarithmic_unit_step_through_moving_shallow_marks_on_one_nonflat_primary_leaf_has_a_joint_continuous_endpoint_with_one_relative_height_bound D flat normal
  refine ⟨A,a1,B,bp,d,dp,?_⟩
  intro x xr nf N np T _ p u sizeU marks
  have nr:0<(N:ℝ):=by exact_mod_cast np
  have nz:(N:ℂ)≠0:=by exact_mod_cast np.ne'
  let v:C(T,ℂ):=⟨fun z=>u z/(N:ℂ),u.continuous.div_const _⟩
  have size(z:T):‖v z‖≤1:=by
    change ‖u z/(N:ℂ)‖≤1
    rw [norm_div,Complex.norm_natCast,div_le_one nr]
    exact sizeU z
  have build(i:ℕ)(ile:i≤N):∃f:C(T,E3),(∀t,u t=0 → f t=p t) ∧ ∀t,f t∈D.atlas.leaf x ∧
      P (f t)=Complex.exp ((i:ℂ)*v t)*P (p t) ∧ h (f t)∈Ioc (0:ℝ) (A^i*h (p t)):=by
    induction i with
    | zero =>
      refine ⟨p,fun _ _=>rfl,fun t=>⟨(marks t).1,?_,(marks t).2.2.1,?_⟩⟩ <;> simp
    | succ j ih =>
      have jle:=Nat.le_trans (Nat.le_succ j) ile
      obtain ⟨f,start,all⟩:=ih jle
      have base(t:T):Real.exp (-(N:ℝ))*‖P (p t)‖≤‖P (f t)‖:=by
        rw [(all t).2.1,norm_mul,Complex.norm_exp]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply Real.exp_le_exp.mpr
        have re:= (abs_le.mp ((Complex.abs_re_le_norm (v t)).trans (size t))).1
        have jj:(j:ℝ)≤N:=by exact_mod_cast jle
        simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
        nlinarith only [jj,mul_nonneg (Nat.cast_nonneg j) (sub_nonneg.mpr re)]
      obtain ⟨q,cent,next⟩:=step x xr nf f v size (by
        intro t
        obtain ⟨mem,_,hp,up⟩:=all t
        exact ⟨mem,(marks t).2.1.trans_le (base t),hp,(up.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ a1 jle) (marks t).2.2.1.le)).trans_lt ((marks t).2.2.2.trans_le (mul_le_mul_of_nonneg_left (base t) dp.le))⟩)
      refine ⟨q,fun t tz=>(cent t (by simp [v,tz])).trans (start t tz),?_⟩
      intro t
      obtain ⟨mem,pr,hp,up⟩:=next t
      refine ⟨mem,?_,hp,up.trans ((mul_le_mul_of_nonneg_left (all t).2.2.2 (zero_le_one.trans a1)).trans_eq ?_)⟩
      · rw [pr,(all t).2.1,←mul_assoc,←Complex.exp_add]
        congr 2
        push_cast
        ring
      · rw [pow_succ];ring
  obtain ⟨F,center,all⟩:=build N le_rfl
  refine ⟨F,center,fun z=>⟨(all z).1,?_,(all z).2.2⟩⟩
  rw [(all z).2.1,show (N:ℂ)*v z=u z by change (N:ℂ)*(u z/N)=_;field_simp]
theorem on_every_nonflat_primary_leaf_an_entire_logarithmic_disk_of_integer_radius_N_lifts_through_each_mark_with_explicit_exponential_radial_and_height_cost
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃A≥(1:ℝ),∃B>0,∃d>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (h x) →
      ∀y∈D.atlas.leaf x,∀N:ℕ,0<N → B<Real.exp (-(N:ℝ))*‖P y‖ →
      0<h y → A^N*h y<d*(Real.exp (-(N:ℝ))*‖P y‖) →
      ∃F:C(closedBall (0:ℂ) (N:ℝ),E3),(∀z,z.val=0 → F z=y) ∧ ∀z,F z∈D.atlas.leaf x ∧
        P (F z)=Complex.exp z.val*P y ∧ h (F z)∈Ioc (0:ℝ) (A^N*h y):=by
  intro P h
  obtain ⟨A,a1,B,bp,d,dp,step⟩:=moving_marks_on_one_actual_nonflat_primary_leaf_admit_joint_logarithmic_steps_of_integer_radius_with_explicit_inner_radius_and_heights D flat normal
  refine ⟨A,a1,B,bp,d,dp,?_⟩
  intro x xr nf y mem N np far yp small
  exact step x xr nf N np (ContinuousMap.const _ y) ⟨Subtype.val,continuous_subtype_val⟩ (fun t=>by change ‖(t.val:ℂ)‖≤(N:ℝ);simpa only [mem_closedBall,dist_zero_right] using t.property) (fun _=>⟨mem,far,yp,small⟩)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.moving_marks_on_one_actual_nonflat_primary_leaf_admit_joint_logarithmic_steps_of_integer_radius_with_explicit_inner_radius_and_heights
#print axioms TwoAxisHelicoid.Paper.on_every_nonflat_primary_leaf_an_entire_logarithmic_disk_of_integer_radius_N_lifts_through_each_mark_with_explicit_exponential_radial_and_height_cost
