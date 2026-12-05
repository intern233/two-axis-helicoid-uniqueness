import TwoAxisHelicoid.PaperActualLogarithmicDisksOfArbitrarilyManyUnitStepsWithExplicitExponentialSeedAndInnerRadiusCostExistOnTheSameTruePrimaryLeaf
import TwoAxisHelicoid.PaperOnAnyGenuineShallowPrimaryLogarithmicDiskTheHeightAtEveryPointOfItsCentralFifthIsWithinOneUniversalHarnackFactorOfTheMarkedHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
theorem on_actual_primary_leaves_growing_logarithmic_steps_of_length_N_over_five_through_moving_marks_cost_only_one_universal_height_factor
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃A≥(1:ℝ),∃B>0,∃d>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (h x) →
      ∀N:ℕ,0<N → ∀{T:Type*}[TopologicalSpace T],∀p:C(T,E3),∀u:C(T,ℂ),(∀t,‖u t‖≤(N:ℝ)/5) →
      (∀t,p t∈D.atlas.leaf x ∧ B<Real.exp (-(N:ℝ))*‖P (p t)‖ ∧ 0<h (p t) ∧ A^N*h (p t)<d*(Real.exp (-(N:ℝ))*‖P (p t)‖)) →
      ∃F:C(T,E3),(∀t,u t=0 → F t=p t) ∧ ∀t,F t∈D.atlas.leaf x ∧ P (F t)=Complex.exp (u t)*P (p t) ∧ h (F t)∈Ioc (0:ℝ) (minimalGraphSeparationHarnackConstant*h (p t)):=by
  intro P h
  obtain ⟨A,a1,R,rp,δ,δp,draw⟩:=moving_marks_on_one_actual_nonflat_primary_leaf_admit_joint_logarithmic_steps_of_integer_radius_with_explicit_inner_radius_and_heights D flat normal
  obtain ⟨S,_,κ,κp,H⟩:=on_every_genuine_shallow_primary_logarithmic_disk_one_universal_harnack_factor_controls_the_height_on_its_central_fifth_independently_of_its_radius D flat normal
  refine ⟨A,a1,max R S,rp.trans_le (le_max_left _ _),min δ κ,lt_min δp κp,?_⟩
  intro x xr nf N np T _ p u size marks
  let K:=closedBall (0:ℂ) (N:ℝ)
  let p':C(T×K,E3):=⟨fun q=>p q.1,p.continuous.comp continuous_fst⟩
  let u':C(T×K,ℂ):=⟨fun q=>q.2.val,continuous_subtype_val.comp continuous_snd⟩
  have nr:0<(N:ℝ):=by exact_mod_cast np
  have size'(t:T×K):‖u' t‖≤N:=by simpa only [u',ContinuousMap.coe_mk,K,mem_closedBall,dist_zero_right] using t.2.property
  have lo(t:T):0≤Real.exp (-(N:ℝ))*‖P (p t)‖:=mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  obtain ⟨F,center,all⟩:=draw x xr nf N np p' u' size' (by intro q;obtain ⟨m,f,ps,l⟩:=marks q.1;exact ⟨m,(le_max_left _ _).trans_lt f,ps,l.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (lo q.1))⟩)
  let zero:K:=⟨0,mem_closedBall_self nr.le⟩
  let U:T→K:=fun t=>⟨u t,by rw [mem_closedBall,dist_zero_right];exact (size _).trans (by linarith)⟩
  have cu:Continuous U:=Continuous.subtype_mk u.continuous _
  let Q:C(T,E3):=⟨fun t=>F (t,U t),F.continuous.comp (continuous_id.prodMk cu)⟩
  refine ⟨Q,fun t eq=>center (t,U t) eq,?_⟩
  intro t
  let G:C(K,E3):=⟨fun z=>F (t,z),F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨m,far,hp,low⟩:=marks t
  have cp:P (p t)≠0:=by
    intro bad
    rw [bad,norm_zero,mul_zero] at far
    linarith [(le_max_left R S)]
  have bound:=H x xr nf nr G cp (by
    intro z
    obtain ⟨mem,pr,ps,ub⟩:=all (t,z)
    have sizeZ:=size' (t,z)
    have wide:Real.exp (-(N:ℝ))*‖P (p t)‖≤‖G z‖:=by
      apply le_trans _ ((concentrationPlaneProjection_properties flat.1).2.2.1 _)
      change Real.exp (-(N:ℝ))*‖P (p t)‖≤‖P (F (t,z))‖
      rw [pr,norm_mul,Complex.norm_exp]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp ((Complex.abs_re_le_norm _).trans sizeZ)).1) (norm_nonneg _)
    refine ⟨mem,pr,((le_max_right _ _).trans_lt far).trans_le wide,ps,ub.trans_lt (low.trans_le ?_)⟩
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (lo t)).trans (mul_le_mul_of_nonneg_left wide κp.le)) (U t) zero (size t) (by change ‖(0:ℂ)‖≤_;rw [norm_zero];positivity)
  have init:G zero=p t:=center (t,zero) rfl
  rw [init] at bound
  exact ⟨(all (t,U t)).1,(all (t,U t)).2.1,(all (t,U t)).2.2.1,bound⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_actual_primary_leaves_growing_logarithmic_steps_of_length_N_over_five_through_moving_marks_cost_only_one_universal_height_factor
