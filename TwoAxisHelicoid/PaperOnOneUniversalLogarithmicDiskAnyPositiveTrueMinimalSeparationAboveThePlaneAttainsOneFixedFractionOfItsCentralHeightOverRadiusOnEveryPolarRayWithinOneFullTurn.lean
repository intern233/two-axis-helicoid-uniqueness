import TwoAxisHelicoid.PaperOnAnySufficientlyWidePositiveMinimalLogarithmicGraphAroundAnIsolatedCenterTheCubeOfEachInnerRadiusControlsTheFourthPowerOfTheFixedOuterHeight
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Function Metric Topology Complex
open scoped Topology

theorem on_one_universal_logarithmic_disk_a_positive_minimal_height_above_zero_attains_one_fixed_fraction_of_its_central_height_to_radius_ratio_on_each_polar_ray_within_one_full_turn :
    ∃L>0,∃T>0,∃K>1,∀{b:ℂ}{v:ℂ→ℝ},
      CMLogSeparationPair (fun _=>0) v (ball b L) →
      ∀{δ:ℝ},0<δ → v b=K*δ*Real.exp b.re → ∀θ:ℝ,|θ|≤2*Real.pi → ∀d∈Icc δ (2*δ),
      ∃t∈Icc (0:ℝ) T,
        let z:=b+(⟨t,θ⟩:ℂ)
        z∈ball b L ∧ v z=d*Real.exp z.re:=by
  obtain ⟨W,wp,compare⟩:=a_universal_fixed_width_of_logarithmic_disks_controls_the_separation_of_two_ordered_actual_minimal_graphs_along_an_arbitrarily_long_radial_segment_by_the_fourth_root_of_its_physical_radius_ratio
  let H:=minimalGraphSeparationHarnackConstant^2
  have h1:1≤H:=by exact one_le_pow₀ sector_harnack_constant_one_le
  let S:=2*Real.pi
  have sp:0<S:=by dsimp only [S];positivity
  let J:=H*Real.exp (S/4)
  have j1:1≤J:=one_le_mul_of_one_le_of_one_le h1 (Real.one_le_exp (by linarith))
  have jp:=zero_lt_one.trans_le j1
  let K:=2*J
  have kp:1<K:=by dsimp only [K];linarith
  let T:=(4/3)*Real.log (J*K)
  have prod:1<J*K:=by exact one_lt_mul_of_le_of_lt j1 kp
  have tp:0<T:=mul_pos (by norm_num) (Real.log_pos prod)
  let L:=T+S+W+1
  have lp:0<L:=by dsimp only [L];linarith
  refine ⟨L,lp,T,tp,K,kp,?_⟩
  intro b v pair δ dp seed θ angle d dr
  let C:=closedBall b (T+S)
  have inU(p:ℂ)(hp:p∈C):closedBall p W⊆ball b L:=by
    intro q hq
    apply mem_ball.mpr
    have d:=dist_triangle q p b
    have p₁:dist p b≤T+S:=hp
    have p₂:=mem_closedBall.mp hq
    dsimp only [L];linarith only [d,p₁,p₂]
  have atb:b∈C:=mem_closedBall_self (by linarith)
  let z:=fun t:ℝ=>b+(⟨t,θ⟩:ℂ)
  have radial(t:ℝ)(p:0≤t):dist (z t) b≤t+S:=by
    have e:(⟨t,θ⟩:ℂ)=(t:ℂ)+(θ:ℂ)*I:=by apply Complex.ext <;> simp
    change dist (b+(⟨t,θ⟩:ℂ)) b≤_
    rw [dist_eq_norm,add_sub_cancel_left,e]
    have h:=norm_add_le (t:ℂ) ((θ:ℂ)*I)
    simpa only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p] using h.trans (add_le_add (show ‖(t:ℂ)‖≤t by simp [abs_of_nonneg p]) (show ‖(θ:ℂ)*I‖≤S by simpa only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] using angle))
  have circle(t:ℝ)(ht:t∈Icc (0:ℝ) T):z t∈C:=mem_closedBall.mpr ((radial t ht.1).trans (add_le_add_left ht.2 _))
  have start:0∈Icc (0:ℝ) T:=⟨le_rfl,tp.le⟩
  have finish:T∈Icc (0:ℝ) T:=⟨tp.le,le_rfl⟩
  have applyH(u w:ℂ)(hu:u∈C)(hw:w∈C):v u≤H*Real.exp (dist w u/4)*v w:=by
    simpa only [sub_zero,dist_eq_norm,H] using compare pair (convex_closedBall _ _) inU hu hw
  have positive(t:ℝ)(ht:t∈Icc (0:ℝ) T):0<v (z t):=pair.ordered _ (inU _ (circle t ht) (mem_closedBall_self wp.le))
  have left:v b≤J*v (z 0):=by
    have d0:dist (z 0) b≤S:=by simpa only [zero_add] using radial 0 le_rfl
    exact (applyH b (z 0) atb (circle 0 start)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [d0])) (zero_le_one.trans h1)) (positive _ start).le)
  have right:v (z T)≤(J*Real.exp (T/4))*v b:=by
    have dT:dist b (z T)≤T+S:=by rw [dist_comm];exact radial T tp.le
    have e: H*Real.exp ((T+S)/4)=J*Real.exp (T/4):=by rw [show (T+S)/4=S/4+T/4 by ring,Real.exp_add];dsimp only [J];ring
    rw [←e]
    exact (applyH (z T) b (circle T finish) atb).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [dT])) (zero_le_one.trans h1)) (pair.ordered b (inU _ atb (mem_closedBall_self wp.le))).le)
  have identity:J*K*Real.exp (T/4)=Real.exp T:=by
    have eq:T=Real.log (J*K)+T/4:=by dsimp only [T];ring
    conv_rhs => rw [eq,Real.exp_add,Real.exp_log (zero_lt_one.trans prod)]
  let f:=fun t:ℝ=>v (z t)-d*Real.exp ((z t).re)
  have zc:Continuous z:=by
    have e:z=fun t:ℝ=>b+((t:ℂ)+(θ:ℂ)*I):=by funext t;dsimp only [z];congr 1;apply Complex.ext <;> simp
    rw [e];fun_prop
  have fc:ContinuousOn f (Icc 0 T):=by
    have vc:ContinuousOn v (ball b L):=fun q hq=>(pair.highSmooth q hq).continuousAt.continuousWithinAt
    exact (vc.comp zc.continuousOn (fun t ht=>inU _ (circle t ht) (mem_closedBall_self wp.le))).sub ((Real.continuous_exp.comp (continuous_re.comp zc)).const_mul d).continuousOn
  have lower:0≤f 0:=by
    have e:d*Real.exp b.re≤v (z 0):=by
      apply (le_of_mul_le_mul_left ?_ jp)
      rw [seed] at left
      calc J*(d*Real.exp b.re) ≤ J*((2*δ)*Real.exp b.re):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right dr.2 (Real.exp_pos _).le) jp.le
           _ = K*δ*Real.exp b.re:=by dsimp only [K];ring
           _ ≤ J*v (z 0):=left
    simpa only [f,z,Complex.add_re,add_zero,sub_nonneg] using e
  have upper:f T≤0:=by
    change v (z T)-d*Real.exp (b.re+T)≤0
    rw [sub_nonpos,Real.exp_add]
    rw [seed] at right
    calc v (z T) ≤ (J*Real.exp (T/4))*(K*δ*Real.exp b.re):=right
         _ = δ*(Real.exp b.re*(J*K*Real.exp (T/4))):=by ring
         _ ≤ d*(Real.exp b.re*Real.exp T):=by rw [identity];exact mul_le_mul_of_nonneg_right dr.1 (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  obtain ⟨t,ht,eq⟩:=isPreconnected_Icc.intermediate_value finish start fc ⟨upper,lower⟩
  exact ⟨t,ht,inU _ (circle _ ht) (mem_closedBall_self wp.le),sub_eq_zero.mp eq⟩
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.on_one_universal_logarithmic_disk_a_positive_minimal_height_above_zero_attains_one_fixed_fraction_of_its_central_height_to_radius_ratio_on_each_polar_ray_within_one_full_turn
