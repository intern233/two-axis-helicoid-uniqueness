import TwoAxisHelicoid.PaperRadialLogTwoPlaneDensity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology
/-- An isolated supporting-height contact at a puncture creates an
interior maximum of a smooth logarithmic barrier away from the puncture. -/
theorem punctured_height_minimum_gives_regularized_log_maximum
    {C:Set E3} (closed:IsClosed C) {p:E3} (acc:p∈closure (C \ {p}))
    {ρ:ℝ} (rp:0<ρ) (small:ρ≤1/2) (h:E3→ℝ) (cont:Continuous h)
    (rim:∀y∈C∩sphere p ρ,h p<h y) :
    ∃ ε r:ℝ,0<ε ∧ 0<r ∧ ∃y∈C∩ball p ρ,y≠p ∧
      IsLocalMaxOn (fun z=>ε*physicalRadialLog p r z-(h z-h p)) C y := by
  let K:=C∩sphere p ρ
  have kc:IsCompact K:=(isCompact_sphere p ρ).inter_left closed
  have gap:∃δ>0,∀q∈K,δ≤h q-h p:=by
    by_cases ne:K.Nonempty
    · obtain ⟨m,mK,low⟩:=kc.exists_isMinOn ne cont.continuousOn
      exact ⟨h m-h p,sub_pos.mpr (rim m mK),fun q qK=>sub_le_sub_right (low qK) _⟩
    · exact ⟨1,zero_lt_one,fun q qK=>False.elim (ne ⟨q,qK⟩)⟩
  obtain ⟨δ,dp,bound⟩:=gap
  have close:∀ᶠ z in 𝓝 p,h z<h p+δ/3:=
    cont.continuousAt.eventually_lt_const (by linarith)
  obtain ⟨w,⟨inside,height⟩,wc,wn⟩:=mem_closure_iff_nhds.mp acc _ (inter_mem (ball_mem_nhds p rp) (show {z|h z<h p+δ/3}∈𝓝 p from close))
  change h w<h p+δ/3 at height
  have distp:0<‖w-p‖:=norm_pos_iff.mpr (sub_ne_zero.mpr (show w≠p from wn))
  let m:=Real.log (‖w-p‖^2)
  let ε:=δ/(3*(|m|+1))
  have ep:0<ε:=div_pos dp (by positivity)
  have cost:ε*(3*(|m|+1))=δ:=div_mul_cancel₀ _ (by positivity)
  have low: -(δ/3)<ε*m:=by
    have bd:=mul_le_mul_of_nonneg_left (neg_abs_le m) ep.le
    nlinarith only [cost,bd,ep]
  let r:=Real.exp (-δ/ε)/2
  have rpos:0<r:=by dsimp [r];positivity
  have neg: -δ/ε<0:=div_neg_of_neg_of_pos (neg_lt_zero.mpr dp) ep
  have rhalf:r≤1/2:=div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr neg.le) (by norm_num)
  have rlog:Real.log (r^2)< -δ/ε:=by
    apply (Real.log_lt_iff_lt_exp (sq_pos_of_pos rpos)).mpr
    have rr:r^2≤r:=by nlinarith [mul_nonneg rpos.le (by linarith:0≤1-r)]
    exact rr.trans_lt (half_lt_self (Real.exp_pos _))
  let F:=fun z:E3=>ε*physicalRadialLog p r z-(h z-h p)
  have cf:Continuous F:=(continuous_const.mul (physicalRadialLog_smooth p rpos).continuous).sub (cont.sub continuous_const)
  have logEq(z:E3):physicalRadialLog p r z=Real.log (r^2+‖z-p‖^2):=by rw [physicalRadialLog,real_inner_self_eq_norm_sq]
  have atp:F p< -δ:=by
    have pr:=mul_lt_mul_of_pos_left rlog ep
    have eq:ε*(-δ/ε)= -δ:=by field_simp
    simpa only [F,logEq,sub_self,norm_zero,zero_pow (by norm_num:2≠0),add_zero,sub_zero,eq] using pr
  have atw: -(2*δ/3)<F w:=by
    have logle:m≤physicalRadialLog p r w:=by
      rw [logEq];exact Real.log_le_log (sq_pos_of_pos distp) (le_add_of_nonneg_left (sq_nonneg r))
    have b:=mul_le_mul_of_nonneg_left logle ep.le
    dsimp only [F];linarith
  have outer:∀q∈K,F q≤ -δ:=by
    intro q qK
    have norm:‖q-p‖=ρ:=by simpa only [mem_sphere,dist_eq_norm] using qK.2
    have normSmall:r^2+ρ^2≤1:=by
      nlinarith [sq_nonneg (1/2-r),sq_nonneg (1/2-ρ),mul_nonneg rpos.le (by linarith:0≤1/2-r),mul_nonneg rp.le (by linarith:0≤1/2-ρ)]
    have ln:physicalRadialLog p r q≤0:=by rw [logEq,norm];exact Real.log_nonpos (by positivity) normSmall
    exact (sub_le_sub (mul_nonpos_of_nonneg_of_nonpos ep.le ln) (bound q qK)).trans_eq (zero_sub _)
  let B:=C∩closedBall p ρ
  have bw:w∈B:=⟨wc,ball_subset_closedBall inside⟩
  obtain ⟨y,yb,mx⟩:=((isCompact_closedBall p ρ).inter_left closed).exists_isMaxOn ⟨w,bw⟩ cf.continuousOn
  have fy:F w≤F y:=mx bw
  have ny:y≠p:=by rintro rfl;linarith
  have ib:y∈ball p ρ:=by
    by_contra notin
    have sphereY:y∈sphere p ρ:=le_antisymm yb.2 (le_of_not_gt notin)
    have val:=outer y ⟨yb.1,sphereY⟩
    linarith
  refine ⟨ε,r,ep,rpos,y,⟨yb.1,ib⟩,ny,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ib)] with z zc zi
  exact mx ⟨zc,ball_subset_closedBall zi⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.punctured_height_minimum_gives_regularized_log_maximum
