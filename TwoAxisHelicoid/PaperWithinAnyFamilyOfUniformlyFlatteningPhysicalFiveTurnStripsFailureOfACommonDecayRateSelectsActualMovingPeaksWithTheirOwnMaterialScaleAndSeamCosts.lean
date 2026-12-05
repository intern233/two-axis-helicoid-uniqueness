import TwoAxisHelicoid.PaperIfTheFiveTurnSlopeEnvelopeFailsASubcriticalRadialEstimateItsMaximizingCirclesHaveVanishingNormalizedTurnSeamAndCarryActualCentralTurnPeaks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Metric Topology
open scoped Topology

theorem failure_of_a_radial_bound_relative_to_each_members_own_physical_charge_selects_joint_subcritical_peaks_whose_actual_unnormalized_slopes_go_to_zero
    {ι:Type*}(j₀:ι)(P:ι→ℝ→ℝ→ℂ)(D S:ι→ℝ){k β:ℝ}(kp:0<k)(bp:0<β)(slow:β≤3/4)
    (dp:∀j,0<D j)(sp:∀j,0≤S j)(sd:∀j,S j≤D j)
    (size:∀j x,0≤x→∀t∈Icc (-2*k) (3*k),‖P j x t‖≤D j)
    (flat:∀v>0,∃R≥0,∀j x,x≥R→∀t∈Icc (-2*k) (3*k),‖P j x t‖≤v)
    (jump:∀j x,0≤x→∀t∈Icc (-2*k) (2*k),‖P j x (t+k)-P j x t‖≤S j*Real.exp (-(3/4)*x))
    (bad:¬BddAbove {v:ℝ|∃j x,0≤x ∧ ∃t∈Icc (-2*k) (3*k),v=(‖P j x t‖/D j)*Real.exp (β*x)}):
    ∃(j:ℕ→ι)(x b:ℕ→ℝ),(∀i,0≤x i ∧ 0<b i) ∧ Tendsto x atTop atTop ∧
      Tendsto b atTop (𝓝 0) ∧ Tendsto (fun i=>S (j i)*Real.exp (-(3/4)*x i)/b i) atTop (𝓝 0) ∧
      (∀i,∀y≥0,∀t∈Icc (-2*k) (3*k),‖P (j i) y t‖≤2*b i*Real.exp (β*max (x i-y) 0)) ∧
      ∀ᶠ i in atTop,∃t∈Icc 0 k,b i≤2*‖P (j i) (x i) t‖:=by
  classical
  let J:=Icc (-2*k) (3*k)
  let E:=fun x:ℝ=>{v:ℝ|∃j,∃t∈J,v=‖P j x t‖/D j}
  let g:=fun x=>sSup (E x)
  have zJ:(0:ℝ)∈J:=⟨by linarith,by linarith⟩
  have ne (x:ℝ):(E x).Nonempty:=⟨_,j₀,0,zJ,rfl⟩
  have common (x:ℝ)(hx:0≤x):∀v∈E x,v≤1:=by
    rintro _ ⟨j,t,ht,rfl⟩
    simpa only [div_le_one (dp j)] using size j x hx t ht
  have point (j:ι)(x:ℝ)(hx:0≤x)(t:ℝ)(ht:t∈J):‖P j x t‖/D j≤g x:=le_csSup ⟨1,common x hx⟩ ⟨j,t,ht,rfl⟩
  have nn (x:ℝ)(hx:0≤x):0≤g x:=(div_nonneg (norm_nonneg _) (dp j₀).le).trans (point j₀ x hx 0 zJ)
  have gb:¬BddAbove ((fun x:ℝ=>g x*Real.exp (β*x)) '' Ici 0):=by
    rintro ⟨L,hl⟩
    apply bad
    refine ⟨L,?_⟩
    rintro _ ⟨j,x,hx,t,ht,rfl⟩
    exact (mul_le_mul_of_nonneg_right (point j x hx t ht) (Real.exp_pos _).le).trans (hl ⟨x,hx,rfl⟩)
  obtain ⟨x,xp,xt,weight,upper⟩:=failure_of_a_subcritical_radial_decay_bound_selects_deep_positive_physical_marks_having_one_forward_bound_and_an_inward_exponential_bound_at_the_same_rate g bp nn (fun x hx=>csSup_le (ne x) (common x hx)) gb
  have chooseMark(i:ℕ):∃j,∃t∈J,3*g (x i)/4<‖P j (x i) t‖/D j:=by
    obtain ⟨_,⟨j,t,ht,rfl⟩,v⟩:=exists_lt_of_lt_csSup (ne (x i)) (show 3*g (x i)/4<g (x i) by linarith only [(xp i).2])
    exact ⟨j,t,ht,v⟩
  choose j t tj mark using chooseMark
  let b:=fun i=>g (x i)*D (j i)
  have bpos (i:ℕ):0<b i:=mul_pos (xp i).2 (dp _)
  have high (i:ℕ):3*b i/4<‖P (j i) (x i) (t i)‖:=by
    have v:=(lt_div_iff₀ (dp _)).mp (mark i)
    dsimp [b]
    linarith only [v]
  have decay:Tendsto b atTop (𝓝 0):=by
    rw [Metric.tendsto_nhds]
    intro v vp
    obtain ⟨R,_,hr⟩:=flat (v/2) (by positivity)
    filter_upwards [xt.eventually_ge_atTop R] with i hi
    rw [Real.dist_eq,sub_zero,abs_of_pos (bpos i)]
    linarith only [hr (j i) _ hi (t i) (tj i),high i,vp]
  have inv:Tendsto (fun i=>(g (x i)*Real.exp (β*x i))⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp weight
  have seam0:Tendsto (fun i=>S (j i)*Real.exp (-(3/4)*x i)/b i) atTop (𝓝 0):=by
    apply squeeze_zero (fun i=>div_nonneg (mul_nonneg (sp _) (Real.exp_pos _).le) (bpos i).le) _ inv
    intro i
    have ex:=Real.exp_le_exp.mpr (show -(3/4)*x i≤ -(β*x i) by nlinarith only [mul_le_mul_of_nonneg_right slow (xp i).1])
    rw [Real.exp_neg] at ex
    rw [div_le_iff₀ (bpos i),mul_inv_rev]
    suffices h':S (j i)*Real.exp (-(3/4)*x i) ≤ (Real.exp (β*x i))⁻¹*D (j i) by
      convert h' using 1
      dsimp [b]
      field_simp [(xp i).2.ne']
    rw [mul_comm ((Real.exp _)⁻¹)]
    exact mul_le_mul (sd _) ex (Real.exp_pos _).le (dp _).le
  refine ⟨j,x,b,fun i=>⟨(xp i).1,bpos i⟩,xt,decay,seam0,?_,?_⟩
  · intro i y hy s hs
    have u:=(div_le_iff₀ (dp _)).mp ((point (j i) y hy s hs).trans (upper i y hy))
    dsimp [b];linarith only [u]
  · filter_upwards [(tendsto_order.mp seam0).2 (1/8) (by norm_num)] with i si
    obtain ⟨s,hs,close⟩:=every_mark_on_five_turns_lies_within_two_actual_turn_jumps_of_a_mark_on_the_central_turn (P (j i) (x i)) kp (mul_nonneg (sp _) (Real.exp_pos _).le) (jump _ _ (xp i).1) (t i) (tj i)
    have v:=(norm_sub_norm_le (P (j i) (x i) (t i)) (P (j i) (x i) s)).trans close
    have small:=(div_lt_iff₀ (bpos i)).mp si
    exact ⟨s,hs,by linarith only [high i,v,small]⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.failure_of_a_radial_bound_relative_to_each_members_own_physical_charge_selects_joint_subcritical_peaks_whose_actual_unnormalized_slopes_go_to_zero
