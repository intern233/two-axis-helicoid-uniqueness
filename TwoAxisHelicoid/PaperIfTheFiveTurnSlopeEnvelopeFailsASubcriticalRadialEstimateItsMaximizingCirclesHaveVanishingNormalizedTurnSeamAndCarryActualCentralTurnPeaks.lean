import TwoAxisHelicoid.PaperTheSupremumOfTheTrueSlopeOnAClosedFiveTurnCircleIsBoundedByItsCentralTurnAndTwoGenuineMaterialSeamJumps
import TwoAxisHelicoid.PaperFailureOfSubcriticalAbsoluteDecayOfABoundedPhysicalGaussProfileSelectsDeepActualRadialMarksWithUniformForwardBoundsAndStrictlySubunitInwardGrowth
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Metric Topology
open scoped Topology

theorem failure_of_subcritical_decay_selects_true_central_turn_peaks_with_a_common_forward_slope_bound_and_negligible_normalized_seam
    (P : ℝ→ℝ→ℂ){k β S M:ℝ}(kp:0<k)(bp:0<β)(slow:β≤3/4)(sp:0≤S)
    (size:∀x≥0,∀t∈Icc (-2*k) (3*k),‖P x t‖≤M)
    (flat:∀v>0,∃R≥0,∀x≥R,∀t∈Icc (-2*k) (3*k),‖P x t‖≤v)
    (jump:∀x≥0,∀t∈Icc (-2*k) (2*k),‖P x (t+k)-P x t‖≤S*Real.exp (-(3/4)*x))
    (bad:¬BddAbove {v:ℝ|∃x≥0,∃t∈Icc (-2*k) (3*k),v=‖P x t‖*Real.exp (β*x)}):
    ∃ x b:ℕ→ℝ,(∀i,0≤x i ∧ 0<b i) ∧ Tendsto x atTop atTop ∧
      Tendsto b atTop (𝓝 0) ∧ Tendsto (fun i=>S*Real.exp (-(3/4)*x i)/b i) atTop (𝓝 0) ∧
      (∀i,∀y≥0,∀t∈Icc (-2*k) (3*k),‖P y t‖≤2*b i*Real.exp (β*max (x i-y) 0)) ∧
      ∀ᶠ i in atTop,∃t∈Icc 0 k,b i≤2*‖P (x i) t‖:=by
  classical
  let J:=Icc (-2*k) (3*k)
  let E:=fun x=> (fun t=>‖P x t‖) '' J
  let g:=fun x=>sSup (E x)
  have zJ:(0:ℝ)∈J:=⟨by linarith,by linarith⟩
  have ne (x:ℝ):(E x).Nonempty:=⟨_,⟨0,zJ,rfl⟩⟩
  have upper (x:ℝ)(hx:0≤x):BddAbove (E x):=⟨M,by rintro _ ⟨t,ht,rfl⟩;exact size x hx t ht⟩
  have bound (x:ℝ)(hx:0≤x)(t:ℝ)(ht:t∈J):‖P x t‖≤g x:=le_csSup (upper x hx) ⟨t,ht,rfl⟩
  have nn (x:ℝ)(hx:0≤x):0≤g x:=(norm_nonneg _).trans (bound x hx 0 zJ)
  have cap (x:ℝ)(hx:0≤x):g x≤M:=csSup_le (ne x) (by rintro _ ⟨t,ht,rfl⟩;exact size x hx t ht)
  have gb:¬BddAbove ((fun x:ℝ=>g x*Real.exp (β*x)) '' Ici 0):=by
    rintro ⟨D,hd⟩
    apply bad
    refine ⟨D,?_⟩
    rintro _ ⟨x,hx,t,ht,rfl⟩
    exact (mul_le_mul_of_nonneg_right (bound x hx t ht) (Real.exp_pos _).le).trans (hd ⟨x,hx,rfl⟩)
  obtain ⟨x,xp,xt,weight,all⟩:=failure_of_a_subcritical_radial_decay_bound_selects_deep_positive_physical_marks_having_one_forward_bound_and_an_inward_exponential_bound_at_the_same_rate g bp nn cap gb
  let b:=fun i=>g (x i)
  have bpos(i:ℕ):0<b i:=(xp i).2
  have decay:Tendsto b atTop (𝓝 0):=by
    rw [Metric.tendsto_nhds]
    intro v vp
    obtain ⟨R,_,hr⟩:=flat (v/2) (by positivity)
    filter_upwards [xt.eventually_ge_atTop R] with i hi
    rw [Real.dist_eq,sub_zero,abs_of_pos (bpos i)]
    exact (csSup_le (ne (x i)) (by rintro _ ⟨t,ht,rfl⟩;exact hr _ hi t ht)).trans_lt (by linarith)
  have inv:Tendsto (fun i=>(b i*Real.exp (β*x i))⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp weight
  have seam0:Tendsto (fun i=>S*Real.exp (-(3/4)*x i)/b i) atTop (𝓝 0):=by
    apply squeeze_zero (fun i=>by positivity [bpos i]) _ (show Tendsto (fun i=>S*(b i*Real.exp (β*x i))⁻¹) atTop (𝓝 0) by simpa using inv.const_mul S)
    intro i
    have ex:Real.exp (-(3/4)*x i)≤Real.exp (-(β*x i)):=Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right slow (xp i).1])
    rw [Real.exp_neg] at ex
    rw [mul_inv_rev,div_eq_mul_inv,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ex (inv_nonneg.mpr (bpos i).le)) sp
  refine ⟨x,b,xp,xt,decay,seam0,fun i y hy t ht=>(bound y hy t ht).trans (all i y hy),?_⟩
  filter_upwards [(tendsto_order.mp seam0).2 (1/8) (by norm_num)] with i hi
  obtain ⟨_,⟨t,ht,rfl⟩,hit⟩:=exists_lt_of_lt_csSup (ne (x i)) (show 3*b i/4<g (x i) by change 3*b i/4<b i;linarith only [bpos i])
  obtain ⟨s,hs,close⟩:=every_mark_on_five_turns_lies_within_two_actual_turn_jumps_of_a_mark_on_the_central_turn (P (x i)) kp (mul_nonneg sp (Real.exp_pos _).le) (jump _ (xp i).1) t ht
  have cmp:‖P (x i) t‖-‖P (x i) s‖≤2*(S*Real.exp (-(3/4)*x i)):=(norm_sub_norm_le _ _).trans close
  have tiny:=(div_lt_iff₀ (bpos i)).mp hi
  exact ⟨s,hs,by linarith only [hit,cmp,tiny]⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.failure_of_subcritical_decay_selects_true_central_turn_peaks_with_a_common_forward_slope_bound_and_negligible_normalized_seam
