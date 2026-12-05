import TwoAxisHelicoid.RectangleIntermediateValue
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
/-- Join the two actual transformed axis tails by a bounded interior chord.
Outside the smaller disk every point of the resulting barrier is literally
on one of the two supplied tails. -/
theorem join_two_actual_tails_by_interior_disk_chord (h:ℝ→ℂ) {T:ℝ} (tp:0<T)
    (left:ContinuousOn h (Iic (-T))) (right:ContinuousOn h (Ici T))
    (lo:Tendsto h atBot (𝓝 (-1))) (hi:Tendsto h atTop (𝓝 1))
    (small:∀t:ℝ,t≤ -T ∨ T≤t→‖h t‖<1):
    ∃F:ℝ→ℂ,Continuous F ∧ Tendsto F atBot (𝓝 (-1)) ∧ Tendsto F atTop (𝓝 1) ∧
      (∀t,‖F t‖<1) ∧ ∃b:ℝ,b<1 ∧ ∀t:ℝ,‖F t‖≤b ∨ ∃s:ℝ,(s≤ -T ∨ T≤s) ∧ F t=h s:=by
  let L:=fun t:ℝ=>h (min t (-T))
  let R:=fun t:ℝ=>h (max t T)
  let u:=fun t:ℝ=>max 0 (min 1 ((t+T)/(2*T)))
  have cu:Continuous u:=continuous_const.max (continuous_const.min ((continuous_id.add continuous_const).div_const _))
  have cL:Continuous L:=left.comp_continuous (continuous_id.min continuous_const) (fun t=>show min t (-T) ≤ -T from min_le_right t (-T))
  have cR:Continuous R:=right.comp_continuous (continuous_id.max continuous_const) (fun t=>show T ≤ max t T from le_max_right t T)
  have u0(t:ℝ):0≤u t:=le_max_left _ _
  have u1(t:ℝ):u t≤1:=max_le zero_le_one (min_le_left _ _)
  let F:=fun t:ℝ=>(1-u t) • L t+u t • R t
  have cf:Continuous F:=((continuous_const.sub cu).smul cL).add (cu.smul cR)
  have low(t:ℝ)(ht:t≤ -T):F t=h t:=by
    have w:u t=0:=max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
    simp [F,w,L,min_eq_left ht]
  have high(t:ℝ)(ht:T≤t):F t=h t:=by
    have v:1≤(t+T)/(2*T):=(le_div_iff₀ (by positivity)).mpr (by linarith)
    have w:u t=1:=by simp [u,min_eq_left v]
    simp [F,w,R,max_eq_left ht]
  have est(t:ℝ):‖F t‖≤(1-u t)*‖L t‖+u t*‖R t‖:=by
    simpa only [F,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (u1 t)),abs_of_nonneg (u0 t)] using
      norm_add_le ((1-u t) • L t) (u t • R t)
  have normF(t:ℝ):‖F t‖<1:=by
    let b:=max ‖L t‖ ‖R t‖
    have bound:b<1:=max_lt (small _ (Or.inl (min_le_right _ _))) (small _ (Or.inr (le_max_right _ _)))
    have el:0≤1-u t:=sub_nonneg.mpr (u1 _)
    have e₁:=mul_le_mul_of_nonneg_left (le_max_left ‖L t‖ ‖R t‖) el
    have e₂:=mul_le_mul_of_nonneg_left (le_max_right ‖L t‖ ‖R t‖) (u0 t)
    change max ‖L t‖ ‖R t‖<1 at bound
    nlinarith only [est t,e₁,e₂,bound]
  let b:=max ‖h (-T)‖ ‖h T‖
  refine ⟨F,cf,lo.congr' ((eventually_le_atBot (-T)).mono fun t ht=>(low t ht).symm),
    hi.congr' ((eventually_ge_atTop T).mono fun t ht=>(high t ht).symm),normF,b,
    max_lt (small _ (Or.inl le_rfl)) (small _ (Or.inr le_rfl)),?_⟩
  intro t
  by_cases l:t≤ -T
  · exact Or.inr ⟨t,Or.inl l,low t l⟩
  by_cases r:T≤t
  · exact Or.inr ⟨t,Or.inr r,high t r⟩
  left
  have el:=est t
  rw [show L t=h (-T) from congrArg h (min_eq_right (le_of_not_ge l)),show R t=h T from congrArg h (max_eq_right (le_of_not_ge r))] at el
  have e₁:=mul_le_mul_of_nonneg_left (le_max_left ‖h (-T)‖ ‖h T‖) (sub_nonneg.mpr (u1 t))
  have e₂:=mul_le_mul_of_nonneg_left (le_max_right ‖h (-T)‖ ‖h T‖) (u0 t)
  dsimp [b]
  nlinarith only [el,e₁,e₂]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.join_two_actual_tails_by_interior_disk_chord
