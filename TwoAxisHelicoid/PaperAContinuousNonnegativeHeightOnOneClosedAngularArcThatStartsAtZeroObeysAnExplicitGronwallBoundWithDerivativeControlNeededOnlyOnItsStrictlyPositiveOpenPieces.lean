import TwoAxisHelicoid.PaperRadialExponentialFluxBound
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology
theorem a_continuous_nonnegative_height_starting_at_zero_on_a_complete_angular_arc_is_bounded_by_the_same_gronwall_factor_even_when_only_its_strictly_positive_portions_have_derivatives
    (f:ℝ→ℝ){A K:ℝ}(ap:0≤A)(kp:0<K)(cont:ContinuousOn f (Icc 0 1))(zero:f 0=0)(nonneg:∀t∈Icc 0 1,0≤f t)
    (vel:∀t∈Ioo 0 1,0<f t→DifferentiableAt ℝ f t ∧ deriv f t≤A+K*f t):
    f 1≤(A/K)*Real.exp K:=by
  let Z:={t:unitInterval|f t.val=0}
  have closed:IsClosed Z:=isClosed_eq (continuousOn_iff_continuous_domRestrict.mp cont) continuous_const
  have init:(0:unitInterval)∈Z:=zero
  obtain ⟨l,hl,last⟩:=closed.isCompact.exists_isMaxOn (Set.nonempty_of_mem init) continuous_subtype_val.continuousOn
  have zl:f l.val=0:=hl
  have positive(t:ℝ)(ht:t∈Ioo l.val 1):0<f t:=by
    have t0:0<t:=l.property.1.trans_lt ht.1
    have nn:=nonneg t ⟨t0.le,ht.2.le⟩
    apply lt_of_le_of_ne nn
    intro bad
    let u:unitInterval:=⟨t,t0.le,ht.2.le⟩
    have hu:u∈Z:=bad.symm
    exact ht.1.not_ge (last hu)
  let g(t:ℝ):=(f t+A/K)*Real.exp (-K*t)
  have c:ContinuousOn g (Icc l.val 1):=(cont.mono (Icc_subset_Icc_left l.property.1)).add continuousOn_const |>.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have jet(t:ℝ)(ht:t∈Ioo l.val 1):HasDerivAt g ((deriv f t-K*(f t+A/K))*Real.exp (-K*t)) t:=by
    have v:=vel t ⟨l.property.1.trans_lt ht.1,ht.2⟩ (positive _ ht)
    have ex:HasDerivAt (fun u:ℝ=>Real.exp (-K*u)) (Real.exp (-K*t)*(-K)) t:=by simpa using ((hasDerivAt_id t).const_mul (-K)).exp
    convert (v.1.hasDerivAt.add_const (A/K)).mul ex using 1;ring
  have mon:AntitoneOn g (Icc l.val 1):=by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..) c
    · intro t ht
      exact (jet t (by simpa only [interior_Icc] using ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hi:t∈Ioo l.val 1:=by simpa only [interior_Icc] using ht
      rw [(jet t hi).deriv]
      apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
      have b:=(vel t ⟨l.property.1.trans_lt hi.1,hi.2⟩ (positive _ hi)).2
      have eq:K*(f t+A/K)=K*f t+A:=by field_simp
      linarith only [eq,b]
  have lo:=mon (left_mem_Icc.mpr l.property.2) (right_mem_Icc.mpr l.property.2) l.property.2
  change (f 1+A/K)*Real.exp (-K*1)≤(f l.val+A/K)*Real.exp (-K*l.val) at lo
  rw [zl,zero_add,mul_one,Real.exp_neg] at lo
  have bk:Real.exp (-K*l.val)≤1:=Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr kp.le) l.property.1)
  have d0:0≤A/K:=div_nonneg ap kp.le
  have bound:=lo.trans ((mul_le_mul_of_nonneg_left bk d0).trans_eq (mul_one _))
  have got:f 1+A/K≤(A/K)*Real.exp K:=(div_le_iff₀ (Real.exp_pos K)).mp (by simpa only [div_eq_mul_inv] using bound)
  linarith only [got,d0]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_continuous_nonnegative_height_starting_at_zero_on_a_complete_angular_arc_is_bounded_by_the_same_gronwall_factor_even_when_only_its_strictly_positive_portions_have_derivatives
