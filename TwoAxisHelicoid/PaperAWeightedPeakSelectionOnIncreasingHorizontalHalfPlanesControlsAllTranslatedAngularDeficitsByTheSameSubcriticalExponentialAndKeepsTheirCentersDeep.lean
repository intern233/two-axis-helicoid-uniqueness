import TwoAxisHelicoid.PaperTheTrueAngularDerivativeOfAnySequenceOfActualOrderedHolomorphicHeightsAgreesAsymptoticallyWithItsFullTurnAverageWheneverItsNormalizedDeficitHasStrictlySubcriticalRadialGrowth
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Metric Topology
open scoped Topology
theorem bounded_weighted_angular_deficits_with_vanishing_near_boundary_weight_have_true_deep_selected_peaks_and_a_single_relative_subcritical_exponential_bound_around_each_selected_peak
    {ι:Type*}{l:Filter ι}(p:ℂ→ℝ)(s:ι→ℂ){θ c:ℝ}(tp:0≤θ)(cp:0<c)(domain:∀i,1≤(s i).re)(positive:∀i,c≤p (s i))
    (bounded:∀i,BddAbove ((fun z:ℂ=>p z*Real.exp (-θ*dist z (s i))) '' {z:ℂ|1≤z.re}))
    (boundary:∀M:ℝ,∀ᶠ i in l,∀z:ℂ,1≤z.re → z.re≤M → p z*Real.exp (-θ*dist z (s i))<c/2):
    ∃w:ι→ℂ,(∀i,1≤(w i).re ∧ c/2<p (w i)) ∧ Tendsto (fun i=>(w i).re) l atTop ∧
        ∀(i:ι)(z:ℂ),1≤z.re → p z ≤ 2*p (w i)*Real.exp (θ*dist z (w i)):=by
  classical
  let f(i:ι)(z:ℂ):=p z*Real.exp (-θ*dist z (s i))
  let E(i:ι):=f i '' {z:ℂ|1≤z.re}
  have witness(i:ι):p (s i)∈E i:=⟨s i,domain i,by simp [f]⟩
  have large(i:ι):c ≤ sSup (E i):=(positive i).trans (le_csSup (bounded i) (witness i))
  have each(i:ι):∃w:ℂ,1≤w.re ∧ sSup (E i)/2 < f i w:=by
    obtain ⟨a,⟨w,hw,eq⟩,hit⟩:=exists_lt_of_lt_csSup ⟨_,witness i⟩ (half_lt_self (cp.trans_le (large i)))
    exact ⟨w,hw,eq ▸ hit⟩
  choose w dom peak using each
  have pw(i:ι):c/2 < f i (w i):=(div_le_div_of_nonneg_right (large i) (by norm_num)).trans_lt (peak i)
  have wp(i:ι):0<p (w i):=by
    have n:= (half_pos cp).trans (pw i)
    exact pos_of_mul_pos_left n (Real.exp_pos _).le
  refine ⟨w,fun i=>⟨dom i,?_⟩,?_,?_⟩
  · refine (pw i).trans_le (mul_le_of_le_one_right (wp i).le (Real.exp_le_one_iff.mpr ?_))
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr tp) dist_nonneg
  · apply Filter.tendsto_atTop.mpr
    intro M
    filter_upwards [boundary M] with i small
    by_contra! low
    exact (lt_asymm (pw i) (small (w i) (dom i) low.le))
  · intro i z hz
    have x:=le_csSup (bounded i) (show f i z∈E i from ⟨z,hz,rfl⟩)
    have q:f i z ≤ 2*f i (w i):=by linarith only [x,peak i]
    have q':p z ≤ 2*p (w i)*Real.exp (θ*(dist z (s i)-dist (w i) (s i))):=by
      have nz:0<Real.exp (θ*dist z (s i)):=Real.exp_pos _
      calc p z=f i z*Real.exp (θ*dist z (s i)):=by simp only [f,mul_assoc,←Real.exp_add];rw [show -θ*dist z (s i)+θ*dist z (s i)=0 by ring,Real.exp_zero,mul_one]
           _≤(2*f i (w i))*Real.exp (θ*dist z (s i)):=mul_le_mul_of_nonneg_right q nz.le
           _=_:=by dsimp only [f];rw [←mul_assoc (2:ℝ) (p (w i)),mul_assoc,←Real.exp_add];congr 2;ring
    have d:dist z (s i)-dist (w i) (s i)≤dist z (w i):=sub_le_iff_le_add.mpr (dist_triangle _ _ _)
    exact q'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left d tp)) (mul_nonneg (by norm_num) (wp i).le))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.bounded_weighted_angular_deficits_with_vanishing_near_boundary_weight_have_true_deep_selected_peaks_and_a_single_relative_subcritical_exponential_bound_around_each_selected_peak
