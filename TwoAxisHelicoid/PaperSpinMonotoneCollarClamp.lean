import TwoAxisHelicoid.PaperSpinUniformScaledDiskCutoff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Interval
theorem spinCollar_monotone_clamp {a:ℝ} (ap:0<a):∃g:ℝ→ℝ,ContDiff ℝ ∞ g ∧
    (∀x,|g x|≤a) ∧ (∀x,0≤deriv g x ∧ deriv g x≤1) ∧ (∀x,|x|≤a/2→g x=x) ∧
    (∀x,a≤|x|→deriv g x=0) := by
  let b:ContDiffBump (0:ℝ):=⟨a/2,a,by linarith,by linarith⟩
  let g (x:ℝ):=∫ t in (0:ℝ)..x,b t
  have dg (x:ℝ):HasDerivAt g (b x) x:=intervalIntegral.integral_hasDerivAt_right
    (b.continuous.intervalIntegrable (μ:=volume) 0 x) b.continuous.stronglyMeasurable.stronglyMeasurableAtFilter b.continuous.continuousAt
  have de:deriv g=(b:ℝ→ℝ):=funext (fun x=>(dg x).deriv)
  have sm:ContDiff ℝ ∞ g:=contDiff_infty_iff_deriv.mpr ⟨fun x=>(dg x).differentiableAt,de ▸ b.contDiff⟩
  have size (x:ℝ):|g x|≤|x|:=by
    have ineq:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=x) (C:=1) (f:=(b:ℝ→ℝ))
      (fun _ _=>by rw [Real.norm_eq_abs,abs_of_nonneg b.nonneg];exact b.le_one)
    simpa only [Real.norm_eq_abs,sub_zero,one_mul] using ineq
  have vanish (x:ℝ) (h:a≤|x|):b x=0:=b.zero_of_le_dist (by simpa only [dist_zero_right,Real.norm_eq_abs] using h)
  have equal (u v:ℝ) (far:∀x∈uIcc u v,a≤|x|):g u=g v:=by
    have ez:(∫x in u..v,b x)=0:=by
      rw [show (∫x in u..v,b x)=∫_ in u..v,(0:ℝ) from intervalIntegral.integral_congr (fun x hx=>vanish x (far x hx))]
      simp
    have add:=intervalIntegral.integral_add_adjacent_intervals (b.continuous.intervalIntegrable (μ:=volume) 0 u) (b.continuous.intervalIntegrable (μ:=volume) u v)
    rw [ez,add_zero] at add;exact add
  have bound (x:ℝ):|g x|≤a:=by
    rcases lt_or_ge x (-a) with low|lo
    · have eq:=equal x (-a) (fun v hv=>by rw [uIcc_of_le low.le] at hv;exact (le_abs_self (-v)).trans_eq (abs_neg v) |>.trans' (by linarith [hv.2]))
      rw [eq];simpa only [abs_neg,abs_of_pos ap] using size (-a)
    · rcases le_or_gt x a with hi|hi
      · exact (size x).trans (abs_le.mpr ⟨lo,hi⟩)
      · have eq:=equal x a (fun v hv=>by rw [uIcc_of_ge hi.le] at hv;exact hv.1.trans (le_abs_self _))
        rw [eq];simpa only [abs_of_pos ap] using size a
  refine ⟨g,sm,bound,fun x=>de ▸ ⟨b.nonneg,b.le_one⟩,?_,fun x h=>de ▸ vanish x h⟩
  intro x small
  have g1:(∫v in (0:ℝ)..x,b v)=∫ _ in (0:ℝ)..x,(1:ℝ):=by
    apply intervalIntegral.integral_congr
    intro v hv
    apply b.one_of_mem_closedBall
    rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs]
    rcases le_total 0 x with h|h
    · rw [uIcc_of_le h] at hv;rw [abs_of_nonneg hv.1]
      exact hv.2.trans ((abs_of_nonneg h) ▸ small)
    · rw [uIcc_of_ge h] at hv;rw [abs_of_nonpos hv.2]
      exact (neg_le_neg hv.1).trans ((abs_of_nonpos h) ▸ small)
  change (∫v in (0:ℝ)..x,b v)=x
  rw [g1];simp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCollar_monotone_clamp
