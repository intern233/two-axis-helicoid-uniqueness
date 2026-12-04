import TwoAxisHelicoid.PaperLogTraceBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Real Filter Topology MeasureTheory
open scoped Topology ContDiff

theorem logAngularSpeedSq_compact_bound {ι:Type} [Fintype ι] (p:ι→ℂ) {K:Set ℂ} (c:IsCompact K)
    (away:∀ z∈K,∀i,z≠p i) (V:ℂ) : ∃ B:ℝ,0≤B ∧ ∀ z∈K,(∑ i,(logAngularSpeed p z V i)^2)≤B := by
  let f:=fun z:ℂ=>∑ i,(logAngularSpeed p z V i)^2
  have hc:ContinuousOn f K := by
    apply continuousOn_finsetSum
    intro i _
    apply ContinuousOn.pow
    unfold logAngularSpeed
    have d:ContinuousOn (fun z:ℂ=>V/(z-p i)) K:=
      continuousOn_const.div (continuousOn_id.sub continuousOn_const) (fun z hz=>sub_ne_zero.mpr (away z hz i))
    exact (Complex.continuous_im.comp_continuousOn d).div_const _
  obtain ⟨B,hB⟩:=(c.image_of_continuousOn hc).isBounded.subset_closedBall (0:ℝ)
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro z hz
  have h:=mem_closedBall_zero_iff.mp (hB (mem_image_of_mem f hz))
  exact (Real.le_norm_self _).trans (h.trans (le_max_left _ _))

/-- For compact tests supported away from the punctures, the nonnegative
total error in the integral is O(n⁻²), with no smoothness assumption
on the potential and no choice of logarithm branch. -/
theorem compact_log_trace_integral_error {ι:Type} [Fintype ι] [DecidableEq ι]
    (p:ι→ℂ) (φ:ℂ→ℝ) (sf:Continuous φ) (cp:HasCompactSupport φ)
    (away:∀z∈tsupport φ,∀i,z≠p i) (V:ℂ) :
    ∃ M:ℝ,0≤M ∧ ∀ (n:ℕ) [NeZero n],
      Integrable (fun z=>φ z^2*deckLogTraceError p n z V) ∧
      0≤∫ z,φ z^2*deckLogTraceError p n z V ∧
      (∫ z,φ z^2*deckLogTraceError p n z V)≤M/(n:ℝ)^2 := by
  obtain ⟨C,C0,bnd⟩:=deckLogTraceError_bound
  obtain ⟨B,B0,hB⟩:=logAngularSpeedSq_compact_bound p cp away V
  let A:ℝ:=Fintype.card ι*C*B
  have A0:0≤A:=by dsimp [A];positivity
  have compactSq:HasCompactSupport (fun z=>φ z^2):=cp.comp_left (g:=fun t:ℝ=>t^2) (by norm_num)
  have integ:Integrable (fun z=>φ z^2):=(sf.pow 2).integrable_of_hasCompactSupport compactSq
  have sq0:0≤∫ z,φ z^2:=integral_nonneg (fun z=>sq_nonneg _)
  refine ⟨A*(∫ z,φ z^2),mul_nonneg A0 sq0,?_⟩
  intro n nn
  have nn0:0<(n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have pos (z:ℂ):0≤φ z^2*deckLogTraceError p n z V:=mul_nonneg (sq_nonneg _) (deckLogTraceError_nonnegative p n z V)
  have bound (z:ℂ):φ z^2*deckLogTraceError p n z V≤(A/(n:ℝ)^2)*φ z^2 := by
    by_cases inside:z∈tsupport φ
    · have H:deckLogTraceError p n z V≤A/(n:ℝ)^2:=
        (bnd p n z V).trans ((mul_le_mul_of_nonneg_left (hB z inside) (by positivity)).trans_eq (by dsimp [A];ring))
      rw [mul_comm (φ z^2)]
      exact mul_le_mul_of_nonneg_right H (sq_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport inside]
  have major:=integ.const_mul (A/(n:ℝ)^2)
  have itg:Integrable (fun z=>φ z^2*deckLogTraceError p n z V):=
    major.mono' (((sf.pow 2).measurable.mul (deckLogTraceError_measurable p n V)).aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun z=>by simpa only [Real.norm_eq_abs,abs_of_nonneg (pos z)] using bound z))
  refine ⟨itg,integral_nonneg pos,?_⟩
  calc
    _ ≤ ∫ z,(A/(n:ℝ)^2)*φ z^2 := integral_mono itg major bound
    _ = _ := by rw [integral_const_mul];ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_log_trace_integral_error
