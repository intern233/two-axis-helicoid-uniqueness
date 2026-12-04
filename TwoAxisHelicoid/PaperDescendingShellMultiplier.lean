import TwoAxisHelicoid.PaperOriginalShellCompactification
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology MeasureTheory
open scoped ContDiff

/-- A descending smooth test with derivative minus one on a unit shell and globally bounded
amplitude independent of the shell position. -/
theorem exists_descending_shell_multiplier :
    ∃ C:ℝ,0≤C ∧ ∀ n:ℕ,∃ F:ℝ→ℝ,ContDiff ℝ ∞ F ∧
      (∀t,0≤F t ∧ F t≤C) ∧ (∀t,0≤-deriv F t) ∧
      (∀t,(n:ℝ)≤t→t<(n:ℝ)+1→-deriv F t=1) ∧ (∀t,(n:ℝ)+2≤t→F t=0):=by
  let b:ContDiffBump (0:ℝ):=default
  let P:=fun s:ℝ=>∫ t in s..2,b t
  have db(s:ℝ):HasDerivAt P (-b s) s:=
    intervalIntegral.integral_hasDerivAt_left (b.continuous.intervalIntegrable _ _) b.continuous.stronglyMeasurable.stronglyMeasurableAtFilter b.continuous.continuousAt
  have smooth:ContDiff ℝ ∞ P:=by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun s=>(db s).differentiableAt,?_⟩
    rw [show deriv P=(fun s=>-b s) from funext fun s=>(db s).deriv]
    exact b.contDiff.neg
  have zero(s:ℝ)(h:2 ≤ s):P s=0:=by
    dsimp only [P]
    rw [intervalIntegral.integral_of_ge h]
    have van:∀ t∈Ioc (2:ℝ) s,b t=0:=by
      intro t ht
      apply b.zero_of_le_dist
      rw [dist_zero_right,Real.norm_eq_abs]
      exact (show b.rOut≤t from ht.1.le).trans (le_abs_self t)
    rw [setIntegral_congr_fun measurableSet_Ioc van]
    simp
  have int:Integrable (fun s=>b s):=b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  let C:=∫t:ℝ,b t
  have non:0≤C:=integral_nonneg (fun t=>b.nonneg' t)
  have bd(s:ℝ):0≤P s ∧ P s≤C:=by
    by_cases h:s≤2
    · refine ⟨intervalIntegral.integral_nonneg_of_forall h (fun t=>b.nonneg' t),?_⟩
      dsimp only [P];rw [intervalIntegral.integral_of_le h]
      exact setIntegral_le_integral int (Eventually.of_forall (fun t=>b.nonneg' t))
    · rw [zero s (le_of_not_ge h)];exact ⟨le_rfl,non⟩
  refine ⟨C,non,fun n=>?_⟩
  let G:=fun t:ℝ=>t-(n:ℝ)
  have dg(t:ℝ):HasDerivAt G 1 t:=(hasDerivAt_id t).sub_const (n:ℝ)
  have dv(t:ℝ):deriv (P ∘ G) t= -b (G t):=by simpa using ((db _).comp t (dg t)).deriv
  refine ⟨P ∘ G,smooth.comp (contDiff_id.sub contDiff_const),fun t=>bd _,fun t=>by simpa only [dv,neg_neg] using b.nonneg' (G t),?_,?_⟩
  · intro t ht hu
    rw [dv,neg_neg]
    apply b.one_of_mem_closedBall
    change dist (t-(n:ℝ)) 0≤1
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht)];linarith
  · intro t ht;exact zero _ (by dsimp [G];linarith)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.exists_descending_shell_multiplier
