import TwoAxisHelicoid.CompactParameterCOneIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric MeasureTheory
open scoped Topology Interval ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

theorem spin_compact_parameter_integral_derivative
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {F : E × ℝ→G} (sm : ContDiff ℝ ∞ F) (a b : ℝ) (x:E) :
    HasFDerivAt (fun y:E=>∫ t in a..b, F (y,t))
      (∫ t in a..b, (fderiv ℝ F (x,t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x := by
  let D := fun p : E × ℝ => (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ E ℝ)
  have cd : Continuous D := (sm.continuous_fderiv (by simp)).clm_comp continuous_const
  have sec (w : E) : Continuous (fun t : ℝ => F (w,t)) := sm.continuous.comp (continuous_const.prodMk continuous_id)
  have secD (w : E) : Continuous (fun t : ℝ => D (w,t)) := cd.comp (continuous_const.prodMk continuous_id)
  obtain ⟨M,bound⟩ := ((isCompact_closedBall x 1).prod isCompact_uIcc).exists_bound_of_continuousOn cd.continuousOn
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le'' (F:=fun y t => F (y,t))
    (F':=fun y t => D (y,t)) (bound:=fun _ => M) (ball_mem_nhds x zero_lt_one)
  · exact .of_forall (fun y => (sec y).aestronglyMeasurable)
  · exact (sec x).intervalIntegrable a b
  · exact (secD x).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (measurableSet_uIoc (a:=a) (b:=b))] with t ht
    intro y hy
    exact bound (y,t) ⟨ball_subset_closedBall hy,uIoc_subset_uIcc ht⟩
  · exact intervalIntegrable_const
  · exact .of_forall (fun t y _ => ((sm.differentiable (by simp) (y,t)).hasFDerivAt).comp y
      (hasFDerivAt_prodMk_left y t))

theorem spin_compact_parameter_integral_smooth
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {F : E × ℝ→G} (sm : ContDiff ℝ ∞ F) (a b : ℝ) :
    ContDiff ℝ ∞ (fun x:E=>∫ t in a..b,F (x,t)) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing G with
  | zero =>
    exact (contDiff_one_compact_parameter_integral (sm.of_le (by simp)) a b).of_le (by norm_num)
  | succ n ih =>
    let D := fun p : E × ℝ => (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ E ℝ)
    have sd : ContDiff ℝ ∞ D := (sm.fderiv_right (by simp)).clm_comp contDiff_const
    have der := spin_compact_parameter_integral_derivative sm a b
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x=>(der x).differentiableAt,by simp,?_⟩
    have heq : fderiv ℝ (fun x:E=>∫ t in a..b,F (x,t))=(fun x:E=>∫ t in a..b,D (x,t)) :=
      funext (fun x=>(der x).fderiv)
    rw [heq]
    exact ih sd
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_compact_parameter_integral_smooth
