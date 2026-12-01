import TwoAxisHelicoid.CompactParameterCOneIntegral

set_option autoImplicit false
namespace TwoAxisHelicoid
open Set Filter Metric MeasureTheory
open scoped Topology Interval ContDiff

theorem compact_interval_integral_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {F : E × ℝ → G} (sm : ContDiff ℝ 1 F) (a b : ℝ) (x : E) :
    HasFDerivAt (fun y : E => ∫ t in a..b, F (y,t))
      (∫ t in a..b, (fderiv ℝ F (x,t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x := by
  let D := fun p : E × ℝ => (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ E ℝ)
  have cd : Continuous D := (sm.continuous_fderiv one_ne_zero).clm_comp continuous_const
  have sec (y : E) : Continuous (fun t : ℝ => F (y,t)) := sm.continuous.comp (continuous_const.prodMk continuous_id)
  have secD (y : E) : Continuous (fun t : ℝ => D (y,t)) := cd.comp (continuous_const.prodMk continuous_id)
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
  · exact .of_forall (fun t y _ => ((sm.differentiable one_ne_zero (y,t)).hasFDerivAt).comp y
      (hasFDerivAt_prodMk_left y t))

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.compact_interval_integral_hasFDerivAt
