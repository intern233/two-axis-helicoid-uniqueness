import TwoAxisHelicoid.PaperActualCenteredMinimalLimitChartsHaveUniformlyControlledOriginalRadialArcsInEverySpatialNeighborhood
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

/-- The original physical tangent velocity in a fixed parameter direction converges
jointly in the material index and the chart point. In particular, near the center its
upper bound can approach the exact central physical speed. -/
theorem CenteredOriginalLimitDisk.sharp_original_physical_speed_near_the_chart_center
    {s:PaperSurface}{q:ℕ→s.carrier}{a:ℕ→ℝ}{l:Ultrafilter ℕ}
    (Q:CenteredOriginalLimitDisk s q a l)(v:ℂ){ε:ℝ}(ep:0<ε):
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (a i) ∘ Q.parameter i
    let V:=coordinateToEuclidean (fderiv ℝ Q.position 0 v)
    ∃d>0,d<Q.radius ∧ ∀ᶠ i in (l:Filter ℕ),∀z∈ball (0:ℂ) d,
      ‖coordinateToEuclidean (fderiv ℝ (Y i) z v)‖<‖V‖+ε:=by
  intro Y V
  have zero:(0:ℂ)∈ball 0 Q.radius:=mem_ball_self Q.positive
  have near:ContinuousAt (fderiv ℝ Q.position) 0:=((Q.analytic 0 zero).contDiffAt : ContDiffAt ℝ ∞ Q.position 0).continuousAt_fderiv (by simp)
  have same:=(isOpen_ball.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp Q.derivatives) 0 zero
  have joint:Tendsto (fun w:ℕ × ℂ =>fderiv ℝ (Y w.1) w.2) ((l:Filter ℕ) ×ˢ 𝓝 (0:ℂ)) (𝓝 (fderiv ℝ Q.position 0)):=(near.tendsto.comp tendsto_snd).congr_uniformity same
  have cont:Continuous (fun f:ℂ→L[ℝ](Fin 3→ℝ)=>‖coordinateToEuclidean (f v)‖):= (coordinateToEuclidean.continuous.comp (continuous_id.clm_apply continuous_const)).norm
  obtain ⟨_,good,S,sz,bound⟩:=eventually_prod_iff.mp ((cont.continuousAt.tendsto.comp joint).eventually_lt_const (show ‖V‖<‖V‖+ε by linarith only [ep]))
  obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp sz
  let d:=min r (Q.radius/2)
  have dp:0<d:=lt_min rp (half_pos Q.positive)
  refine ⟨d,dp,(min_le_right _ _).trans_lt (half_lt_self Q.positive),?_⟩
  filter_upwards [good] with i haveBound z hz
  exact bound haveBound (sub (ball_subset_ball (min_le_left _ _) hz))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalLimitDisk.sharp_original_physical_speed_near_the_chart_center

