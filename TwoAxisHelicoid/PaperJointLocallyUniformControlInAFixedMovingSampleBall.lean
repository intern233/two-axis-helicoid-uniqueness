import TwoAxisHelicoid.PaperActualPatchApproximantImmersion
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology

theorem locally_uniform_continuous_limit_controls_all_moving_values_in_a_single_ball
    {Z G ι:Type*}[PseudoMetricSpace Z][PseudoMetricSpace G]{l:Filter ι}
    {U:Set Z}{z:Z}{f:ι→Z→G}{g:Z→G}(op:IsOpen U)(hz:z∈U)
    (loc:TendstoLocallyUniformlyOn f g l U)(cont:ContinuousAt g z)(ε:ℝ)(ep:0<ε):
    ∃r:ℝ,0<r ∧ ball z r⊆U ∧ ∀ᶠ i in l,∀w∈ball z r,dist (f i w) (g z)<ε:=by
  obtain ⟨t,tn,tail⟩:=Metric.tendstoLocallyUniformlyOn_iff.mp loc (ε/2) (half_pos ep) z hz
  rw [op.nhdsWithin_eq hz] at tn
  have dv:∀ᶠ w in 𝓝 z,dist (g w) (g z)<ε/2:=Metric.tendsto_nhds.mp cont _ (half_pos ep)
  obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp (inter_mem (op.mem_nhds hz) (inter_mem tn dv))
  refine ⟨r,rp,fun w hw=>(sub hw).1,tail.mono ?_⟩
  intro i hi w hw
  have near:=hi w (sub hw).2.1
  have near':dist (f i w) (g w)<ε/2:=by rwa [dist_comm]
  have second:dist (g w) (g z)<ε/2:=(sub hw).2.2
  exact (dist_triangle (f i w) (g w) (g z)).trans_lt (by linarith only [near',second])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.locally_uniform_continuous_limit_controls_all_moving_values_in_a_single_ball
