import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Compact
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
/-- Uniform convergence to an injective continuous map on a compact parameter window controls
the inverse modulus for all pairs of samples at the same index. -/
theorem compact_parameter_pairs_with_small_sampled_chord_are_uniformly_close_under_locally_uniform_convergence_to_an_injection
    {I M E:Type*}[MetricSpace M][MetricSpace E]{l:Filter I}{P:I→M→E}{F:M→E}
    (cf:Continuous F)(inj:Injective F)(lim:TendstoLocallyUniformly P F l)
    {K:Set M}(ck:IsCompact K){η:ℝ}(ep:0<η):
    ∃δ>0,∀ᶠ i in l,∀x∈K,∀y∈K,dist (P i x) (P i y)<δ → dist x y<η:=by
  let D:=(K ×ˢ K) ∩ {p:M×M | η≤dist p.1 p.2}
  have cd:IsCompact D:=(ck.prod ck).inter_right (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  by_cases nonempty:D.Nonempty
  · have cont:Continuous (fun p:M×M=>dist (F p.1) (F p.2)):=(cf.comp continuous_fst).dist (cf.comp continuous_snd)
    obtain ⟨p,hp,minim⟩:=cd.exists_isMinOn nonempty cont.continuousOn
    let d:=dist (F p.1) (F p.2)
    have pos:0<d:=by
      apply dist_pos.mpr
      intro eq
      have h:η≤dist p.1 p.2:=hp.2
      rw [inj eq,dist_self] at h
      exact ep.not_ge h
    refine ⟨d/4,by positivity,?_⟩
    have un:=(tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact ck).mp lim.tendstoLocallyUniformlyOn
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp un (d/4) (by positivity)] with i near x hx y hy small
    by_contra! sep
    have lower:d≤dist (F x) (F y):=minim (show (x,y)∈D from ⟨⟨hx,hy⟩,sep⟩)
    have a:=near x hx
    have b:=near y hy
    have t:=dist_triangle (F x) (P i x) (P i y)
    have t':=dist_triangle (F x) (P i y) (F y)
    rw [dist_comm (P i y) (F y)] at t'
    linarith
  · refine ⟨1,zero_lt_one,Eventually.of_forall ?_⟩
    intro i x hx y hy _
    by_contra! sep
    exact nonempty ⟨(x,y),⟨⟨hx,hy⟩,sep⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_parameter_pairs_with_small_sampled_chord_are_uniformly_close_under_locally_uniform_convergence_to_an_injection
