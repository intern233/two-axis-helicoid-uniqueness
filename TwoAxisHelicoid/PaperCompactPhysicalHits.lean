import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology

/-- Physical points from the same moving subset approximate a compact
set uniformly if each target point has approximants in that subset. -/
theorem compact_uniform_physical_hits {ι P X:Type*} [PseudoMetricSpace X] {l:Filter ι}
    (Y:ι→P→X) (S:ι→Set P) {K:Set X} (compact:IsCompact K)
    (hits:∀ z∈K,∃ q:ι→P,(∀ᶠ i in l,q i∈S i) ∧ Tendsto (fun i=>Y i (q i)) l (𝓝 z)) :
    ∀ ε>0,∀ᶠ i in l,∀ z∈K,∃ q∈S i,dist (Y i q) z<ε := by
  intro ε ep
  obtain ⟨T,sub,ft,cov⟩:=compact.finite_cover_balls (half_pos ep)
  have each (z:X) (hz:z∈T):∀ᶠ i in l,∃ q∈S i,dist (Y i q) z<ε/2:=by
    obtain ⟨q,qs,qc⟩:=hits z (sub hz)
    filter_upwards [qs,Metric.tendsto_nhds.mp qc (ε/2) (half_pos ep)] with i si near
    exact ⟨q i,si,near⟩
  filter_upwards [ft.eventually_all.mpr each] with i hi z hz
  obtain ⟨p,hp,near⟩:=mem_iUnion₂.mp (cov hz)
  obtain ⟨q,hq,distq⟩:=hi p hp
  exact ⟨q,hq,(dist_triangle _ p z).trans_lt (by rw [dist_comm p z]; linarith [mem_ball.mp near])⟩

end TwoAxisHelicoid.Paper
