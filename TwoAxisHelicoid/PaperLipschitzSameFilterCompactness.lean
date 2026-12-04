import TwoAxisHelicoid.UniformLipschitzSubsequence
import Mathlib.Order.Filter.Ultrafilter.Basic

namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology
open scoped Topology NNReal BoundedContinuousFunction

/-- Arzelà-Ascoli along the original spatial ultrafilter. Evaluations at
different points and the original surface charts keep this same filter. -/
theorem bounded_lipschitz_uniform_ultralimit {ι K E:Type*} [MetricSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [ProperSpace E] (l:Ultrafilter ι) (F:ι→K→E) {L:ℝ≥0}
    (lip:∀ i,LipschitzWith L (F i)) {B:ℝ} (bounded:∀ i x,‖F i x‖≤B) :
    ∃ g:C(K,E),TendstoUniformly F g (l:Filter ι) ∧ LipschitzWith L g := by
  let G:ι→K→ᵇE:=fun i=>BoundedContinuousFunction.mkOfCompact ⟨F i,(lip i).continuous⟩
  have equi:Equicontinuous ((↑):range G→K→E):=by
    apply Metric.equicontinuous_of_continuity_modulus (fun r:ℝ=>(L:ℝ)*r)
      (by simpa only [mul_zero,id_eq] using (tendsto_const_nhds (x:=(L:ℝ))).mul (tendsto_id : Tendsto (fun x:ℝ=>x) (𝓝 0) (𝓝 0)))
    intro x y i
    obtain ⟨n,e⟩:=i.2
    rw [←e]
    exact (lip n).dist_le_mul x y
  have compact:=BoundedContinuousFunction.arzela_ascoli (closedBall (0:E) B) (isCompact_closedBall _ _)
    (range G) (by intro f x hf;obtain ⟨i,rfl⟩:=hf;exact mem_closedBall_zero_iff.mpr (bounded i x)) equi
  obtain ⟨g,_,conv⟩:=compact.ultrafilter_le_nhds' (l.map G) (show ∀ᶠ i in (l:Filter ι),G i∈closure (range G) from
      Eventually.of_forall fun i=>subset_closure (mem_range_self i))
  have unif:TendstoUniformly F g (l:Filter ι):=BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp conv
  refine ⟨⟨g,g.continuous⟩,unif,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  exact le_of_tendsto ((unif.tendsto_at x).dist (unif.tendsto_at y)) (Eventually.of_forall fun i=>(lip i).dist_le_mul x y)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.bounded_lipschitz_uniform_ultralimit
