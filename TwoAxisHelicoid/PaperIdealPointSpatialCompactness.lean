import TwoAxisHelicoid.PaperNormalizedAreaConcentration
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Topology
/-- Shrinking angular windows and a single compact physical shell admit one
physical point satisfying all of the closed window-dependent constraints. -/
theorem ideal_point_joint_spatial_compactness (u:ℂ) {K:Set E3} (c:IsCompact K)
    (F:Set ℂ → Set E3) (cl:∀V, IsClosed (F V)) (mono:Monotone F)
    (hit:∀V∈𝓝 u,∃x∈K,x∈F V): ∃x∈K,∀V∈𝓝 u,x∈F V:=by
  let rad(i:ℕ):ℝ:=1/((i:ℝ)+1)
  have rp(i:ℕ):0<rad i:=by dsimp [rad];positivity
  choose p pk pf using fun i:ℕ=>hit (ball u (rad i)) (ball_mem_nhds u (rp i))
  obtain ⟨x,hx,φ,inc,lim⟩:=c.tendsto_subseq pk
  refine ⟨x,hx,?_⟩
  intro V v
  obtain ⟨δ,dp,b⟩:=Metric.mem_nhds_iff.mp v
  have zero:Tendsto (fun i:ℕ=>rad (φ i)) atTop (𝓝 0):=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp inc.tendsto_atTop
  apply (cl V).mem_of_tendsto lim
  filter_upwards [zero.eventually_lt_const dp] with i hi
  exact mono ((ball_subset_ball hi.le).trans b) (pf (φ i))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.ideal_point_joint_spatial_compactness
