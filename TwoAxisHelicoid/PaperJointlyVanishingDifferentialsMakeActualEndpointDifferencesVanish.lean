import TwoAxisHelicoid.PaperCompactSurfaceSingleSheetNeighborhoods
import Mathlib.Analysis.Calculus.MeanValue
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function Metric
open scoped Topology
/-- No common derivative bound is assumed on a whole disk. Joint smallness near
each point of one compact parameter segment gives convergence of its endpoint difference. -/
theorem vanishing_differentials_on_a_fixed_segment_force_small_endpoint_difference
    {ι:Type*}{l:Filter ι}(F:ι→ℂ→ℝ){u v:ℂ}
    (localData:∀z∈segment ℝ u v,∀ε>0,∀ᶠ p : ι × ℂ in (l ×ˢ 𝓝 z),
      DifferentiableAt ℝ (F p.1) p.2 ∧ ‖fderiv ℝ (F p.1) p.2‖<ε):
    Tendsto (fun i=>F i v-F i u) l (𝓝 0):=by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  let η:=ε/(‖v-u‖+1)
  have pos:0<η:=div_pos ep (by positivity)
  have eq:η*(‖v-u‖+1)=ε:=div_mul_cancel₀ _ (by positivity)
  let Q:=fun i z=>DifferentiableAt ℝ (F i) z ∧ ‖fderiv ℝ (F i) z‖<η
  have compact:IsCompact (segment ℝ u v):=by
    rw [segment_eq_image'];exact isCompact_Icc.image (by fun_prop)
  obtain ⟨U,_,sub,ev⟩:=compact_eventual_physical_neighborhood compact Q (by
    intro z hz
    obtain ⟨J,mem,O,atZ,rect⟩:=Filter.mem_prod_iff.mp (localData z hz η pos)
    obtain ⟨r,rp,rs⟩:=Metric.mem_nhds_iff.mp atZ
    refine ⟨r,rp,Filter.eventually_of_mem mem ?_⟩
    intro i hi w hw;exact rect (show (i,w)∈J ×ˢ O from ⟨hi,rs hw⟩))
  filter_upwards [ev] with i good
  have bound:‖F i v-F i u‖≤η*‖v-u‖:=(convex_segment u v).norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ)
    (fun z hz=>(good z (sub hz)).1) (fun z hz=>(good z (sub hz)).2.le) (left_mem_segment ℝ u v) (right_mem_segment ℝ u v)
  rw [dist_zero_right]
  linarith only [bound,eq,pos]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.vanishing_differentials_on_a_fixed_segment_force_small_endpoint_difference
