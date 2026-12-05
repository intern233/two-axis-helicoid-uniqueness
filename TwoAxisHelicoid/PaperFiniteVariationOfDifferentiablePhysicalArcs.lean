import TwoAxisHelicoid.PaperRectifiableOriginalMaterialPath
import Mathlib.Analysis.Calculus.MeanValue
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology unitInterval NNReal ENNReal
theorem unit_interval_trace_variation_le_of_bounded_derivative
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    {Z W:ℝ→E}{B:ℝ≥0}(d:∀t∈Icc (0:ℝ) 1,HasDerivAt Z (W t) t)
    (b:∀t∈Icc (0:ℝ) 1,‖W t‖≤(B:ℝ)):
    eVariationOn (fun t:unitInterval=>Z t) univ≤(B:ℝ≥0∞):=by
  let j:unitInterval→ℝ:=Subtype.val
  have mono:Monotone j:=fun _ _ h=>h
  have ud:Icc (0:unitInterval) 1=univ:=eq_univ_of_forall (fun t=>⟨t.2.1,t.2.2⟩)
  have v:eVariationOn j univ=1:=by
    have eq:=(mono.monotoneOn univ).eVariationOn_eq (a:=(0:unitInterval)) (b:=1) (mem_univ _) (mem_univ _)
    simpa only [ud,inter_self,show j 1=1 from rfl,show j 0=0 from rfl,sub_zero,ENNReal.ofReal_one] using eq
  have lip:LipschitzOnWith B Z (Icc 0 1):=(convex_Icc (0:ℝ) 1).lipschitzOnWith_of_nnnorm_deriv_le
    (fun t ht=>(d t ht).differentiableAt) (fun t ht=>by rw [(d t ht).deriv];exact b t ht)
  have mp:MapsTo j univ (Icc 0 1):=fun t _=>t.2
  exact (lip.comp_eVariationOn_le mp).trans_eq (by rw [v,mul_one])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.unit_interval_trace_variation_le_of_bounded_derivative
