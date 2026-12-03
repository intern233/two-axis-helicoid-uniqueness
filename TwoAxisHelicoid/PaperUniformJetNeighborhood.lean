import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Compactness.Compact

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology MeasureTheory
open scoped Topology ContDiff Interval

/-- A joint germ that contains the zero section over a compact set
contains one uniform jet ball over that entire set. -/
theorem compact_uniform_jet_neighborhood {X J:Type*} [TopologicalSpace X] [NormedAddCommGroup J]
    {K:Set X} (kc:IsCompact K) {P:X→J→Prop}
    (germ:∀ z∈K,∀ᶠ q:X×J in 𝓝 (z,0),P q.1 q.2) :
    ∃ δ:ℝ,0<δ ∧ ∀ z∈K,∀ v:J,‖v‖<δ → P z v := by
  let W:Set (X×J):={q|P q.1 q.2}
  have h:W∈(𝓝ˢ K) ×ˢ (𝓝 (0:J)):=kc.mem_nhdsSet_prod_of_forall (fun z hz=>by
    rw [←nhds_prod_eq]
    exact germ z hz)
  rcases Filter.mem_prod_iff.mp h with ⟨U,hU,V,hV,sub⟩
  obtain ⟨δ,dp,size⟩:=Metric.mem_nhds_iff.mp hV
  refine ⟨δ,dp,?_⟩
  intro z hz v hv
  exact sub (show (z,v)∈U ×ˢ V from ⟨subset_of_mem_nhdsSet hU hz,size (mem_ball_zero_iff.mpr hv)⟩)

/-- Smooth dependence of the derivative in the jet variable, retaining
the base as a parameter. -/
theorem smooth_partial_jet_derivative {X J F:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup J] [NormedSpace ℝ J]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f:X→J→F} {q:X×J}
    (hf:ContDiffAt ℝ ∞ (Function.uncurry f) q) :
    ContDiffAt ℝ ∞ (fun z:X×J=>fderiv ℝ (f z.1) z.2) q := by
  let h:((X×J)×J)→X×J:=fun t=>(t.1.1,t.2)
  have ch:ContDiffAt ℝ ∞ h (q,q.2):=by dsimp only [h];fun_prop
  have aux:ContDiffAt ℝ ∞ (Function.uncurry f) (h (q,q.2)):=hf
  have pull:=aux.comp (q,q.2) ch
  exact ContDiffAt.fderiv (f:=fun (z:X×J) v=>f z.1 v) (g:=Prod.snd) pull contDiffAt_snd (by simp)

/-- Averaging a continuous family over the unit jet segment preserves
continuity on any parameter set. Only the segment itself is controlled. -/
theorem unit_segment_average_continuousOn {X E:Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U:Set X} {G:X→ℝ→E}
    (co:ContinuousOn (Function.uncurry G) (U ×ˢ Icc (0:ℝ) 1)) :
    ContinuousOn (fun z=>∫ t in (0:ℝ)..1,G z t) U := by
  let clamp:=fun t:ℝ=>min 1 (max 0 t)
  have cc:Continuous clamp:=by dsimp only [clamp];fun_prop
  have cm (t:ℝ):clamp t∈Icc (0:ℝ) 1:=⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  let p:U×ℝ→X×ℝ:=fun z=>(z.1.1,clamp z.2)
  have cp:Continuous p:=(continuous_subtype_val.comp continuous_fst).prodMk (cc.comp continuous_snd)
  have joint:Continuous (fun z:U×ℝ=>G z.1.1 (clamp z.2)):=
    co.comp_continuous cp (fun z=>⟨z.1.2,cm z.2⟩)
  have avg:=intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun (z:U) t=>G z.1 (clamp t)) (μ:=volume) joint 0 1
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply avg.congr
  intro z
  apply intervalIntegral.integral_congr
  intro t ht
  have ht':t∈Icc (0:ℝ) 1:=uIcc_of_le (show (0:ℝ)≤1 by norm_num) ▸ ht
  simp [clamp,max_eq_right ht'.1,min_eq_right ht'.2]

end TwoAxisHelicoid.Paper
