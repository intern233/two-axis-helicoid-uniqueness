import TwoAxisHelicoid.PaperCriticalHeightIncreasingRay
import Mathlib.Topology.Connected.LocallyConnected
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology

/-- In a nonconstant holomorphic height chart, the imaginary part takes
a strictly larger value on the same actual connected height component.
This includes branch points of any positive finite order. -/
theorem actual_complex_height_conjugate_increases_in_same_component {M:Type*} [TopologicalSpace M]
    {W : M→ℂ} {u : M→ℝ} (realPart : ∀q,(W q).re=u q) {c:ℝ} {p q:M}
    (qC : q∈connectedComponentIn (u ⁻¹' {c}) p)
    (e:OpenPartialHomeomorph M ℂ) (src:q∈e.source)
    (an:AnalyticAt ℂ (W ∘ e.symm) (e q)) (notConst:¬∀ᶠ z in 𝓝 (e q),W (e.symm z)=W q) :
    ∃ t∈connectedComponentIn (u ⁻¹' {c}) p, (W q).im<(W t).im := by
  let f := W ∘ e.symm
  let z := e q
  have nc : ¬∀ᶠ w in 𝓝 z,f w=f z := by
    intro eq
    exact notConst (by simpa only [f,z,Function.comp_apply,e.left_inv src] using eq)
  have height : u q=c := show q∈u ⁻¹' {c} from connectedComponentIn_subset (u ⁻¹' {c}) p qC
  obtain ⟨γ,d,k,base,dp,_,cγ,gain⟩ := analytic_height_has_signed_level_ray an nc 1
  have small := ball_mem_nhds (0:ℝ) dp
  have target := ((cγ 0 (mem_ball_self dp)).continuousAt small).preimage_mem_nhds (show e.target ∈ 𝓝 (γ 0) by rw [base]; exact e.open_target.mem_nhds (e.map_source src))
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem target small)
  let α := e.symm ∘ γ
  have q0 : α 0=q := (congrArg e.symm base).trans (e.left_inv src)
  have cg : ContinuousOn α (ball 0 r) := e.continuousOn_symm.comp (cγ.mono fun _ hw=>(sub hw).2) (fun _ hw=>(sub hw).1)
  have eq (t:ℝ) (ht:t∈ball 0 r) : u (α t)=u q ∧ (W (α t)).im=(W q).im+t^k := by
    simpa only [f,α,z,Function.comp_apply,e.left_inv src,realPart,one_mul] using gain t (sub ht).2
  have inside : α '' ball 0 r ⊆ connectedComponentIn (u ⁻¹' {c}) p := by
    rw [connectedComponentIn_eq qC]
    exact ((convex_ball (0:ℝ) r).isPreconnected.image α cg).subset_connectedComponentIn
      ⟨0,mem_ball_self rp,q0⟩ (by rintro _ ⟨t,ht,rfl⟩; exact (eq t ht).1.trans height)
  have mid : r/2 ∈ ball (0:ℝ) r := by
    rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_pos (half_pos rp)]
    exact half_lt_self rp
  exact ⟨_,inside ⟨_,mid,rfl⟩,(eq _ mid).2 ▸ lt_add_of_pos_right _ (pow_pos (half_pos rp) k)⟩

/-- A compact component must meet the core where a single-valued physical
complex height is unavailable, even when the level contains a ramification point. -/
theorem original_compact_height_component_meets_core_of_complex_germs
    {M:Type*} [TopologicalSpace M] {W:M→ℂ} {u:M→ℝ} (realPart:∀q,(W q).re=u q) {K:Set M}
    (wc:ContinuousOn W Kᶜ)
    (charts:∀q∉K,∃e:OpenPartialHomeomorph M ℂ,q∈e.source ∧ AnalyticAt ℂ (W ∘ e.symm) (e q) ∧
      ¬∀ᶠ z in 𝓝 (e q),W (e.symm z)=W q)
    {c:ℝ} {p:M} (pc:u p=c) (compact:IsCompact (connectedComponentIn (u ⁻¹' {c}) p)) :
    ∃q∈connectedComponentIn (u ⁻¹' {c}) p,q∈K := by
  by_contra! none
  let D := connectedComponentIn (u ⁻¹' {c}) p
  have within : D⊆Kᶜ := fun q hq => none q hq
  have imC : ContinuousOn (fun q => (W q).im) D := continuous_im.comp_continuousOn (wc.mono within)
  obtain ⟨q,hq,maximum⟩ := compact.exists_isMaxOn ⟨p,mem_connectedComponentIn pc⟩ imC
  obtain ⟨e,src,an,non⟩ := charts q (none q hq)
  obtain ⟨t,ht,gain⟩ := actual_complex_height_conjugate_increases_in_same_component realPart hq e src an non
  exact (not_lt_of_ge (maximum ht)) gain
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_complex_height_conjugate_increases_in_same_component
#print axioms TwoAxisHelicoid.Paper.original_compact_height_component_meets_core_of_complex_germs
