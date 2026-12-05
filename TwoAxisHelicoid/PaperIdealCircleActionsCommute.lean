import TwoAxisHelicoid.PaperReflectedProperMaterialRayIdealEndpoint
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric
open scoped Topology
/-- A limiting angle is equivariant for every genuinely escaping
material sequence or curve, without any choice of approach sector. -/
theorem round_collar_action_carries_material_limit
    {M:Type*}[TopologicalSpace M](d:OpenPartialHomeomorph M ℂ)(f:M≃ₜM)
    {r R:ℝ}(core:IsCompact d.sourceᶜ)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (B:RoundEndIdealCircle r→RoundEndIdealCircle r)
    (limit:∀p:RoundEndIdealCircle r,Tendsto (d ∘ f ∘ d.symm) (𝓝[{z:ℂ|r<‖z‖}] (p:ℂ)) (𝓝 (B p:ℂ)))
    {ι:Type*}{l:Filter ι}(γ:ι→M)(far:Tendsto γ l (cocompact M))
    (p:RoundEndIdealCircle r)(read:Tendsto (d ∘ γ) l (𝓝 (p:ℂ))):
    Tendsto (d ∘ f ∘ γ) l (𝓝 (B p:ℂ)):=by
  have src:d.source∈cocompact M:=by simpa only [compl_compl] using core.compl_mem_cocompact
  have inEnd:∀ᶠ t in l,γ t∈d.source:=far src
  have ext:Tendsto (d ∘ γ) l (𝓝[{z:ℂ|r<‖z‖}] (p:ℂ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨read,inEnd.mono fun t h=>?_⟩
    have val:=d.map_source h
    rw [target] at val;exact val.1
  apply ((limit p).comp ext).congr'
  filter_upwards [inEnd] with t h
  simp only [Function.comp_apply,d.left_inv h]

/-- A commuting pair of original surface automorphisms with full
collar limits commute on the genuine boundary circle. -/
theorem round_ideal_actions_commute
    {M:Type*}[TopologicalSpace M][T2Space M](d:OpenPartialHomeomorph M ℂ)(f g:M≃ₜM)
    {r R:ℝ}(rp:0<r)(core:IsCompact d.sourceᶜ)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (escape:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K)
    (F G:RoundEndIdealCircle r→RoundEndIdealCircle r)
    (lf:∀p:RoundEndIdealCircle r,Tendsto (d ∘ f ∘ d.symm) (𝓝[{z:ℂ|r<‖z‖}] (p:ℂ)) (𝓝 (F p:ℂ)))
    (lg:∀p:RoundEndIdealCircle r,Tendsto (d ∘ g ∘ d.symm) (𝓝[{z:ℂ|r<‖z‖}] (p:ℂ)) (𝓝 (G p:ℂ)))
    (comm:∀x:M,f (g x)=g (f x)):∀p,F (G p)=G (F p):=by
  intro p
  let U:Set ℂ:={z|r<‖z‖}
  let l:=𝓝[U] (p:ℂ)
  let :=round_ideal_outer_neBot rp p
  have narrow(t:ℝ)(rt:r<t):∀ᶠ z in l,r<‖z‖ ∧ ‖z‖<t:=by
    have pt:‖(p:ℂ)‖<t:=by rw [p.property];exact rt
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (continuous_norm.continuousAt.preimage_mem_nhds (gt_mem_nhds pt))] with z h h'
    exact ⟨h,h'⟩
  have far:Tendsto d.symm l (cocompact M):=by
    apply hasBasis_cocompact.tendsto_right_iff.mpr
    intro K ck
    obtain ⟨t,rt,off⟩:=escape K ck
    exact (narrow t rt).mono fun z h=>off z h.1 h.2
  have gf:Tendsto (d ∘ g ∘ f ∘ d.symm) l (𝓝 (G (F p):ℂ)):=
    round_collar_action_carries_material_limit d g core target G lg (f ∘ d.symm) (f.isClosedEmbedding.tendsto_cocompact.comp far) (F p) (lf p)
  have fg:Tendsto (d ∘ f ∘ g ∘ d.symm) l (𝓝 (F (G p):ℂ)):=
    round_collar_action_carries_material_limit d f core target F lf (g ∘ d.symm) (g.isClosedEmbedding.tendsto_cocompact.comp far) (G p) (lg p)
  exact Subtype.ext (tendsto_nhds_unique (fg.congr' (.of_forall fun z=>congrArg d (comm (d.symm z)))) gf)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.round_ideal_actions_commute

