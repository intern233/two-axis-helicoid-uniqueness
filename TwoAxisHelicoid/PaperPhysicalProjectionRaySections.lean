import TwoAxisHelicoid.PaperTransverseLeafProjection
import Mathlib.Topology.Homotopy.Lifting
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
/-- A regular open part of a connected Hausdorff surface omitting the core cannot
carry all radial lifts from one point. No covering map or finite fiber is assumed. -/
theorem full_projection_ray_lifts_cannot_avoid_core
    {M:Type*} [TopologicalSpace M] [T2Space M] [PreconnectedSpace M]
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G:M→E) (cont:Continuous G) {U:Set M} (op:IsOpen U) {core:M} (missing:core∉U)
    (loc:IsLocalHomeomorph (fun p:U=>G p)) (p:U)
    (paths:∀z:E,∃γ:unitInterval→U,Continuous γ ∧ γ 0=p ∧
      ∀t:unitInterval,G (γ t)=G p+(t:ℝ) • (z-G p)):False:=by
  choose lift continuous start covers using paths
  let f:C(unitInterval×E,E):=⟨fun t=>G p+(t.1:ℝ) • (t.2-G p),by fun_prop⟩
  let g:=fun t:unitInterval×E=>lift t.2 t.1
  have base:Continuous (fun z:E=>g (0,z)):=by
    simp only [g,start,continuous_const]
  have all:Continuous g:=loc.continuous_lift (T2Space.isSeparatedMap _) f (funext (fun q=>covers q.2 q.1)) base continuous
  let σ:=fun z:E=>g (1,z)
  have con:Continuous σ:=all.comp (continuous_const.prodMk continuous_id)
  have section₀(z:E):G (σ z)=z:=by have h:=covers z 1;change G (σ z)=G p+(1:ℝ) • (z-G p) at h;rw [one_smul] at h;exact h.trans (by abel)
  have sec:(fun p:U=>G p) ∘ σ=id:=funext section₀
  have emb:IsOpenEmbedding σ:=loc.isOpenEmbedding_of_comp (sec ▸ IsOpenEmbedding.id) con
  let F:=fun z:E=>(σ z:M)
  have cF:Continuous F:=continuous_subtype_val.comp con
  have openRange:IsOpen (range F):=(op.isOpenEmbedding_subtypeVal.comp emb).isOpen_range
  have eq:range F={q:M|F (G q)=q}:=by
    ext q
    constructor
    · rintro ⟨z,rfl⟩
      change F (G (σ z))=F z
      rw [section₀]
    · intro h; exact ⟨G q,h⟩
  have closedRange:IsClosed (range F):=eq ▸ isClosed_eq (cF.comp cont) continuous_id
  have coversAll:range F=univ:=IsClopen.eq_univ ⟨closedRange,openRange⟩ (range_nonempty F)
  obtain ⟨z,zp⟩:=show core∈range F from coversAll ▸ mem_univ _
  exact missing (zp ▸ (σ z).property)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.full_projection_ray_lifts_cannot_avoid_core
