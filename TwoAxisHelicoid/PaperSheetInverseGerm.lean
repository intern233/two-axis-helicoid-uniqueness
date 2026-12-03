import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.ContinuousOn

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped Topology

/-- A continuous inverse on a neighborhood, inverse as germs on both sides, makes the original projection a local homeomorphism at the specified source point. -/
theorem sheet_local_inverse_of_germs {E Z:Type*} [TopologicalSpace E] [TopologicalSpace Z]
    {F:E→Z} (cf:Continuous F) {p:E} {G:Z→E}
    (cg:∃ W∈𝓝 (F p),ContinuousOn G W)
    (left:∀ᶠ q in 𝓝 p,G (F q)=q) (right:∀ᶠ z in 𝓝 (F p),F (G z)=z) :
    ∃ e:OpenPartialHomeomorph E Z,p∈e.source ∧ F=e := by
  obtain ⟨U,subU,ou,pu⟩:=mem_nhds_iff.mp left
  obtain ⟨W,nW,cW⟩:=cg
  obtain ⟨V,subV,ov,pv⟩:=mem_nhds_iff.mp (inter_mem nW right)
  have cv:ContinuousOn G V:=cW.mono (fun x hx=>(subV hx).1)
  let B:=V ∩ G ⁻¹' U
  let A:=U ∩ F ⁻¹' B
  have ob:IsOpen B:=cv.isOpen_inter_preimage ov ou
  have oa:IsOpen A:=ou.inter (cf.isOpen_preimage _ ob)
  have point:G (F p)=p:=left.self_of_nhds
  let e:OpenPartialHomeomorph E Z:={
    toFun:=F
    invFun:=G
    source:=A
    target:=B
    map_source':=fun q hq=>hq.2
    map_target':=by
      intro z hz
      have eq:F (G z)=z:=(subV hz.1).2
      exact ⟨hz.2,by change F (G z)∈B; rw [eq];exact hz⟩
    left_inv':=fun q hq=>subU hq.1
    right_inv':=fun z hz=>(subV hz.1).2
    open_source:=oa
    open_target:=ob
    continuousOn_toFun:=cf.continuousOn
    continuousOn_invFun:=cv.mono inter_subset_left}
  exact ⟨e,⟨pu,pv,show G (F p)∈U from by rw [point];exact pu⟩,rfl⟩

end TwoAxisHelicoid.Paper
