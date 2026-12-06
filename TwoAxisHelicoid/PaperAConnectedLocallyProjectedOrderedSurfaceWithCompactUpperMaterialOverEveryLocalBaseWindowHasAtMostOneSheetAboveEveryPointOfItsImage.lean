import TwoAxisHelicoid.PaperTransportedPhysicalSheetCount
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open scoped Topology

/-- Upper compactness is local over the base and only concerns material
above a level strictly below the marked sheet. In particular lower sheets
may end at the floor outside the surface under consideration. -/
theorem a_connected_locally_injectively_and_openly_projected_ordered_space_proper_above_each_local_floor_projects_injectively
    {A B:Type*}[TopologicalSpace A][PreconnectedSpace A][TopologicalSpace B][T2Space B]
    (f:A→B)(h:A→ℝ)(cf:Continuous f)(ch:Continuous h)(op:IsOpenMap f)
    (localInj:∀x:A,∃V:Set A,IsOpen V ∧ x∈V ∧ InjOn f V)
    (separate:∀x y:A,f x=f y→h x=h y→x=y)
    (upper:∀x:A,∃W∈𝓝 (f x),∃d<h x,∃K:Set A,IsCompact K ∧ ∀y:A,f y∈W→d≤h y→y∈K):
    Injective f:=by
  classical
  let Top:Set A:={x|∀y:A,f y=f x→h y≤h x}
  have closed:IsClosed Top:=by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x bad
    obtain ⟨y,fy,greater⟩:∃y:A,f y=f x ∧ h x<h y:=by
      by_contra! all
      exact bad (fun v eq=>all v eq)
    obtain ⟨t,xt,ty⟩:=exists_between greater
    have im:IsOpen (f '' {v:A|t<h v}):=op _ (isOpen_lt continuous_const ch)
    have member:f x∈f '' {v:A|t<h v}:=⟨y,ty,fy⟩
    filter_upwards [cf.continuousAt (im.mem_nhds member),ch.continuousAt (Iio_mem_nhds xt)] with z base small
    obtain ⟨w,hw,eq⟩:=base
    exact fun top=>(show t<h w from hw).not_ge ((top w eq).trans small.le)
  have opened:IsOpen Top:=by
    apply isOpen_iff_mem_nhds.mpr
    intro x high
    obtain ⟨V,ov,xv,inj⟩:=localInj x
    obtain ⟨W,win,d,dh,K,compact,trap⟩:=upper x
    let L:=K\V
    have lc:IsCompact L:=compact.diff ov
    let _ : CompactSpace L:=isCompact_iff_compactSpace.mp lc
    let Bad:Set (A×L):={q|f q.1=f q.2.val ∧ h q.1≤h q.2.val}
    have badClosed:IsClosed Bad:=(isClosed_eq (cf.comp continuous_fst) (cf.comp (continuous_subtype_val.comp continuous_snd))).inter (isClosed_le (ch.comp continuous_fst) (ch.comp (continuous_subtype_val.comp continuous_snd)))
    have cl:IsClosed (Prod.fst '' Bad):=isClosedMap_fst_of_compactSpace Bad badClosed
    have outside:x∉Prod.fst '' Bad:=by
      rintro ⟨⟨u,v⟩,bad,rfl⟩
      have eq:v.val=u:=separate _ _ bad.1.symm (le_antisymm (high v.val bad.1.symm) bad.2)
      exact v.property.2 (eq ▸ xv)
    filter_upwards [ov.mem_nhds xv,cf.continuousAt win,ch.continuousAt (Ioi_mem_nhds dh),cl.isOpen_compl.mem_nhds outside] with z zv fz hz safe
    intro q equal
    by_contra! greater
    have qk:q∈K:=trap q (equal ▸ fz) (hz.le.trans greater.le)
    by_cases qv:q∈V
    · have same:q=z:=inj qv zv equal
      exact greater.ne (congrArg h same.symm)
    · exact safe ⟨(z,⟨q,qk,qv⟩),⟨equal.symm,greater.le⟩,rfl⟩
  intro x y same
  obtain ⟨W,win,d,dh,K,compact,trap⟩:=upper x
  let Fiber:=K∩f ⁻¹' {f x}
  have kfib:IsCompact Fiber:=compact.inter_right (isClosed_singleton.preimage cf)
  have orig:x∈Fiber:=⟨trap x (mem_of_mem_nhds win) dh.le,rfl⟩
  obtain ⟨p,hp,maxi⟩:=kfib.exists_isMaxOn ⟨x,orig⟩ ch.continuousOn
  have largest:p∈Top:=by
    intro q qf
    have fp:f p=f x:=hp.2
    have floor:h x≤h p:=maxi orig
    by_cases small:h q≤h x
    · exact small.trans floor
    · have above:d≤h q:=dh.le.trans (le_of_not_ge small)
      have fq:f q=f x:=qf.trans fp
      exact maxi ⟨trap _ (fq ▸ mem_of_mem_nhds win) above,fq⟩
  have all:Top=univ:=IsClopen.eq_univ ⟨closed,opened⟩ ⟨p,largest⟩
  have ax:x∈Top:=all ▸ mem_univ _
  have ay:y∈Top:=all ▸ mem_univ _
  exact separate x y same (le_antisymm (ay _ same) (ax _ same.symm))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_connected_locally_injectively_and_openly_projected_ordered_space_proper_above_each_local_floor_projects_injectively
