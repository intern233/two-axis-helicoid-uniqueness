import TwoAxisHelicoid.PaperAUniformlyControlledProjectionCanBeContinuedInsideTheSingleMaterialComponentContainingItsSeed
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
/-- Intersecting a compact subset of a window with a component of that
window preserves compactness, including when the component is open. -/
theorem a_compact_subset_of_a_window_has_compact_intersection_with_every_material_component
    {M:Type*} [TopologicalSpace M] {K U:Set M} (ck:IsCompact K) (sub:K⊆U) {p:M} (pu:p∈U):
    IsCompact (K∩connectedComponentIn U p):=by
  let _:=isCompact_iff_compactSpace.mp ck
  let j:K→U:=Set.inclusion sub
  have closed:IsClosed (j ⁻¹' connectedComponent (⟨p,pu⟩:U)):=isClosed_connectedComponent.preimage (continuous_inclusion sub)
  have cmp:=closed.isCompact.image (continuous_subtype_val:Continuous (Subtype.val:K→M))
  convert cmp using 1
  ext x
  rw [connectedComponentIn_eq_image pu]
  constructor
  · rintro ⟨hx,y,hy,rfl⟩
    exact ⟨⟨y.val,hx⟩,hy,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.property,j y,hy,rfl⟩

/-- Other components of the original material impose no condition on the
local continuation of the inverse coordinate in the specified component. -/
theorem uniform_local_projection_inverse_speed_on_one_component_gives_a_single_material_section_of_the_comparable_disk
    {M V:Type*} [TopologicalSpace M] [T2Space M] [MetricSpace V]
    (X:M→V) (G:M→ℂ) (cg:Continuous G) {U:Set M}
    (localMap:IsLocalHomeomorph (fun q:U=>G q)) (p:M) {C R:ℝ} (cp:0≤C) (rp:0<R)
    (pk:p∈U) {K:Set M} (compact:IsCompact K) (inside:K⊆U)
    (guarded:∀q∈U,dist (X q) (X p)≤C*R → q∈K)
    (disks:∀q∈U,∃r>0,∃D:PhysicalProjectionInverseDisk G X U C q r,∀ᶠ s in 𝓝 q,D.sectionMap (G s)=s):
    ∃F:ℂ→M,ContinuousOn F (ball (G p) R) ∧ F (G p)=p ∧
      ∀z∈ball (G p) R,F z∈U ∧ G (F z)=z:=by
  classical
  obtain ⟨r,positive,uniform⟩:=compact_uniform_physical_projection_inverse_disks cg compact (fun q h=>disks q (inside h))
  let D:=ball (G p) R
  have paths(z:D):∃γ:unitInterval→U,Continuous γ ∧ (γ 0:M)=p ∧
      (∀t:unitInterval,G (γ t)=G p+(t:ℝ) • ((z:ℂ)-G p)) ∧ ((z:ℂ)=G p → ∀t,(γ t:M)=p):=by
    by_cases eq:(z:ℂ)=G p
    · exact ⟨fun _=>⟨p,pk⟩,continuous_const,rfl,fun t=>by simp [eq],fun _ _=>rfl⟩
    let v:ℂ:=z.val-G p
    have vR:‖v‖≤R:=by simpa only [v,←dist_eq_norm] using (mem_ball.mp z.property).le
    have guard(t:ℝ)(ht:t∈Icc (0:ℝ) 1)(q:M)(qu:q∈U)(_e:G q=G p+t • v)(sp:dist (X q) (X p)≤C*(t*‖v‖)):q∈K:=by
      apply guarded q qu
      exact sp.trans (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans vR) cp)
    obtain ⟨f,cf,base,ray⟩:=a_guarded_radial_projection_lift_uses_uniform_inverse_disks_only_on_its_own_material_sheet G X U K p pk v positive guard uniform
    exact ⟨f,cf,base,ray,fun h=>False.elim (eq h)⟩
  choose lift continuous start covers centered using paths
  let f:C(unitInterval×D,ℂ):=⟨fun w=>G p+(w.1:ℝ) • ((w.2:ℂ)-G p),by fun_prop⟩
  let g:=fun w:unitInterval×D=>lift w.2 w.1
  have base:Continuous (fun z:D=>g (0,z)):=by
    have eq:(fun z:D=>g (0,z))=fun _=> (⟨p,pk⟩:U):=funext fun z=>Subtype.ext (start z)
    rw [eq];exact continuous_const
  have all:Continuous g:=localMap.continuous_lift (T2Space.isSeparatedMap _) f (funext fun w=>covers w.2 w.1) base continuous
  let σ:=fun z:D=>(g (1,z):M)
  have con:Continuous σ:=continuous_subtype_val.comp (all.comp (continuous_const.prodMk continuous_id))
  let F:=fun z:ℂ=>if h:z∈D then σ ⟨z,h⟩ else p
  have agree (z:D):F z=σ z:=dite_eq_left z.property
  have cF:ContinuousOn F D:=continuousOn_iff_continuous_domRestrict.mpr (con.congr fun z=>(agree z).symm)
  have center:(G p)∈D:=mem_ball_self rp
  refine ⟨F,cF,(agree ⟨G p,center⟩).trans (centered _ rfl 1),?_⟩
  intro z hz
  rw [←show (⟨z,hz⟩:D).val=z from rfl,agree]
  refine ⟨(g (1,⟨z,hz⟩)).property,?_⟩
  have h:=covers (⟨z,hz⟩:D) 1
  change G (σ ⟨z,hz⟩)=G p+(1:ℝ) • (z-G p) at h
  rw [one_smul] at h
  exact h.trans (by abel)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniform_local_projection_inverse_speed_on_one_component_gives_a_single_material_section_of_the_comparable_disk

#print axioms TwoAxisHelicoid.Paper.a_compact_subset_of_a_window_has_compact_intersection_with_every_material_component
