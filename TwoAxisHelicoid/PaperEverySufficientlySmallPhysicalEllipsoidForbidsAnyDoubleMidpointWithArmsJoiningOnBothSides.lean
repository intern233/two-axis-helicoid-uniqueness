import TwoAxisHelicoid.PaperNoTwoMaterialTracksAcrossARegularMiddleSliceOfAnActualEllipsoidDiskCanBothCap
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology
open scoped Topology

private theorem track_in_one_component
    {M:Type*}[TopologicalSpace M]{V:Set M}{p:M}(u:C(unitInterval,M)) (inside:∀t,u t∈V)
    (t:unitInterval)(pin:u t∈connectedComponentIn V p) : ∀w,u w∈connectedComponentIn V p := by
  have belong := (isPreconnected_range u.continuous).subset_connectedComponentIn
    (mem_range_self t) (show range u⊆V from by rintro _ ⟨v,rfl⟩;exact inside v)
  intro w;rw [connectedComponentIn_eq pin];exact belong (mem_range_self w)

private theorem obstruction_in_component {M:Type*}[TopologicalSpace M][LocallyConnectedSpace M]{V:Set M}(vo:IsOpen V)
    (H:M→ℂ)(hc:Continuous H){p q:M}(pin:p∈V)(same:H p=H q)
    (disk:connectedComponentIn V p ≃ₜ complexUnitDisk)
    (reg:IsLocalHomeomorphOn H (V ∩ {w|(H w).re=(H p).re}))
    (arms:∀σ:ℝ,σ=1 ∨ σ= -1 → ∃g f:C(unitInterval,M),g 0=p ∧ f 0=q ∧ Injective g ∧ Injective f ∧
      (∀t,g t∈V ∧ f t∈V) ∧ (∀t:unitInterval,0<t→0<σ*((H (g t)).re-(H p).re) ∧ 0<σ*((H (f t)).re-(H p).re)) ∧
      JoinedIn (V ∩ {w|0<σ*((H w).re-(H p).re)}) (g 1) (f 1)) : p=q := by
  let D:=connectedComponentIn V p
  have dv:D⊆V:=connectedComponentIn_subset _ _
  have op:IsOpen D:=vo.connectedComponentIn
  let hh:=H ∘ (Subtype.val:D→M)
  have ps:p∈D:=mem_connectedComponentIn pin
  have both {g f:C(unitInterval,M)} (g0:g 0=p) (ins:∀t,g t∈V ∧ f t∈V)
      {B:Set M}(cap:JoinedIn (V ∩ B) (g 1) (f 1)):
      (∀t,g t∈D) ∧ (∀t,f t∈D) ∧ JoinedIn (D ∩ B) (g 1) (f 1) := by
    have gl:=track_in_one_component g (fun t=>(ins t).1) 0 (g0 ▸ ps)
    obtain ⟨k,inK⟩:=cap
    have kl:=track_in_one_component k.toContinuousMap (fun t=>(inK t).1) 0 (k.source ▸ gl 1)
    exact ⟨gl,track_in_one_component f (fun t=>(ins t).2) 1 (k.target ▸ kl 1),k,fun t=>⟨kl t,(inK t).2⟩⟩
  have qs:q∈D:=by
    obtain ⟨g,f,g0,f0,_,_,ins,_,cap⟩:=arms 1 (Or.inl rfl)
    rw [←f0];exact (both g0 ins cap).2.1 0
  let P:D:=⟨p,ps⟩
  let Q:D:=⟨q,qs⟩
  have mid:IsLocalHomeomorphOn hh {w|(hh w).re=(hh P).re}:=reg.comp
    op.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn (fun w hw=>⟨dv w.property,hw⟩)
  suffices eq:P=Q by exact congrArg Subtype.val eq
  apply a_pair_of_distinct_projection_hits_in_an_actual_open_disk_cannot_have_two_sided_material_track_access (p:=P) (q:=Q) disk hh (hc.comp continuous_subtype_val) same mid
  intro σ sg
  obtain ⟨g,f,g0,f0,gi,fi,ins,positive,cap⟩:=arms σ sg
  obtain ⟨gl,fl,k,kin⟩:=both g0 ins cap
  let G:C(unitInterval,D):=⟨fun t=>⟨g t,gl t⟩,g.continuous.subtype_mk _⟩
  let F:C(unitInterval,D):=⟨fun t=>⟨f t,fl t⟩,f.continuous.subtype_mk _⟩
  let cpath:Path (G 1) (F 1):=⟨⟨fun t=>⟨k t,(kin t).1⟩,k.continuous.subtype_mk _⟩,Subtype.ext k.source,Subtype.ext k.target⟩
  exact ⟨G,F,Subtype.ext g0,Subtype.ext f0,fun _ _ eq=>gi (congrArg Subtype.val eq),
    fun _ _ eq=>fi (congrArg Subtype.val eq),positive,cpath,fun t=>(kin t).2⟩

/-- The paths, joining caps, and projection are stated on the actual
surface. The off-origin disk theorem supplies the topology internally. -/
theorem every_small_scaled_physical_ellipsoid_excludes_distinct_middle_hits_whose_tracks_are_capped_in_both_halfspaces
    (s:PaperSurface)(T:E3≃L[ℝ]E3){a:ℕ→ℝ}(ap:∀i,0<a i)(sh:Tendsto a atTop (𝓝 0))
    (c:E3){r:ℝ}(margin:r<‖c‖):
    let V:=fun i=>((fun q:s.carrier=>a i • T (coordinateToEuclidean (s.position q))) ⁻¹' ball c r)
    ∀ᶠ i in atTop,∀(H:s.carrier→ℂ),Continuous H→∀p q:s.carrier,p∈V i → H p=H q →
      IsLocalHomeomorphOn H (V i ∩ {w|(H w).re=(H p).re}) →
      (∀σ:ℝ,σ=1 ∨ σ= -1 → ∃g f:C(unitInterval,s.carrier),g 0=p ∧ f 0=q ∧
        Injective g ∧ Injective f ∧ (∀t,g t∈V i ∧ f t∈V i) ∧
        (∀t:unitInterval,0<t→0<σ*((H (g t)).re-(H p).re) ∧ 0<σ*((H (f t)).re-(H p).re)) ∧
        JoinedIn (V i ∩ {w|0<σ*((H w).re-(H p).re)}) (g 1) (f 1)) → p=q := by
  intro V
  let _:LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  filter_upwards [actual_off_origin_ellipsoid_eventually_has_disk_components s T a ap sh c r margin] with i disks
  intro H hc p q pin same reg arms
  obtain ⟨disk⟩:=disks p pin
  have continuous:Continuous (fun q:s.carrier=>a i • T (coordinateToEuclidean (s.position q))) :=
    (T.continuous.comp (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)).const_smul (a i)
  have vo:IsOpen (V i):=isOpen_ball.preimage continuous
  exact obstruction_in_component (M:=s.carrier) (V:=V i) (p:=p) (q:=q) vo H hc pin same disk reg arms
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_small_scaled_physical_ellipsoid_excludes_distinct_middle_hits_whose_tracks_are_capped_in_both_halfspaces
