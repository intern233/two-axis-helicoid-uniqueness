import TwoAxisHelicoid.PaperSingleProperProjectionEnd
import TwoAxisHelicoid.PaperPhysicalPlanarDiskFamily
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- A transverse cylinder can be restricted to a chosen material observation region open and relatively closed along the entire bounded cylinder. Sheets outside that region need not avoid the lids. -/
theorem each_transverse_material_component_between_two_relatively_empty_lids_is_one_global_section
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {σ:ℝ}(sp:0<σ){n:E3}(un:‖n‖=1){Ω:Set ℂ}(op:IsOpen Ω)(conn:IsPreconnected Ω)
    {b δ:ℝ}(dp:0<δ)(V T:Set s.carrier)(openV:IsOpen V)(closedT:IsClosed T):
    let X:=coordinateToEuclidean ∘ s.position
    let Y:=fun p=>σ • X p
    let G:=concentrationPlaneProjection un ∘ Y
    let H:=fun p=>inner ℝ (Y p) n
    let U:={p:s.carrier|G p∈Ω ∧ |H p|<b} ∩ V
    (∀p,G p∈Ω→|H p|≤b→(p∈V ↔ p∈T))→
    (∀p∈V,G p∈Ω→|H p|≠b)→
    (∀p∈U,δ≤|inner ℝ n (N (X p))|)→
    ∀p∈U,∃g:C(Ω,s.carrier),(∀z,G (g z)=z ∧ g z∈connectedComponentIn U p) ∧
      ∀q∈connectedComponentIn U p,∀hq:G q∈Ω,g ⟨G q,hq⟩=q:=by
  intro X Y G H U compatible emptyLids transverse
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  let _ : LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  let _ : PreconnectedSpace Ω:=isPreconnected_iff_preconnectedSpace.mp conn
  have cy:IsClosedEmbedding Y:=(Homeomorph.smulOfNeZero σ sp.ne').isClosedEmbedding.comp
    (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding)
  have cg:Continuous G:=(concentrationPlaneProjection un).continuous.comp cy.continuous
  have ch:Continuous H:=cy.continuous.inner continuous_const
  have ou:IsOpen U:=((op.preimage cg).inter (isOpen_lt ch.abs continuous_const)).inter openV
  have proj(v:E3):concentrationPlaneInclusion un (concentrationPlaneProjection un v)=v-inner ℝ v n • n:=by
    change (((normalReferencePlaneCoordinates un) ((normalReferencePlaneCoordinates un).symm
      ((normalReferencePlane n).orthogonalProjectionOnto v)):normalReferencePlane n):E3)=_
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection un,fixedNormalProjection_apply]
    rfl
  obtain ⟨_,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have localU:IsLocalHomeomorphOn G U:=by
    apply IsLocalHomeomorphOn.mk
    intro q hq
    have charts:=scaled_original_surface_smooth_normal_chart s orth sp q
    have cp:0≤1+1/δ:=by positivity
    exact (transverse_physical_chart_has_bounded_inverse Y (concentrationPlaneProjection un) (chartAt ℂ q)
      (mem_chart_source ℂ q) ou hq cp (charts.1.of_le (by simp)) charts.2.1
      (fun v=>uniform_transverse_tangent_projection_bound un (unit q) dp (transverse q hq) _ (charts.2.2 v))).1
  let f:U→Ω:=fun q=>⟨G q,q.2.1.1⟩
  have cf:Continuous f:=(cg.comp continuous_subtype_val).subtype_mk _
  have base:IsLocalHomeomorph ((Subtype.val:Ω→ℂ) ∘ f):=local_homeomorph_on_open_domain ou localU
  have lf:IsLocalHomeomorph f:=base.of_comp op.isOpenEmbedding_subtypeVal.isLocalHomeomorph cf
  have pf:IsProperMap f:=by
    apply isProperMap_iff_isCompact_preimage.mpr ⟨cf,?_⟩
    intro K ck
    have kv:=ck.image (continuous_subtype_val (p:=fun z:ℂ=>z∈Ω))
    obtain ⟨t,kt⟩:=kv.isBounded.subset_closedBall (0:ℂ)
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    have eq:(Subtype.val:U→s.carrier) '' (f ⁻¹' K) = G ⁻¹' ((Subtype.val:Ω→ℂ) '' K) ∩ {q| |H q|≤b} ∩ T:=by
      ext q
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact ⟨⟨⟨f v,hv,rfl⟩,v.2.1.2.le⟩,(compatible v v.2.1.1 v.2.1.2.le).mp v.2.2⟩
      · rintro ⟨⟨⟨z,hz,ez⟩,le⟩,memT⟩
        have ins:G q∈Ω:=ez ▸ z.2
        have memV:q∈V:=(compatible q ins le).mpr memT
        let v:U:=⟨q,⟨ins,lt_of_le_of_ne le (emptyLids q memV ins)⟩,memV⟩
        refine ⟨v,?_,rfl⟩
        change f v∈K
        rwa [show f v=z from Subtype.ext ez.symm]
    rw [eq]
    apply (cy.isProperMap.isCompact_preimage (isCompact_closedBall (0:E3) (t+b))).of_isClosed_subset
      (((kv.isClosed.preimage cg).inter (isClosed_le ch.abs continuous_const)).inter closedT)
    rintro q ⟨⟨hq,hh⟩,_⟩
    have bg:‖G q‖≤t:=mem_closedBall_zero_iff.mp (kt hq)
    have split:Y q=concentrationPlaneInclusion un (G q)+H q • n:=by rw [show concentrationPlaneInclusion un (G q)=Y q-H q • n from proj _];abel
    apply mem_closedBall_zero_iff.mpr
    calc ‖Y q‖ = ‖concentrationPlaneInclusion un (G q)+H q • n‖:=congrArg norm split
         _ ≤ ‖concentrationPlaneInclusion un (G q)‖+‖H q • n‖:=norm_add_le _ _
         _ ≤ t+b:=by rw [(concentrationPlaneProjection_properties un).2.2.2,norm_smul,Real.norm_eq_abs,un,mul_one];exact add_le_add bg hh
  intro p hp
  let _ : LocallyConnectedSpace U:=ou.locallyConnectedSpace
  let p':U:=⟨p,hp⟩
  let W:=connectedComponent p'
  have ow:IsOpen W:=isOpen_connectedComponent
  have cw:IsClosed W:=isClosed_connectedComponent
  let _ : PreconnectedSpace W:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponent
  let F:W→Ω:=f ∘ Subtype.val
  have proper:IsProperMap F:=pf.comp cw.isClosedEmbedding_subtypeVal.isProperMap
  have loc:IsLocalHomeomorph F:=lf.comp ow.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have inj:Injective F:=connected_ordered_proper_local_homeomorph_injective proper
    ((ch.comp (continuous_subtype_val (p:=fun q:s.carrier=>q∈U))).comp continuous_subtype_val) loc (by
      intro u v z ht
      apply Subtype.ext;apply Subtype.ext;apply cy.injective
      exact plane_projection_and_height_separate_points un (congrArg Subtype.val z) ht)
  have non: (range F).Nonempty:=⟨_,⟨⟨p',mem_connectedComponent⟩,rfl⟩⟩
  have cover:range F=univ:=IsClopen.eq_univ ⟨proper.isClosedMap.isClosed_range,loc.isOpenMap.isOpen_range⟩ non
  let e:W≃ₜΩ:=(Equiv.ofBijective F ⟨inj,range_eq_univ.mp cover⟩).toHomeomorphOfContinuousOpen proper.continuous loc.isOpenMap
  let g:C(Ω,s.carrier):=⟨fun z=>(e.symm z).1.1,continuous_subtype_val.comp (continuous_subtype_val.comp e.symm.continuous)⟩
  refine ⟨g,fun z=>⟨congrArg Subtype.val (e.apply_symm_apply z),?_⟩,?_⟩
  · rw [connectedComponentIn_eq_image hp]
    exact ⟨(e.symm z).1,(e.symm z).2,rfl⟩
  · intro q hq hgo
    rw [connectedComponentIn_eq_image hp] at hq
    obtain ⟨v,hv,rfl⟩:=hq
    exact congrArg (fun w:W=>w.1.1) (e.symm_apply_apply ⟨v,hv⟩)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_transverse_material_component_between_two_relatively_empty_lids_is_one_global_section
