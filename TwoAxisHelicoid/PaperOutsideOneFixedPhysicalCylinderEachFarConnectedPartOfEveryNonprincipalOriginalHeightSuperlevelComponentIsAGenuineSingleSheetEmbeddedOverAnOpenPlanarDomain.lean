import TwoAxisHelicoid.PaperAConnectedLocallyProjectedOrderedSurfaceWithCompactUpperMaterialOverEveryLocalBaseWindowHasAtMostOneSheetAboveEveryPointOfItsImage
import TwoAxisHelicoid.PaperOutsideASufficientlyLargeOriginalCylinderEveryNonprincipalPositiveHeightComponentLiesInAnyAssignedEquatorialConeAndItsMeasuredMaterialNormalIsUniformlyTransverseToTheProjectionPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace

/-- Each connected far part of a secondary positive component is a single
actual graph. This applies simultaneously to every point and every larger
cutoff cylinder, with no conditions on the number of such components. -/
theorem beyond_one_physical_cylinder_each_connected_far_part_of_every_nonprincipal_original_height_superlevel_component_is_openly_embedded_by_its_true_horizontal_projection
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m)(c:ℝ):
    let X:=coordinateToEuclidean ∘ s.position
    let f:=concentrationPlaneProjection mu ∘ X
    let H:=fun v:s.carrier=>inner ℝ (X v) m
    ∃o:s.carrier,c<H o ∧ (∀ε>0,∃B>0,∀q:s.carrier,B≤‖f q‖→c<H q→q∉connectedComponentIn {w:s.carrier|c<H w} o→|H q|<ε*‖f q‖) ∧ ∃R>0,∀T≥R,∀p:s.carrier,c<H p→T<‖f p‖→p∉connectedComponentIn {w:s.carrier|c<H w} o→
    let C:=connectedComponentIn {w:s.carrier|c<H w ∧ T<‖f w‖} p
    IsOpen C ∧ IsOpenEmbedding (fun q:C=>f q.val):=by
  classical
  intro X f H
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  let _ : LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  obtain ⟨o,ho,thin⟩:=beyond_one_far_cylinder_all_nonprincipal_original_superlevel_material_lies_in_any_prescribed_thin_equatorial_cone_and_has_true_horizontal_projection_transverse_to_its_normal s normal mu fixed c
  obtain ⟨R,rp,all⟩:=thin 1 zero_lt_one
  refine ⟨o,ho,?_,R,rp,?_⟩
  · intro ε ep
    obtain ⟨B,bp,fit⟩:=thin ε ep
    exact ⟨B,bp,fun q far up out=>(fit q far up out).1⟩
  intro T Tfar p up far exterior C
  let U:={q:s.carrier|c<H q ∧ T<‖f q‖}
  let V:={q:s.carrier|c<H q}
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  have fc:Continuous f:=(concentrationPlaneProjection mu).continuous.comp emb.continuous
  have hc:Continuous H:=emb.continuous.inner continuous_const
  have openU:IsOpen U:=(isOpen_lt continuous_const hc).inter (isOpen_lt continuous_const fc.norm)
  have cop:IsOpen C:=openU.connectedComponentIn
  have cU:C⊆U:=connectedComponentIn_subset _ _
  have pC:p∈C:=mem_connectedComponentIn ⟨up,far⟩
  have data(q:s.carrier)(qC:q∈C):|H q|<‖f q‖ ∧ inner ℝ m (N (X q))≠0:=by
    have qU:=cU qC
    have qp:q∈connectedComponentIn V p:=connectedComponentIn_mono p (show U⊆V from fun _ v=>v.1) qC
    have absent:q∉connectedComponentIn V o:=by
      intro qo
      have eq:connectedComponentIn V o=connectedComponentIn V p:=(connectedComponentIn_eq qo).trans (connectedComponentIn_eq qp).symm
      exact exterior (eq ▸ mem_connectedComponentIn up)
    obtain ⟨small,nz⟩:=all q (Tfar.trans qU.2.le) qU.1 absent
    exact ⟨(by simpa only [one_mul,H,f,X,Function.comp_apply] using small),nz⟩
  obtain ⟨nc,nu,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨_,transverse⟩:=the_original_physical_projection_is_a_local_homeomorphism_everywhere_its_normal_is_transverse s _ nc nu orth mu
  let proj:=fun q:C=>f q.val
  have charts:IsLocalHomeomorph proj:=isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr (transverse.comp cop.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn (fun (q:C) _=>(data q.val q.property).2))
  have close(q:s.carrier)(limit:q∈closure C)(qU:q∈U):q∈C:=by
    have oq:IsOpen (connectedComponentIn U q):=openU.connectedComponentIn
    obtain ⟨v,vq,vc⟩:=(mem_closure_iff.mp limit) _ oq (mem_connectedComponentIn qU)
    have eq:C=connectedComponentIn U q:=(connectedComponentIn_eq vc).trans (connectedComponentIn_eq vq).symm
    exact eq ▸ mem_connectedComponentIn qU
  have split(q:s.carrier):concentrationPlaneInclusion mu (f q)+H q • m=X q:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map mu (Or.inl (rfl:(1:ℝ)=1))).1 _
  have size(q:s.carrier):‖X q‖≤‖f q‖+|H q|:=by
    calc ‖X q‖=‖concentrationPlaneInclusion mu (f q)+H q • m‖:=congrArg norm (split q).symm
         _≤_:= (norm_add_le _ _).trans_eq (by rw [(concentrationPlaneProjection_properties mu).2.2.2,norm_smul,Real.norm_eq_abs,mu,mul_one])
  let _ : PreconnectedSpace C:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  refine ⟨cop,charts.isOpenEmbedding_of_injective ?_⟩
  apply a_connected_locally_injectively_and_openly_projected_ordered_space_proper_above_each_local_floor_projects_injectively proj (fun q:C=>H q.val) charts.continuous (hc.comp continuous_subtype_val) charts.isOpenMap
  · intro x
    obtain ⟨e,es,eq⟩:=charts x
    exact ⟨e.source,e.open_source,es,eq ▸ e.injOn⟩
  · intro z w foot height
    apply Subtype.ext
    apply emb.injective
    exact (split _).symm.trans ((congrArg₂ (fun k h=>concentrationPlaneInclusion mu k+h • m) foot height).trans (split _))
  · intro z
    have zU:=cU z.property
    let r:=‖f z.val‖
    let l:=(T+r)/2
    let u:=r+1
    let d:=(c+H z.val)/2
    have zl:l<r:=by change (T+‖f z.val‖)/2<‖f z.val‖;linarith only [zU.2]
    have tl:T<l:=by change T<(T+‖f z.val‖)/2;linarith only [zU.2]
    have dh:d<H z.val:=by change (c+H z.val)/2<H z.val;linarith only [zU.1]
    have cd:c<d:=by change c<(c+H z.val)/2;linarith only [zU.1]
    let W:={y:ℂ|‖y‖∈Ioo l u}
    have wo:IsOpen W:=isOpen_Ioo.preimage continuous_norm
    have inW:proj z∈W:=⟨zl,by change r<r+1;linarith⟩
    let K:={q:s.carrier|‖f q‖∈Icc l u ∧ H q∈Icc d u}∩closure C
    have ck:IsClosed K:=((isClosed_Icc.preimage fc.norm).inter (isClosed_Icc.preimage hc)).inter isClosed_closure
    have kcC:K⊆C:=fun q hq=>close q hq.2 ⟨cd.trans_le hq.1.2.1,tl.trans_le hq.1.1.1⟩
    have bounded:K⊆X ⁻¹' closedBall 0 (2*u):=by
      intro y h
      apply mem_closedBall_zero_iff.mpr
      have hy:=data y (kcC h)
      linarith only [size y,hy.1,h.1.1.2]
    have compactK:IsCompact K:=(emb.isProperMap.isCompact_preimage (isCompact_closedBall (0:E3) (2*u))).of_isClosed_subset ck bounded
    have subK:IsCompact ((Subtype.val:C→s.carrier) ⁻¹' K):=IsEmbedding.subtypeVal.isInducing.isCompact_preimage' compactK (by simpa only [Subtype.range_coe] using kcC)
    refine ⟨W,wo.mem_nhds inW,d,dh,_,subK,?_⟩
    intro y yf yh
    have yr:‖f y.val‖∈Ioo l u:=yf
    exact ⟨⟨⟨yr.1.le,yr.2.le⟩,yh,(le_abs_self _).trans ((data _ y.property).1.le.trans yr.2.le)⟩,subset_closure y.property⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.beyond_one_physical_cylinder_each_connected_far_part_of_every_nonprincipal_original_height_superlevel_component_is_openly_embedded_by_its_true_horizontal_projection
