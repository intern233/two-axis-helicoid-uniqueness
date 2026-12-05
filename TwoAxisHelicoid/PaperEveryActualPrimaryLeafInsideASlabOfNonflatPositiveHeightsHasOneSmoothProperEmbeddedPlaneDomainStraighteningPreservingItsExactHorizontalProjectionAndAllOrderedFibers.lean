import TwoAxisHelicoid.PaperTheIntrinsicPhysicalDiskOfAnyActualPrimaryLeafThroughANonflatHeightIsProperOverEveryCompactFamilyOfEntirelyNonflatHeights
import TwoAxisHelicoid.PaperEveryOpenPositivePhysicalHeightSlabAdmitsAnExplicitSmoothStraighteningOntoAllThreeSpaceThatPreservesEveryHorizontalFiberAndItsStrictVerticalOrder
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
/-- The whole intersection of one individual true nonflat leaf with a slab of nonflat heights has a smooth closed embedded realization in three-space on an open plane domain. The spatial height is reparametrized by one common strict order isomorphism and the original horizontal map is unchanged. -/
theorem FirstMergerRawBlowdown.the_whole_intersection_of_a_single_genuine_primary_gap_leaf_with_a_nonflat_slab_has_a_proper_regular_global_realization_preserving_the_original_horizontal_map_and_vertical_order
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n x:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)(xr:x∈D.L\D.P)(xf:¬IsFlatBlowdownPlane D.atlas n (inner ℝ n x))
    {b:ℝ}(bp:0<b)(gap:∀t∈Ioo (0:ℝ) b,¬IsFlatBlowdownPlane D.atlas n t):
    let H:=innerSL ℝ n
    let P:=concentrationPlaneProjection flat.1
    let V:={q:E3|H q∈Ioo (0:ℝ) b}
    ∃(Ω:TopologicalSpace.Opens ℂ)(e:Ω≃ₜ↥(D.atlas.leaf x∩V))(Z:ℂ→E3)(Y:ℂ→Fin 3→ℝ),
      (∀p:Ω,(e p).val=Z p.val) ∧ (∀z,P (coordinateToEuclidean (Y z))=P (Z z)) ∧
      (∀p q:Ω,H (coordinateToEuclidean (Y p))<H (coordinateToEuclidean (Y q)) ↔ H (Z p)<H (Z q)) ∧
      IsClosedEmbedding (fun p:Ω=>Y p) ∧
      (∀z∈Ω,ContDiffAt ℝ ∞ Z z ∧ Injective (fderiv ℝ Z z)) ∧
      ∀z∈Ω,ContDiffAt ℝ ∞ Y z ∧ Injective (fderiv ℝ Y z):=by
  classical
  intro H P V
  obtain ⟨_,close,j,Z,real,geo,_⟩:=D.the_physical_disk_of_any_actual_leaf_through_a_nonflat_height_is_closed_at_all_nonflat_heights_and_is_proper_over_all_compact_subsets_of_their_union flat xr xf
  obtain ⟨F,G,fs,gs,inv,onto,pres,ord⟩:=every_open_physical_slab_has_a_smooth_vertical_straightening_with_a_globally_smooth_inverse_and_unchanged_horizontal_projection flat.1 bp
  have zv:IsOpen V:=isOpen_Ioo.preimage H.continuous
  have zs(z:ℂ)(hz:z∈complexUnitDisk):ContDiffAt ℝ ∞ Z z:=by
    have an:AnalyticAt ℝ (surfaceCartesianEquiv ∘ Z) z:=analyticAt_pi_iff.mpr (fun i=>_root_.HarmonicAt.analyticAt (((geo z hz).1.comp_CLM surfaceCartesianEquiv.toContinuousLinearMap).comp_CLM (ContinuousLinearMap.proj i)))
    exact (coordinateToEuclidean.contDiff.contDiffAt.comp z an.contDiffAt).congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t=>(surfaceEuclidean_toCartesian (Z t)).symm))
  have zc:ContinuousOn Z complexUnitDisk:=fun z hz=>(zs z hz).continuousAt.continuousWithinAt
  let Ω:TopologicalSpace.Opens ℂ:=⟨complexUnitDisk∩Z ⁻¹' V,zc.isOpen_inter_preimage unitDiskOpen.isOpen zv⟩
  let k:Ω→RiemannUnitDisk:=fun p=>⟨p.val,p.property.1⟩
  have kc:Continuous k:=Continuous.subtype_mk continuous_subtype_val _
  let f:Ω→↥(D.atlas.leaf x∩V):=fun p=>⟨Z p.val,⟨(real (k p)) ▸ (j (k p)).property,p.property.2⟩⟩
  let g:↥(D.atlas.leaf x∩V)→Ω:=fun q=>⟨(j.symm ⟨q.val,q.property.1⟩).val,⟨(j.symm ⟨q.val,q.property.1⟩).property,by
    have e:=real (j.symm ⟨q.val,q.property.1⟩)
    rw [j.apply_symm_apply] at e
    change Z (j.symm ⟨q.val,q.property.1⟩).val∈V
    rw [←e];exact q.property.2⟩⟩
  have eqk(p:Ω):j (k p)=⟨(f p).val,(f p).property.1⟩:=Subtype.ext (real (k p))
  have gf(p:Ω):g (f p)=p:=by
    apply Subtype.ext
    change (j.symm ⟨(f p).val,(f p).property.1⟩).val=p.val
    rw [←eqk,j.symm_apply_apply]
  have fg(q:↥(D.atlas.leaf x∩V)):f (g q)=q:=by
    apply Subtype.ext
    change Z _=q.val
    exact (real (j.symm ⟨q.val,q.property.1⟩)).symm.trans (congrArg Subtype.val (j.apply_symm_apply ⟨q.val,q.property.1⟩))
  have fc:Continuous f:=Continuous.subtype_mk (zc.comp_continuous continuous_subtype_val (fun p:Ω=>p.property.1)) _
  have gc:Continuous g:=Continuous.subtype_mk (continuous_subtype_val.comp (j.symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val (fun q:↥(D.atlas.leaf x∩V)=>q.property.1)))) _
  let e:Ω≃ₜ↥(D.atlas.leaf x∩V):=⟨⟨f,g,gf,fg⟩,fc,gc⟩
  let W:=F ∘ Z
  let Y:=surfaceCartesianEquiv ∘ W
  have wsm(z:ℂ)(hz:z∈Ω):ContDiffAt ℝ ∞ W z:=(fs _ hz.2).comp z (zs z hz.1)
  have ysm(z:ℂ)(hz:z∈Ω):ContDiffAt ℝ ∞ Y z:=surfaceCartesianEquiv.contDiff.contDiffAt.comp z (wsm _ hz)
  have wDom:Continuous (fun p:Ω=>W p):=continuousOn_iff_continuous_domRestrict.mp (fun z hz=>(wsm z hz).continuousAt.continuousWithinAt)
  have pEmb:IsEmbedding (fun p:Ω=>Z p):=Topology.IsEmbedding.subtypeVal.comp e.isEmbedding
  have eqfun:G ∘ (fun p:Ω=>W p)=(fun p:Ω=>Z p):=funext (fun p=>inv _ p.property.2)
  have wEmb:IsEmbedding (fun p:Ω=>W p):=Topology.IsEmbedding.of_comp wDom gs.continuous (eqfun ▸ pEmb)
  have image:range (fun p:Ω=>W p)=G ⁻¹' closure (D.atlas.leaf x):=by
    ext v
    constructor
    · rintro ⟨p,rfl⟩;change G (F (Z p))∈closure (D.atlas.leaf x);rw [inv _ p.property.2]
      exact subset_closure (f p).property.1
    · intro hv
      have gv:G v∈V:=(onto v).2
      have inLeaf:G v∈D.atlas.leaf x:=close ▸ (show G v∈closure (D.atlas.leaf x) ∩ {z:E3|¬IsFlatBlowdownPlane D.atlas n (inner ℝ n z)} from ⟨hv,gap _ gv⟩)
      let p:↥(D.atlas.leaf x∩V):=⟨G v,inLeaf,gv⟩
      exact ⟨e.symm p,congrArg F (congrArg Subtype.val (e.apply_symm_apply p)) |>.trans (onto v).1⟩
  have closed:IsClosedEmbedding (fun p:Ω=>W p):=⟨wEmb,image ▸ isClosed_closure.preimage gs.continuous⟩
  have physical(z:ℂ):coordinateToEuclidean (Y z)=W z:=surfaceEuclidean_toCartesian _
  refine ⟨Ω,e,Z,Y,fun _=>rfl,fun z=>(congrArg P (physical z)).trans (pres (Z z)).1,?_,surfaceCartesianEquiv.toHomeomorph.isClosedEmbedding.comp closed,fun z hz=>⟨zs _ hz.1,(geo z hz.1).2.2⟩,?_⟩
  · intro p q
    rw [physical,physical]
    exact ord _ p.property.2 _ q.property.2
  · intro z hz
    refine ⟨ysm z hz,?_⟩
    have near:∀ᶠ t in 𝓝 z,t∈Ω:=Ω.isOpen.mem_nhds hz
    have localEq:G ∘ W=ᶠ[𝓝 z]Z:=near.mono (fun t ht=>inv _ ht.2)
    have dG:fderiv ℝ (G ∘ W) z=(fderiv ℝ G (W z)).comp (fderiv ℝ W z):=fderiv_comp _ (gs.contDiffAt.differentiableAt (by simp)) ((wsm z hz).differentiableAt (by simp))
    have wi:Injective (fderiv ℝ W z):=by
      intro v u h
      apply (geo z hz.1).2.2
      rw [←localEq.fderiv_eq,dG]
      exact congrArg (fderiv ℝ G (W z)) h
    have dY:fderiv ℝ Y z=surfaceCartesianEquiv.toContinuousLinearMap.comp (fderiv ℝ W z):=(surfaceCartesianEquiv.hasFDerivAt.comp _ ((wsm z hz).differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [dY];exact surfaceCartesianEquiv.injective.comp wi
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.the_whole_intersection_of_a_single_genuine_primary_gap_leaf_with_a_nonflat_slab_has_a_proper_regular_global_realization_preserving_the_original_horizontal_map_and_vertical_order

