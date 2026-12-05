import TwoAxisHelicoid.PaperAtEveryFixedFarPhysicalEquatorialAnnulusOfAnOriginalUnmarkedMinimalTorusAllDistinctMaterialSheetsHaveACommonPositiveTrueHeightSeparationAcrossAllItsFibers
import TwoAxisHelicoid.PaperTheCompleteTrueNormalOpenMaterialSlabBetweenTwoOrderedOriginalSheetsOverASimplyConnectedParameterDomainIsExhaustedByOneGlobalOrderedFiniteArrayOfActualContinuousMaterialLifts
import TwoAxisHelicoid.PaperTransportedPhysicalSheetCount
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- The witnesses are actual continuous material points. Their number and
strict vertical order hold on the entire connected parameter family,
including an outward-infinite annular sector when used as the base. -/
theorem in_the_true_far_equatorial_cone_every_actual_sheet_between_two_ordered_original_material_families_over_a_simply_connected_base_is_one_of_finitely_many_exhaustive_global_strictly_ordered_material_lifts
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection mu
    ∃η>0,∃δ>0,∀a∈Ioo (0:ℝ) δ,∀{K:Type}[TopologicalSpace K][T2Space K][SimplyConnectedSpace K][LocallyPathConnectedSpace K],
    ∀(o:K)(γ:C(K,ℂ))(u v:C(K,s.carrier)),
    let Y:=fun p:s.carrier=>a • X p
    let H:=fun p:s.carrier=>inner ℝ (Y p) m
    (∀k,1≤‖γ k‖ ∧ P (Y (u k))=γ k ∧ P (Y (v k))=γ k ∧ H (u k)<H (v k) ∧
        |H (u k)|≤8*η*‖γ k‖ ∧ |H (v k)|≤8*η*‖γ k‖) →
    let L:=fun k=>{p:s.carrier|P (Y p)=γ k ∧ H p∈Ioo (H (u k)) (H (v k))}
    (L o).Finite ∧ ∃G:Fin (Nat.card (L o))→C(K,s.carrier),
      (∀k,StrictMono (fun i=>H (G i k))) ∧ ∀k,range (fun i=>G i k)=L k:=by
  classical
  intro X P
  have choice:=a_fixed_unit_plane_physically_sampled_at_all_scales_is_itself_a_constant_choice_of_the_original_sampled_plane X _ mu fixed
  obtain ⟨η,ηp,go⟩:=at_each_single_fixed_physical_radius_in_any_tracked_annulus_all_original_material_inside_its_invariant_height_cone_approaches_the_same_actually_sampled_plane_to_arbitrarily_high_accuracy_independent_of_the_tracking_tolerance s normal choice
  obtain ⟨δ,δp,all⟩:=go η ⟨ηp,le_rfl⟩ (1/8) (by norm_num)
  refine ⟨η,ηp,δ,δp,?_⟩
  intro a ab K _ _ _ _ o γ u v Y H data L
  let J:=concentrationPlaneInclusion mu
  have emb:IsClosedEmbedding Y:=(Homeomorph.smulOfNeZero a ab.1.ne').isClosedEmbedding.comp (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding)
  have decomp:∀p:s.carrier,J (P (Y p))+H p • m=Y p:=fun p=>(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map mu (Or.inl (rfl:(1:ℝ)=1))).1 _
  have hc:Continuous H:=emb.continuous.inner continuous_const
  let hu:C(K,ℝ):=⟨H ∘ u,hc.comp u.continuous⟩
  let hv:C(K,ℝ):=⟨H ∘ v,hc.comp v.continuous⟩
  have you(k:K):J (γ k)+hu k • m=Y (u k):=(data k).2.1 ▸ decomp (u k)
  have why(k:K):J (γ k)+hv k • m=Y (v k):=(data k).2.2.1 ▸ decomp (v k)
  have sorted(k:K):hu k<hv k:=(data k).2.2.2.1
  have reads(k:K)(h:ℝ)(p:s.carrier)(eq:J (γ k)+h • m=Y p):P (Y p)=γ k ∧ H p=h:=by
    constructor
    · rw [←eq,map_add,map_smul,show P m=0 from (concentrationPlaneProjection_properties mu).2.1,smul_zero,add_zero,(concentrationPlaneProjection_properties mu).1]
    · change inner ℝ (Y p) m=h
      have plane:= (normalReferencePlane_mem m _).mp ((normalReferencePlaneCoordinates mu) (γ k)).property
      rw [←eq,inner_add_left,show inner ℝ (J (γ k)) m=0 from plane,real_inner_smul_left,real_inner_self_eq_norm_sq,mu,one_pow,mul_one,zero_add]
  obtain ⟨nc,_,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have transv(k:K)(h:ℝ)(between:h∈Icc (hu k) (hv k))(p:s.carrier)(eq:J (γ k)+h • m=Y p):inner ℝ m (N (X p))≠0:=by
    obtain ⟨foot,height⟩:=reads k h p eq
    have ub:=abs_le.mp (data k).2.2.2.2.1
    have vb:=abs_le.mp (data k).2.2.2.2.2
    have low:|inner ℝ (a • X p) m|≤8*η*‖γ k‖:=by change |H p|≤_;rw [height];exact abs_le.mpr ⟨ub.1.trans between.1,between.2.trans vb.2⟩
    have pole:=(all a ab ‖γ k‖ (data k).1 m mu (Or.inl (by rw [sub_self,norm_zero];exact ηp.le)) p (congrArg norm foot) low).2
    have hg:‖N (X p)-m‖≤2*(1/8:ℝ) ∨ ‖N (X p)+m‖≤2*(1/8:ℝ):=pole.imp (fun v=>v.le.trans (by norm_num)) (fun v=>v.le.trans (by norm_num))
    have size:=(near_either_fixed_normal_pole_the_vertical_component_is_separated_from_zero_and_the_horizontal_component_is_small mu hg).1
    intro z;rw [real_inner_comm,z,abs_zero] at size;norm_num at size
  let A:=fun k:K=>{h:ℝ|h∈Icc (hu k) (hv k) ∧ J (γ k)+h • m∈range Y}
  let E:=fun k:K=>{h:ℝ|h∈Ioo (hu k) (hv k) ∧ J (γ k)+h • m∈range Y}
  obtain ⟨_,cover,fin⟩:=physical_normal_strip_finite_cover (Ω:=univ) isOpen_univ J (fun _=>m) Y _ emb J.contDiff.contDiffOn contDiffOn_const nc (scaled_original_surface_smooth_normal_chart s orth ab.1) γ.continuous (fun _=>mem_univ _) hu.continuous hv.continuous sorted (fun k=>⟨u k,(you k).symm⟩) (fun k=>⟨v k,(why k).symm⟩) transv
  have af:(A o).Finite:=(transported_strip_height_count A cover fin (Path.refl o)).1
  have ef:(E o).Finite:=af.subset (fun _ hz=>⟨⟨hz.1.1.le,hz.1.2.le⟩,hz.2⟩)
  have bij(k:K):Bijective (fun p:L k=>(⟨H p.val,⟨p.property.2,p.val,(p.property.1 ▸ decomp p.val).symm⟩⟩:E k)):=by
    constructor
    · intro p q e
      apply Subtype.ext
      apply emb.injective
      exact (decomp p.val).symm.trans ((congrArg₂ (fun z h=>J z+h • m) (p.property.1.trans q.property.1.symm) (congrArg Subtype.val e)).trans (decomp q.val))
    · rintro ⟨h,between,p,eq⟩
      obtain ⟨pr,ht⟩:=reads k h p eq.symm
      exact ⟨⟨p,pr,ht ▸ between⟩,Subtype.ext ht⟩
  let eqv:=Equiv.ofBijective _ (bij o)
  let _ : Finite (E o):=ef
  have lf:(L o).Finite:=Finite.of_equiv _ eqv.symm
  obtain ⟨G,footG,ord,ranges⟩:=the_entire_finite_open_fiber_between_two_ordered_original_normal_sheets_over_a_simply_connected_domain_is_exhausted_by_global_strictly_ordered_continuous_actual_material_sheets s normal ab.1 mu γ u v o (fun k=>⟨sorted k,(data k).2.1,(data k).2.2.1⟩) transv ef (Nat.card_congr eqv.symm)
  refine ⟨lf,G,ord,?_⟩
  intro k;ext p
  have full:range (fun i=>H (G i k))=E k:=ranges k
  constructor
  · rintro ⟨i,rfl⟩
    have hi:H (G i k)∈E k:=full ▸ mem_range_self i
    exact ⟨(footG i k).1,hi.1⟩
  · intro pk
    have val:H p∈E k:=⟨pk.2,p,(pk.1 ▸ decomp p).symm⟩
    obtain ⟨i,hit⟩:=(show H p∈range (fun i=>H (G i k)) from full.symm ▸ val)
    refine ⟨i,emb.injective ?_⟩
    exact (decomp _).symm.trans ((congrArg₂ (fun z h=>J z+h • m) ((footG i k).1.trans pk.1.symm) hit).trans (decomp p))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.in_the_true_far_equatorial_cone_every_actual_sheet_between_two_ordered_original_material_families_over_a_simply_connected_base_is_one_of_finitely_many_exhaustive_global_strictly_ordered_material_lifts
