import TwoAxisHelicoid.PaperTheInteriorCrossingForcedByASingleTransverseReturnOnAClosedSmoothPlaneDomainHasOppositeOrZeroVerticalComponentOfItsActualContinuouslyOrientedUnitNormal
import TwoAxisHelicoid.PaperAnyTwoRegularPlaneParametersWithIdenticalHorizontalProjectionHaveExactlyPositiveProportionalOriginalSignedVerticalUnitNormalComponentsAtEveryCommonParameter
import TwoAxisHelicoid.PaperEveryActualPrimaryLeafInsideASlabOfNonflatPositiveHeightsHasOneSmoothProperEmbeddedPlaneDomainStraighteningPreservingItsExactHorizontalProjectionAndAllOrderedFibers
import TwoAxisHelicoid.PaperInEveryCompactRegularCentralFaceWindowTheTrueHorizontalDifferentialIsNonsingularInAnyGenuineRegularParameterOfEverySufficientlyLowPositivePrimaryLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
/-- One real oriented normal field on the original leaf slab works for all sufficiently low traces. In each nonclosed return interval there is a point of the identical leaf with strictly opposite vertical normal component to every point of this whole turn. -/
theorem FirstMergerRawBlowdown.every_sufficiently_low_actual_nonclosed_return_on_one_fixed_primary_leaf_skips_a_strictly_opposite_crossing_for_one_continuous_original_physical_unit_normal_chosen_once_for_the_whole_leaf_slab
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0)(β:C(unitInterval,E3))(loop:β 1=β 0)
    (regular:∀t,β t∉D.P)(level:∀t,inner ℝ n (β t)=0){b:ℝ}(bp:0<b)
    (gap:∀h∈Ioo (0:ℝ) b,¬IsFlatBlowdownPlane D.atlas n h):
    let H:=innerSL ℝ n
    let P:=concentrationPlaneProjection flat.1
    ∃r>0,∀(x:E3),x∈D.L\D.P→¬IsFlatBlowdownPlane D.atlas n (H x)→
      let A:=D.atlas.leaf x∩{v:E3|H v∈Ioo (0:ℝ) b}
      ∃(N:E3→E3)(Ω:TopologicalSpace.Opens ℂ)(e:Ω≃ₜ↥A)(Z:ℂ→E3),
        (∀p:Ω,(e p).val=Z p ∧ N (Z p)=euclideanUnitChartNormal (surfaceCartesianEquiv ∘ Z) p ∧
          ContDiffAt ℝ ∞ Z p ∧ Injective (fderiv ℝ Z p)) ∧ ContinuousOn N A ∧
        (∀t,∀w∈A,P w=P (β t)→H w<r→inner ℝ n (N w)≠0) ∧
        ∀γ:C(unitInterval,E3),(∀t,γ t∈D.atlas.leaf x ∧ P (γ t)=P (β t) ∧ H (γ t)∈Ioo (0:ℝ) r)→
        H (γ 0)≠H (γ 1)→∃w∈D.atlas.leaf x,P w=P (β 0) ∧ H w∈Ioo (min (H (γ 0)) (H (γ 1))) (max (H (γ 0)) (H (γ 1))) ∧
          ∀t,(inner ℝ n (N (γ t)))*(inner ℝ n (N w))<0:=by
  classical
  intro H P
  obtain ⟨ρ,rp,patch⟩:=D.every_compact_regular_bottom_face_window_has_one_positive_threshold_for_true_projectively_nonsingular_disks_on_all_its_sufficiently_low_positive_material_sheets flat (isCompact_range β.continuous) (by rintro _ ⟨t,rfl⟩;exact regular t)
  let r:=min ρ b
  refine ⟨r,lt_min rp bp,?_⟩
  intro x xr xf A
  let V:={v:E3|H v∈Ioo (0:ℝ) b}
  obtain ⟨Ω,e,Z,Y,real,proj,order,emb,regZ,regY⟩:=D.the_whole_intersection_of_a_single_genuine_primary_gap_leaf_with_a_nonflat_slab_has_a_proper_regular_global_realization_preserving_the_original_horizontal_map_and_vertical_order flat xr xf bp gap
  let C:=surfaceCartesianEquiv ∘ Z
  let Ny:=euclideanUnitChartNormal Y
  let Nz:=euclideanUnitChartNormal C
  let N(v:E3):E3:=if h:v∈A then Nz ((e.symm ⟨v,h⟩).val) else 0
  have field(p:Ω):N (Z p)=Nz p:=by
    have inside:Z p∈A:=(real p) ▸ (e p).property
    have e':(⟨Z p,inside⟩:A)=e p:=Subtype.ext (real p).symm
    simp only [N,dite_true,inside,e',e.symm_apply_apply]
  have cz(p:Ω):ContDiffAt ℝ ∞ C p:=surfaceCartesianEquiv.contDiff.contDiffAt.comp p.val (regZ p p.property).1
  have ci(p:Ω):Injective (fderiv ℝ C p):=by
    have d:fderiv ℝ C p=surfaceCartesianEquiv.toContinuousLinearMap.comp (fderiv ℝ Z p):=(surfaceCartesianEquiv.hasFDerivAt.comp _ ((regZ p p.property).1.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [d];exact surfaceCartesianEquiv.injective.comp (regZ p p.property).2
  have normalCont:Continuous (fun p:Ω=>Nz p):=continuous_iff_continuousAt.mpr (fun p=>(euclideanUnitChartNormal_contDiffAt ((cz p).of_le (by norm_num)) (ci p)).continuousAt.comp continuous_subtype_val.continuousAt)
  have nc:ContinuousOn N A:=by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply (normalCont.comp e.symm.continuous).congr
    intro v
    change Nz (e.symm v).val=N v.val
    have mem:v.val∈A:=v.property
    simp only [N,dite_true,mem]
  let Yv:=fun z:ℂ=>coordinateToEuclidean (Y z)
  have trueTr(t:unitInterval)(p:Ω)(pr:P (Z p)=P (β t))(low:H (Z p)<r):Injective (fderiv ℝ (P ∘ Yv) p):=by
    have ownP:Z p∈D.atlas.leaf x:=(real p) ▸ (e p).property.1
    have inV:Z p∈V:=(real p) ▸ (e p).property.2
    have near:dist (Z p) (β t)<ρ:=by
      have d:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 (Z p) (β t)
      change _≤dist (P (Z p)) (P (β t))+|H (Z p)-H (β t)| at d
      rw [pr,dist_self,zero_add,show H (β t)=0 from level t,sub_zero,abs_of_pos inV.1] at d
      exact d.trans_lt (low.trans_le (min_le_left _ _))
    obtain ⟨R,X,Rp,x0,own,xs,trans⟩:=patch _ (mem_range_self t) _ (D.atlas.leaf_subset_regular xr ownP) near inV.1 (low.trans_le (min_le_left _ _))
    have same:D.atlas.leaf (Z p)=D.atlas.leaf x:=(D.atlas.leaf_eq_or_disjoint _ _).resolve_right (fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) ownP)
    have nv:∀ᶠ v in 𝓝 (0:ℂ),X v∈V:=xs.continuousAt (show V∈𝓝 (X 0) from (isOpen_Ioo.preimage H.continuous).mem_nhds (x0 ▸ inV))
    have image:∀ᶠ v in 𝓝 (0:ℂ),X v∈D.atlas.leaf x∩V:=by filter_upwards [ball_mem_nhds (0:ℂ) Rp,nv] with v vh vv;exact ⟨same ▸ own v vh,vv⟩
    rw [show P ∘ Yv=P ∘ Z from funext proj]
    exact a_projectively_regular_actual_sheet_inside_an_embedded_plane_domain_forces_the_domain_projection_differential_to_be_invertible_at_its_center Ω e Z X P p real (regZ _ p.property).1 (regZ _ p.property).2 xs x0 image trans
  have physical(z:ℂ):coordinateToEuclidean (C z)=Z z:=surfaceEuclidean_toCartesian _
  have mult(p:Ω):∃c>0,inner ℝ n (Ny p)=c*inner ℝ n (Nz p):=
    preserving_the_horizontal_projection_of_a_regular_plane_parameter_multiplies_its_actual_signed_vertical_unit_normal_component_by_a_strictly_positive_number flat.1 Y C ((regY _ p.property).1.differentiableAt (by simp)) ((cz p).differentiableAt (by simp)) (regY _ p.property).2 (ci p) (fun z=>(proj z).trans (congrArg P (physical z)).symm)
  have notZero(t:unitInterval)(w:E3)(mem:w∈A)(pr:P w=P (β t))(low:H w<r):inner ℝ n (N w)≠0:=by
    let p:=e.symm ⟨w,mem⟩
    have eq:Z p=w:=(real p).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨w,mem⟩))
    have good:=trueTr t p (eq ▸ pr) (eq ▸ low)
    have val:=the_actual_continuously_oriented_unit_normal_of_a_regular_physical_parameter_has_nonzero_vertical_component_at_every_projectively_regular_point flat.1 Y ((regY _ p.property).1.differentiableAt (by simp)) (regY _ p.property).2 good
    obtain ⟨c,_,m⟩:=mult p
    rw [←eq,field]
    exact fun zero=>val (m.trans (by rw [zero,mul_zero]))
  refine ⟨N,Ω,e,Z,fun p=>⟨real p,field p,regZ _ p.property⟩,nc,notZero,?_⟩
  intro γ data distinct
  have memV(t:unitInterval):γ t∈V:=⟨(data t).2.2.1,(data t).2.2.2.trans_le (min_le_right _ _)⟩
  let γ':C(unitInterval,Ω):=⟨fun t=>e.symm ⟨γ t,(data t).1,memV t⟩,e.symm.continuous.comp (γ.continuous.subtype_mk _)⟩
  have eγ(t:unitInterval):Z (γ' t)=γ t:=(real (γ' t)).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨γ t,(data t).1,memV t⟩))
  have tr(t:unitInterval):Injective (fderiv ℝ (P ∘ Yv) (γ' t)):=trueTr t _ (eγ t ▸ (data t).2.1) (eγ t ▸ (data t).2.2.2)
  have pγ(t:unitInterval):P (Yv (γ' t))=P (β t):=(proj _).trans ((congrArg P (eγ t)).trans (data t).2.1)
  have ee:P (Yv (γ' 0))=P (Yv (γ' 1)):=(pγ 0).trans ((congrArg P loop.symm).trans (pγ 1).symm)
  have helper(p q:Ω)(η:C(unitInterval,Ω))(a0:η 0=p)(a1:η 1=q)(trs:∀t,Injective (fderiv ℝ (P ∘ Yv) (η t)))
      (pe:P (Yv p)=P (Yv q))(h:H (Z p)<H (Z q)):
      ∃w:Ω,P (Z w)=P (Yv p) ∧ H (Z w)∈Ioo (H (Z p)) (H (Z q)) ∧ inner ℝ n (Nz p)*inner ℝ n (Nz w)≤0:=by
    have py:P (Yv (η 0))=P (Yv (η 1)):=by rw [a0,a1];exact pe
    have hy:H (Yv (η 0))<H (Yv (η 1)):=by rw [a0,a1];exact (order p q).mpr h
    obtain ⟨w,pw,hw,opp⟩:=a_genuine_transverse_vertical_return_on_a_proper_embedded_plane_domain_forces_an_internal_fiber_crossing_with_oppositely_oriented_or_tangent_actual_unit_normal Ω Y emb regY flat.1 η trs py hy
    change P (Yv w)=P (Yv (η 0)) at pw
    change H (Yv w)∈Ioo (H (Yv (η 0))) (H (Yv (η 1))) at hw
    rw [a0] at pw
    rw [a0,a1] at hw
    change inner ℝ n (Ny (η 0))*inner ℝ n (Ny w)≤0 at opp
    rw [a0] at opp
    obtain ⟨a,ap,m₁⟩:=mult p
    obtain ⟨b,bp,m₂⟩:=mult w
    rw [m₁,m₂] at opp
    refine ⟨w,(proj w).symm.trans pw,⟨(order p w).mp hw.1,(order w q).mp hw.2⟩,?_⟩
    apply nonpos_of_mul_nonpos_right (a:=(a*b)) _ (mul_pos ap bp)
    nlinarith only [opp]
  have liftSign(w:Ω)(p₀:unitInterval)(pr:P (Z w)=P (β 0))(low:H (Z w)<r)
      (opp:inner ℝ n (Nz (γ' p₀))*inner ℝ n (Nz w)≤0):
      ∀t,(inner ℝ n (N (γ t)))*(inner ℝ n (N (Z w)))<0:=by
    let f:=fun t:unitInterval=>(inner ℝ n (N (γ t)))*(inner ℝ n (N (Z w)))
    have fc:Continuous f:=(continuous_const.inner (nc.comp_continuous γ.continuous (fun t=>⟨(data t).1,memV t⟩))).mul continuous_const
    have znot:=notZero 0 (Z w) ((real w) ▸ (e w).property) pr low
    have nz(t:unitInterval):f t≠0:=mul_ne_zero (notZero t _ ⟨(data t).1,memV t⟩ (data t).2.1 (data t).2.2.2) znot
    have at0:f p₀<0:=lt_of_le_of_ne (by change _ * _ ≤0;rw [←eγ p₀,field,field];exact opp) (nz p₀)
    intro t
    by_contra! pos
    obtain ⟨s,zero⟩:=intermediate_value_univ (f:=f) p₀ t fc (show (0:ℝ)∈Icc (f p₀) (f t) from ⟨at0.le,pos⟩)
    exact nz s zero
  rcases lt_or_gt_of_ne distinct with lo|hi
  · have ord:H (Z (γ' 0))<H (Z (γ' 1)):=by rw [eγ,eγ];exact lo
    obtain ⟨w,pw,hw,opp⟩:=helper (γ' 0) (γ' 1) γ' rfl rfl tr ee ord
    rw [eγ,eγ] at hw
    have pr:=pw.trans (pγ 0)
    exact ⟨Z w,(real w) ▸ (e w).property.1,pr,by simpa only [min_eq_left lo.le,max_eq_right lo.le] using hw,liftSign w 0 pr (hw.2.trans (data 1).2.2.2) opp⟩
  · let rev:C(unitInterval,Ω):=⟨γ' ∘ unitInterval.symm,γ'.continuous.comp unitInterval.continuous_symm⟩
    have ord:H (Z (γ' 1))<H (Z (γ' 0)):=by rw [eγ,eγ];exact hi
    obtain ⟨w,pw,hw,opp⟩:=helper (γ' 1) (γ' 0) rev (by simp [rev]) (by simp [rev]) (fun t=>tr _) ee.symm ord
    rw [eγ,eγ] at hw
    have pr:=pw.trans ((pγ 1).trans (congrArg P loop))
    exact ⟨Z w,(real w) ▸ (e w).property.1,pr,by simpa only [min_eq_right hi.le,max_eq_left hi.le] using hw,liftSign w 1 pr (hw.2.trans (data 0).2.2.2) opp⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.every_sufficiently_low_actual_nonclosed_return_on_one_fixed_primary_leaf_skips_a_strictly_opposite_crossing_for_one_continuous_original_physical_unit_normal_chosen_once_for_the_whole_leaf_slab

