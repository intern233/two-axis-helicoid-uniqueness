import TwoAxisHelicoid.PaperAtEveryFixedFarPhysicalEquatorialAnnulusOfAnOriginalUnmarkedMinimalTorusAllDistinctMaterialSheetsHaveACommonPositiveTrueHeightSeparationAcrossAllItsFibers
import TwoAxisHelicoid.PaperEveryOtherActualMaterialLiftOfASpecifiedTransverseOriginalProjectedLoopHasExactlyTheSamePositiveReturnAndTheSameFullOpenMonodromyRankAsAnyOneOfItsSheets
import TwoAxisHelicoid.PaperEveryPositiveActualOneTurnWithTransverseNormalsThroughoutTheTrackAndAllInterveningOriginalBaseFiberSheetsHasOddCompleteMaterialReturnRank
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology RealInnerProductSpace
theorem any_positive_low_original_material_lift_of_a_closed_loop_in_the_far_fixed_equatorial_cone_forces_every_other_low_lift_to_make_the_same_signed_positive_return_with_the_same_finite_odd_open_rank
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection mu
    let J:=concentrationPlaneInclusion mu
    ∃η>0,∃δ>0,∀a∈Ioo (0:ℝ) δ,∀γ:C(unitInterval,ℂ), γ 1=γ 0 → (∀t,1≤‖γ t‖) →
    let Y:=fun p:s.carrier=>a • X p
    let H:=fun p:s.carrier=>inner ℝ (Y p) m
    let good(f:C(unitInterval,s.carrier)):=∀t,P (Y (f t))=γ t ∧ |H (f t)|≤8*η*‖γ t‖
    let E(f:C(unitInterval,s.carrier)):={b:ℝ|b∈Ioo (H (f 0)) (H (f 1)) ∧ J (γ 0)+b • m∈range Y}
    ∀u:C(unitInterval,s.carrier),good u → H (u 0)<H (u 1) →
    (E u).Finite ∧ Odd (Nat.card (E u)) ∧ ∀v:C(unitInterval,s.carrier),good v →
       H (v 0)<H (v 1) ∧ (E v).Finite ∧ Nat.card (E u)=Nat.card (E v):=by
  classical
  intro X P J
  have choice:=a_fixed_unit_plane_physically_sampled_at_all_scales_is_itself_a_constant_choice_of_the_original_sampled_plane X _ mu fixed
  obtain ⟨η,ηp,go⟩:=at_each_single_fixed_physical_radius_in_any_tracked_annulus_all_original_material_inside_its_invariant_height_cone_approaches_the_same_actually_sampled_plane_to_arbitrarily_high_accuracy_independent_of_the_tracking_tolerance s normal choice
  obtain ⟨δ,δp,all⟩:=go η ⟨ηp,le_rfl⟩ (1/8) (by norm_num)
  refine ⟨η,ηp,δ,δp,?_⟩
  intro a ab γ loop far Y H good E u gu inc
  have emb:IsClosedEmbedding Y:=(Homeomorph.smulOfNeZero a ab.1.ne').isClosedEmbedding.comp (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding)
  have decomp:∀p:s.carrier,J (P (Y p))+H p • m=Y p:=fun p=>(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map mu (Or.inl (rfl:(1:ℝ)=1))).1 _
  have hc:Continuous H:=emb.continuous.inner continuous_const
  obtain ⟨nc,_,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let chart:=scaled_original_surface_smooth_normal_chart s orth ab.1
  have pole(t:unitInterval)(b:ℝ)(low:|b|≤8*η*‖γ t‖)(p:s.carrier)(eq:J (γ t)+b • m=Y p):inner ℝ m (N (X p))≠0:=by
    have foot:P (Y p)=γ t:=by rw [←eq,map_add,map_smul,show P m=0 from (concentrationPlaneProjection_properties mu).2.1,smul_zero,add_zero,(concentrationPlaneProjection_properties mu).1]
    have height:H p=b:=by
      change inner ℝ (Y p) m=b
      have plane:=(normalReferencePlane_mem m _).mp ((normalReferencePlaneCoordinates mu) (γ t)).property
      rw [←eq,inner_add_left,show inner ℝ (J (γ t)) m=0 from plane,real_inner_smul_left,real_inner_self_eq_norm_sq,mu,one_pow,mul_one,zero_add]
    have small:|inner ℝ (a • X p) m|≤8*η*‖γ t‖:=by change |H p|≤_;rwa [height]
    have uG:=(all a ab ‖γ t‖ (far t) m mu (Or.inl (by rw [sub_self,norm_zero];exact ηp.le)) p (congrArg norm foot) small).2
    have hg:‖N (X p)-m‖≤2*(1/8:ℝ) ∨ ‖N (X p)+m‖≤2*(1/8:ℝ):=uG.imp (fun v=>v.le.trans (by norm_num)) (fun v=>v.le.trans (by norm_num))
    have sz:=(near_either_fixed_normal_pole_the_vertical_component_is_separated_from_zero_and_the_horizontal_component_is_small mu hg).1
    intro z;rw [real_inner_comm,z,abs_zero] at sz;norm_num at sz
  have hit(f:C(unitInterval,s.carrier))(hf:good f)(t:unitInterval):J (γ t)+H (f t) • m=Y (f t):=(hf t).1 ▸ decomp (f t)
  have b0:|H (u 0)|≤8*η*‖γ 0‖:=(gu 0).2
  have b1:|H (u 1)|≤8*η*‖γ 0‖:=loop ▸ (gu 1).2
  have band{b:ℝ}(between:b∈Icc (H (u 0)) (H (u 1))):|b|≤8*η*‖γ 0‖:=abs_le.mpr ⟨(abs_le.mp b0).1.trans between.1,between.2.trans (abs_le.mp b1).2⟩
  have h0:J (γ 0)+H (u 0) • m∈range Y:=⟨u 0,(hit u gu 0).symm⟩
  have h1:J (γ 0)+H (u 1) • m∈range Y:=⟨u 1,(loop ▸ hit u gu 1).symm⟩
  let A:=fun _t:unitInterval=>{b:ℝ|b∈Icc (H (u 0)) (H (u 1)) ∧ J (γ 0)+b • m∈range Y}
  obtain ⟨_,cov,fin⟩:=physical_normal_strip_finite_cover (Ω:=univ) isOpen_univ J (fun _=>m) Y _ emb (concentrationPlaneInclusion mu).contDiff.contDiffOn contDiffOn_const nc chart (γ:=fun _:unitInterval=>γ 0) continuous_const (fun _=>mem_univ _) (u:=fun _=>H (u 0)) (v:=fun _=>H (u 1)) continuous_const continuous_const (fun _=>inc) (fun _=>h0) (fun _=>h1) (fun _ b bb p eq=>pole 0 b (band bb) p eq)
  have finite:(E u).Finite:=(transported_strip_height_count A cov fin (Path.refl (0:unitInterval))).1.subset (fun b hb=>⟨⟨hb.1.1.le,hb.1.2.le⟩,hb.2⟩)
  have eq0:J (γ 0)=Y (u 0)-H (u 0) • m:=eq_sub_iff_add_eq.mpr (hit u gu 0)
  let E0:={b:ℝ|b∈Ioo (H (u 0)) (H (u 1)) ∧ (Y (u 0)-H (u 0) • m)+b • m∈range Y}
  have e0:E u=E0:=by dsimp only [E,E0];rw [eq0]
  have finite0:E0.Finite:=by rw [←e0];exact finite
  have odd:Odd (Nat.card E0):=every_positive_actual_material_return_that_is_transverse_along_its_track_and_its_entire_finite_base_fiber_advances_by_an_even_number_of_consecutive_sheets s normal ab.1 mu u inc ((gu 1).1.trans (loop.trans (gu 0).1.symm)) (fun t=>pole _ _ (gu t).2 _ (hit u gu t)) (fun h hl w hw=>pole 0 h (band hl) w (by rw [eq0];exact hw.symm)) finite0
  refine ⟨finite,?_,?_⟩
  · rw [e0];exact odd
  intro v gv
  let hu:C(unitInterval,ℝ):=⟨H ∘ u,hc.comp u.continuous⟩
  let hv:C(unitInterval,ℝ):=⟨H ∘ v,hc.comp v.continuous⟩
  apply one_positive_material_return_of_a_specified_transverse_original_projected_loop_transfers_its_exact_full_open_sheet_rank_to_every_other_actual_lift_transverse_throughout_the_interval_between_them (Ω:=univ) isOpen_univ J (fun _=>m) Y _ emb (concentrationPlaneInclusion mu).contDiff.contDiffOn contDiffOn_const nc chart γ loop (fun _=>mem_univ _) hu hv inc (fun t=>⟨_,(hit u gu t).symm⟩) (fun t=>⟨_,(hit v gv t).symm⟩) _ finite
  intro t b between p eq
  apply pole t b _ p eq
  have bu:=abs_le.mp (gu t).2
  have bv:=abs_le.mp (gv t).2
  change b∈uIcc (H (u t)) (H (v t)) at between
  rcases mem_uIcc.mp between with hb|hb
  · exact abs_le.mpr ⟨bu.1.trans hb.1,hb.2.trans bv.2⟩
  · exact abs_le.mpr ⟨bv.1.trans hb.1,hb.2.trans bu.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_positive_low_original_material_lift_of_a_closed_loop_in_the_far_fixed_equatorial_cone_forces_every_other_low_lift_to_make_the_same_signed_positive_return_with_the_same_finite_odd_open_rank
