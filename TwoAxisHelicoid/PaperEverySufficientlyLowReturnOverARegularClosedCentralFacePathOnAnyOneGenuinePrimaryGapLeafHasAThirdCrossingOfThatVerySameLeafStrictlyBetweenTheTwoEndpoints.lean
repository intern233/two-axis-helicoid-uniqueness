import TwoAxisHelicoid.PaperEveryRegularTransverseProjectedLoopWithTwoDistinctOrderedEndpointsOnOneProperlyEmbeddedSmoothPlaneDomainHasAnotherCrossingOfThatSameSurfaceStrictlyBetweenThem
import TwoAxisHelicoid.PaperEveryActualPrimaryLeafInsideASlabOfNonflatPositiveHeightsHasOneSmoothProperEmbeddedPlaneDomainStraighteningPreservingItsExactHorizontalProjectionAndAllOrderedFibers
import TwoAxisHelicoid.PaperInEveryCompactRegularCentralFaceWindowTheTrueHorizontalDifferentialIsNonsingularInAnyGenuineRegularParameterOfEverySufficientlyLowPositivePrimaryLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
/-- For every regular physical loop on the central plane, an actual sufficiently low nonclosed return on one genuine primary leaf necessarily skips at least one further crossing of the *same leaf* on the starting vertical fiber. The region inside the projected loop may contain singularities. -/
theorem FirstMergerRawBlowdown.every_sufficiently_low_nonclosed_round_trip_on_one_actual_positive_primary_leaf_skips_another_crossing_of_the_very_same_leaf_strictly_between_its_ends
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0)(β:C(unitInterval,E3))(loop:β 1=β 0)
    (regular:∀t,β t∉D.P)(level:∀t,inner ℝ n (β t)=0){b:ℝ}(bp:0<b)
    (gap:∀h∈Ioo (0:ℝ) b,¬IsFlatBlowdownPlane D.atlas n h):
    let H:=innerSL ℝ n
    let P:=concentrationPlaneProjection flat.1
    ∃r>0,∀(x:E3),x∈D.L\D.P→¬IsFlatBlowdownPlane D.atlas n (H x)→
      ∀γ:C(unitInterval,E3),(∀t,γ t∈D.atlas.leaf x ∧ P (γ t)=P (β t) ∧ H (γ t)∈Ioo (0:ℝ) r)→
      H (γ 0)≠H (γ 1)→∃w∈D.atlas.leaf x,P w=P (β 0) ∧ H w∈Ioo (min (H (γ 0)) (H (γ 1))) (max (H (γ 0)) (H (γ 1))):=by
  classical
  intro H P
  obtain ⟨ρ,rp,patch⟩:=D.every_compact_regular_bottom_face_window_has_one_positive_threshold_for_true_projectively_nonsingular_disks_on_all_its_sufficiently_low_positive_material_sheets flat (isCompact_range β.continuous) (by rintro _ ⟨t,rfl⟩;exact regular t)
  let r:=min ρ b
  refine ⟨r,lt_min rp bp,?_⟩
  intro x xr xf γ data distinct
  let V:={v:E3|H v∈Ioo (0:ℝ) b}
  obtain ⟨Ω,e,Z,Y,real,proj,order,emb,regZ,regY⟩:=D.the_whole_intersection_of_a_single_genuine_primary_gap_leaf_with_a_nonflat_slab_has_a_proper_regular_global_realization_preserving_the_original_horizontal_map_and_vertical_order flat xr xf bp gap
  have memV(t:unitInterval):γ t∈V:=⟨(data t).2.2.1,(data t).2.2.2.trans_le (min_le_right _ _)⟩
  let γ':C(unitInterval,Ω):=⟨fun t=>e.symm ⟨γ t,(data t).1,memV t⟩,e.symm.continuous.comp (γ.continuous.subtype_mk _)⟩
  have eγ(t:unitInterval):Z (γ' t)=γ t:=(real (γ' t)).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨γ t,(data t).1,memV t⟩))
  let Yv:=fun z:ℂ=>coordinateToEuclidean (Y z)
  have tr(t:unitInterval):Injective (fderiv ℝ (P ∘ Yv) (γ' t)):=by
    have near:dist (γ t) (β t)<ρ:=by
      have d:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 (γ t) (β t)
      change _≤dist (P (γ t)) (P (β t))+|H (γ t)-H (β t)| at d
      rw [(data t).2.1,dist_self,zero_add,show H (β t)=0 from level t,sub_zero,abs_of_pos (data t).2.2.1] at d
      exact d.trans_lt ((data t).2.2.2.trans_le (min_le_left _ _))
    obtain ⟨R,X,Rp,x0,own,xs,trans⟩:=patch _ (mem_range_self t) _ (D.atlas.leaf_subset_regular xr (data t).1) near (data t).2.2.1 ((data t).2.2.2.trans_le (min_le_left _ _))
    have same:D.atlas.leaf (γ t)=D.atlas.leaf x:=(D.atlas.leaf_eq_or_disjoint _ _).resolve_right (fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) (data t).1)
    have nv:∀ᶠ v in 𝓝 (0:ℂ),X v∈V:=xs.continuousAt (show V∈𝓝 (X 0) from (isOpen_Ioo.preimage H.continuous).mem_nhds (x0 ▸ memV t))
    have image:∀ᶠ v in 𝓝 (0:ℂ),X v∈D.atlas.leaf x∩V:=by filter_upwards [ball_mem_nhds (0:ℂ) Rp,nv] with v vh vv;exact ⟨same ▸ own v vh,vv⟩
    have eqp:P ∘ Yv=P ∘ Z:=funext proj
    rw [eqp]
    exact a_projectively_regular_actual_sheet_inside_an_embedded_plane_domain_forces_the_domain_projection_differential_to_be_invertible_at_its_center Ω e Z X P (γ' t) real (regZ _ (γ' t).property).1 (regZ _ (γ' t).property).2 xs (x0.trans (eγ t).symm) image trans
  have pγ(t:unitInterval):P (Yv (γ' t))=P (β t):=(proj _).trans ((congrArg P (eγ t)).trans (data t).2.1)
  have ee:P (Yv (γ' 0))=P (Yv (γ' 1)):=(pγ 0).trans ((congrArg P loop.symm).trans (pγ 1).symm)
  have helper(p q:Ω)(η:C(unitInterval,Ω))(a0:η 0=p)(a1:η 1=q)(trs:∀t,Injective (fderiv ℝ (P ∘ Yv) (η t)))
      (pe:P (Yv p)=P (Yv q))(h:H (Z p)<H (Z q)):
      ∃w:Ω,P (Z w)=P (Yv p) ∧ H (Z w)∈Ioo (H (Z p)) (H (Z q)):=by
    have py:P (Yv (η 0))=P (Yv (η 1)):=by rw [a0,a1];exact pe
    have hy:H (Yv (η 0))<H (Yv (η 1)):=by rw [a0,a1];exact (order p q).mpr h
    obtain ⟨w,pw,hw⟩:=a_genuine_transverse_round_trip_on_a_closed_smooth_embedded_plane_domain_forces_another_point_of_the_very_same_domain_in_the_open_vertical_interval_between_its_ends Ω Y emb regY flat.1 η trs py hy
    change P (Yv w)=P (Yv (η 0)) at pw
    change H (Yv w)∈Ioo (H (Yv (η 0))) (H (Yv (η 1))) at hw
    rw [a0] at pw
    rw [a0,a1] at hw
    exact ⟨w,(proj w).symm.trans pw,(order p w).mp hw.1,(order w q).mp hw.2⟩
  rcases lt_or_gt_of_ne distinct with lo|hi
  · have ord:H (Z (γ' 0))<H (Z (γ' 1)):=by rw [eγ,eγ];exact lo
    obtain ⟨w,pw,hw⟩:=helper (γ' 0) (γ' 1) γ' rfl rfl tr ee ord
    rw [eγ,eγ] at hw
    exact ⟨Z w,(real w) ▸ (e w).property.1,pw.trans (pγ 0),by simpa only [min_eq_left lo.le,max_eq_right lo.le] using hw⟩
  · let rev:C(unitInterval,Ω):=⟨γ' ∘ unitInterval.symm,γ'.continuous.comp unitInterval.continuous_symm⟩
    have ord:H (Z (γ' 1))<H (Z (γ' 0)):=by rw [eγ,eγ];exact hi
    obtain ⟨w,pw,hw⟩:=helper (γ' 1) (γ' 0) rev (by simp [rev]) (by simp [rev]) (fun t=>tr _) ee.symm ord
    rw [eγ,eγ] at hw
    exact ⟨Z w,(real w) ▸ (e w).property.1,pw.trans ((pγ 1).trans (congrArg P loop)),by simpa only [min_eq_right hi.le,max_eq_left hi.le] using hw⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.every_sufficiently_low_nonclosed_round_trip_on_one_actual_positive_primary_leaf_skips_another_crossing_of_the_very_same_leaf_strictly_between_its_ends

