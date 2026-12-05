import TwoAxisHelicoid.PaperTheSingleCanonicalLogHeightOfAnActualInfiniteOriginalFixedPlaneSpiralIsAnalyticSolvesTheTrueMinimalGraphEquationAndRecoversItsCartesianSlopeFromTheMeasuredPhysicalNormalAtEveryInteriorParameter
import TwoAxisHelicoid.PaperEveryCompactTransverseFamilyOfActualMaterialFibersHasOneStrictlyPositiveLowerBoundForTheHeightSeparationOfAllDistinctSheetsWithTheSameProjection
import TwoAxisHelicoid.PaperAllPhysicalOriginalPointsOnEachTrackedFixedCylinderInsideTheTrueHeightConeHaveArbitrarilySmallUnorientedGaussOscillationIndependentOfTheHorizonAndOfTheFixedFrameTrackingError
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace

/-- At each sufficiently far *fixed* reference annulus the material pitch
bound is uniform among all marks, graphs and phases. Its dependence on
the reference scale and outer radius is explicit in the quantifier order. -/
theorem at_each_fixed_sufficiently_far_equatorial_annulus_of_the_original_surface_all_actual_distinct_points_of_each_horizontal_fiber_in_its_true_height_cone_have_a_common_positive_physical_height_separation
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection mu
    ∃η>0,∃δ>0,∀a∈Ioo (0:ℝ) δ,∀S:ℝ,
    let Y:=fun p:s.carrier=>a • X p
    let H:=fun p:s.carrier=>inner ℝ (Y p) m
    let K:={p:s.carrier|‖P (Y p)‖∈Icc 1 S ∧ |H p|≤8*η*‖P (Y p)‖}
    ∃d>0,∀p∈K,∀q∈K,p≠q→P (Y p)=P (Y q)→d≤|H p-H q|:=by
  intro X P
  have choice:=a_fixed_unit_plane_physically_sampled_at_all_scales_is_itself_a_constant_choice_of_the_original_sampled_plane X _ mu fixed
  obtain ⟨η,ηp,go⟩:=at_each_single_fixed_physical_radius_in_any_tracked_annulus_all_original_material_inside_its_invariant_height_cone_approaches_the_same_actually_sampled_plane_to_arbitrarily_high_accuracy_independent_of_the_tracking_tolerance s normal choice
  obtain ⟨δ,δp,all⟩:=go η ⟨ηp,le_rfl⟩ (1/8) (by norm_num)
  refine ⟨η,ηp,δ,δp,?_⟩
  intro a ab S Y H K
  have emb:IsClosedEmbedding Y:=(Homeomorph.smulOfNeZero a ab.1.ne').isClosedEmbedding.comp (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding)
  have pc:Continuous (P ∘ Y):=P.continuous.comp emb.continuous
  have hc:Continuous H:=emb.continuous.inner continuous_const
  have kc:IsClosed K:=(isClosed_Icc.preimage pc.norm).inter (isClosed_le hc.abs (continuous_const.mul pc.norm))
  have decomp:∀v:E3,concentrationPlaneInclusion mu (P v)+inner ℝ v m • m=v:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map mu (Or.inl (rfl:(1:ℝ)=1))).1
  have inside:K⊆Y ⁻¹' closedBall 0 (S+8*η*S):=by
    intro p pk
    apply mem_closedBall_zero_iff.mpr
    calc ‖Y p‖=‖concentrationPlaneInclusion mu (P (Y p))+H p • m‖:=congrArg norm (decomp _).symm
         _≤‖P (Y p)‖+|H p|:=(norm_add_le _ _).trans_eq (by rw [(concentrationPlaneProjection_properties mu).2.2.2,norm_smul,Real.norm_eq_abs,mu,mul_one])
         _≤_:=add_le_add pk.1.2 (pk.2.trans (mul_le_mul_of_nonneg_left pk.1.2 (by positivity)))
  have compact:IsCompact K:=(emb.isProperMap.isCompact_preimage (isCompact_closedBall (0:E3) (S+8*η*S))).of_isClosed_subset kc inside
  obtain ⟨nc,nu,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨_,loc⟩:=the_original_physical_projection_is_a_local_homeomorphism_everywhere_its_normal_is_transverse s _ nc nu orth mu
  apply distinct_material_sheets_above_one_compact_locally_projected_set_have_one_uniform_positive_height_separation_on_every_shared_fiber compact (P ∘ Y) H pc hc
  · intro p _ q _ foot height
    apply emb.injective
    exact (decomp _).symm.trans ((congrArg₂ (fun z h=>concentrationPlaneInclusion mu z+h • m) foot height).trans (decomp _))
  · intro p pk
    have pole:= (all a ab (‖P (Y p)‖) pk.1.1 m mu (Or.inl (by rw [sub_self,norm_zero];exact ηp.le)) p rfl pk.2).2
    have tr:inner ℝ m (N (X p))≠0:=by
      have hg:‖N (X p)-m‖≤2*(1/8:ℝ) ∨ ‖N (X p)+m‖≤2*(1/8:ℝ):=pole.imp (fun v=>v.le.trans (by norm_num)) (fun v=>v.le.trans (by norm_num))
      have size:=(near_either_fixed_normal_pole_the_vertical_component_is_separated_from_zero_and_the_horizontal_component_is_small mu hg).1
      intro eq
      rw [real_inner_comm,eq,abs_zero] at size
      norm_num at size
    obtain ⟨e,src,eq⟩:=loc p tr
    refine ⟨e.source,e.open_source,src,?_⟩
    intro y hy z hz fo
    apply e.injOn hy hz
    rw [←eq]
    have ff:P (a • X y)=P (a • X z):=fo
    rw [map_smul,map_smul] at ff
    exact smul_right_injective _ ab.1.ne' ff
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_each_fixed_sufficiently_far_equatorial_annulus_of_the_original_surface_all_actual_distinct_points_of_each_horizontal_fiber_in_its_true_height_cone_have_a_common_positive_physical_height_separation
