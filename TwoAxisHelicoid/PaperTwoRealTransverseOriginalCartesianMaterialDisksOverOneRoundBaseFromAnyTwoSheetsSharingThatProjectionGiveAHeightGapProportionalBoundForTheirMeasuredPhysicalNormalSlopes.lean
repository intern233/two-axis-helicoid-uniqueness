import TwoAxisHelicoid.PaperOnAnyPhysicalCartesianDiskTwoShallowMinimalHeightSectionsWhoseOrderIsConstantOrWhichCoincideSatisfyTheExactCenterSlopeGapEstimateIndependentOfTheNumberOfInterveningSheets
import TwoAxisHelicoid.PaperTheActualAnalyticHeightAndPhysicalSteepestSlopeOfEveryContinuousCartesianSectionOfTheOriginalDilatedSurfaceRecoverItsTrueFramedNormalAndSatisfyTheClassicalMinimalGraphEquation
import TwoAxisHelicoid.PaperAtEveryTruePhysicalRadiusInAnyTrackedFixedFrameAnnulusTheActualNormalDeterminedCartesianSlopesOfAllShallowOriginalMaterialSamplesHaveArbitrarilySmallDiameterIndependentOfTheFrameTolerance
import TwoAxisHelicoid.PaperPhysicalOrderedPathLifts
import TwoAxisHelicoid.PaperEveryOtherActualMaterialLiftOfASpecifiedTransverseOriginalProjectedLoopHasExactlyTheSamePositiveReturnAndTheSameFullOpenMonodromyRankAsAnyOneOfItsSheets
import TwoAxisHelicoid.PaperAtEveryFixedFarPhysicalEquatorialAnnulusOfAnOriginalUnmarkedMinimalTorusAllDistinctMaterialSheetsHaveACommonPositiveTrueHeightSeparationAcrossAllItsFibers
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology RealInnerProductSpace ContDiff
theorem the_physical_normal_slopes_of_any_two_shallow_material_sections_of_the_original_surface_over_the_same_actual_cartesian_disk_differ_by_at_most_a_universal_constant_times_their_true_vertical_separation_divided_by_the_disk_radius
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1){a d:ℝ}(ap:0<a)(dp:0<d)(x:ℂ)(F G:ℂ→s.carrier):
    let X:=coordinateToEuclidean ∘ s.position
    let Y:=fun v:s.carrier=>a • X v
    let H:=fun v:s.carrier=>inner ℝ (Y v) m
    let P:=concentrationPlaneProjection mu
    let S(v:s.carrier):=cartesianSlopeFromPhysicalNormal mu (N (X v))
    (∀L∈({F,G}:Set (ℂ→s.carrier)),ContinuousOn L (ball x d) ∧ ∀z∈ball x d,
      P (Y (L z))=z ∧ (‖N (X (L z))-m‖≤1/8 ∨ ‖N (X (L z))+m‖≤1/8)) →
    ‖S (G x)-S (F x)‖≤ sublinearSepSheetGradientConstant*|H (G x)-H (F x)|/d:=by
  intro X Y H P S field
  let U:=ball x d
  let J:=concentrationPlaneInclusion mu
  let val(L:ℂ→s.carrier):=H ∘ L
  have emb:IsClosedEmbedding Y:=(Homeomorph.smulOfNeZero a ap.ne').isClosedEmbedding.comp (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding)
  have hc:Continuous H:=emb.continuous.inner continuous_const
  obtain ⟨nc,_,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have vert(L:ℂ→s.carrier)(mem:L∈({F,G}:Set (ℂ→s.carrier)))(z:ℂ)(hz:z∈U):inner ℝ (N (X (L z))) m≠0:=by
    have b:=(near_either_fixed_normal_pole_the_vertical_component_is_separated_from_zero_and_the_horizontal_component_is_small mu ((field L mem).2 z hz).2).1
    exact abs_pos.mp ((by norm_num:0<(1:ℝ)-1/8).trans_le b)
  have data(L:ℂ→s.carrier)(mem:L∈({F,G}:Set (ℂ→s.carrier)))(z:ℂ)(hz:z∈U):
      ContDiffAt ℝ ∞ (val L) z ∧ MinimalGraphEquation (val L) z ∧ ‖utsMgGrad (val L) z‖≤1/2 ∧ S (L z)=utsMgGrad (val L) z:=by
    obtain ⟨an,eq,law⟩:=an_actual_continuous_cartesian_section_of_the_original_surface_has_analytic_minimal_height_and_recovers_the_projected_normal_from_its_slope s normal ap mu isOpen_ball (field L mem).1 (fun t ht=>((field L mem).2 t ht).1) (vert L mem) z hz
    have recover:S (L z)=utsMgGrad (val L) z:=the_fixed_frame_normal_slope_identity_recovers_the_cartesian_gradient_from_either_orientation mu (vert L mem z hz) law
    have p:=near_either_fixed_normal_pole_the_vertical_component_is_separated_from_zero_and_the_horizontal_component_is_small mu ((field L mem).2 z hz).2
    have now:|inner ℝ (N (X (L z))) m| *‖utsMgGrad (val L) z‖≤1/8:=by
      have raw:=congrArg norm law
      rw [norm_smul,Real.norm_eq_abs,abs_neg] at raw
      exact raw ▸ p.2
    refine ⟨an.contDiffAt,eq,?_,recover⟩
    nlinarith only [now,mul_le_mul_of_nonneg_right p.1 (norm_nonneg (utsMgGrad (val L) z))]
  have hit(L:ℂ→s.carrier)(mem:L∈({F,G}:Set (ℂ→s.carrier)))(z:U):∃p:s.carrier,J z.val+val L z.val • m=Y p ∧ inner ℝ m (N (X p))≠0:=by
    refine ⟨L z.val,?_,by rw [real_inner_comm];exact vert L mem z z.property⟩
    have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map mu (Or.inl (rfl:(1:ℝ)=1))).1 (Y (L z.val))
    change J (P (Y (L z.val)))+val L z.val • m=Y (L z.val) at dec
    rw [((field L mem).2 z.val z.property).1] at dec
    exact dec
  let o:U:=⟨x,mem_ball_self dp⟩
  let _ : PreconnectedSpace U:=Subtype.preconnectedSpace (convex_ball x d).isPreconnected
  have cmp(L K:ℂ→s.carrier)(lh:L∈({F,G}:Set (ℂ→s.carrier)))(kh:K∈({F,G}:Set (ℂ→s.carrier))):=
    physical_normal_tracks_agree_or_keep_order (Ω:=univ) isOpen_univ J (fun _=>m) Y _ emb (concentrationPlaneInclusion mu).contDiff.contDiffOn contDiffOn_const nc (scaled_original_surface_smooth_normal_chart s orth ap) (γ:=fun z:U=>z.val) continuous_subtype_val (fun _=>mem_univ _) (u:=fun z:U=>val L z.val) (v:=fun z:U=>val K z.val) (hc.comp (continuousOn_iff_continuous_domRestrict.mp (field L lh).1)) (hc.comp (continuousOn_iff_continuous_domRestrict.mp (field K kh).1)) (hit L lh) (hit K kh) o
  have order:EqOn (val F) (val G) U ∨ (∀z∈U,val F z<val G z) ∨ (∀z∈U,val G z<val F z):=by
    rcases lt_trichotomy (val F x) (val G x) with low|same|high
    · exact Or.inr (Or.inl (fun z hz=>(cmp F G (by simp) (by simp)).2 low ⟨z,hz⟩))
    · exact Or.inl (fun z hz=>congrFun ((cmp F G (by simp) (by simp)).1 same) ⟨z,hz⟩)
    · exact Or.inr (Or.inr (fun z hz=>(cmp G F (by simp) (by simp)).2 high ⟨z,hz⟩))
  have jets(h:ℂ→ℝ)(hm:h∈({val F,val G}:Set (ℂ→ℝ)))(z:ℂ)(hz:z∈U):ContDiffAt ℝ ∞ h z ∧ MinimalGraphEquation h z ∧ ‖utsMgGrad h z‖≤1/2:=by
    rcases Set.mem_insert_iff.mp hm with rfl|hh
    · exact ⟨(data F (by simp) z hz).1,(data F (by simp) z hz).2.1,(data F (by simp) z hz).2.2.1⟩
    · have eq:h=val G:=Set.mem_singleton_iff.mp hh
      exact eq ▸ ⟨(data G (by simp) z hz).1,(data G (by simp) z hz).2.1,(data G (by simp) z hz).2.2.1⟩
  rw [(data G (by simp) x o.property).2.2.2,(data F (by simp) x o.property).2.2.2]
  exact two_shallow_cartesian_minimal_sections_on_any_translated_disk_from_either_order_or_coincidence_have_center_gradient_difference_controlled_by_their_absolute_height_gap_without_any_sheet_count (val F) (val G) x dp jets order
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_physical_normal_slopes_of_any_two_shallow_material_sections_of_the_original_surface_over_the_same_actual_cartesian_disk_differ_by_at_most_a_universal_constant_times_their_true_vertical_separation_divided_by_the_disk_radius
