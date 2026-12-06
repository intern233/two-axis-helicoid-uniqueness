import TwoAxisHelicoid.PaperAboveEveryFixedFloorOneActualPositiveSuperlevelComponentOfAnUnmarkedOriginalSurfaceCapturesAllSufficientlyDistantMaterialOfEveryPositiveHeightConeAboutItsFixedPlaneNormal
import TwoAxisHelicoid.PaperAtEveryFixedFarPhysicalEquatorialAnnulusOfAnOriginalUnmarkedMinimalTorusAllDistinctMaterialSheetsHaveACommonPositiveTrueHeightSeparationAcrossAllItsFibers
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace

/-- The cylinder may extend through the entire height axis. Its secondary
material above the chosen floor is nevertheless captured by a compact
set of actual points of the original surface. -/
theorem for_each_fixed_floor_and_horizontal_cylinder_all_material_inside_that_cylinder_of_every_secondary_original_positive_component_lies_in_a_common_compact_set_of_the_original_surface
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m)(c:ℝ):
    let X:=coordinateToEuclidean ∘ s.position
    let F:=fun p:s.carrier=>concentrationPlaneProjection mu (X p)
    let H:=fun p:s.carrier=>inner ℝ (X p) m
    ∃o:s.carrier,c<H o ∧ ∀R:ℝ,∃K:Set s.carrier,IsCompact K ∧ o∈K ∧
      ∀q:s.carrier,‖F q‖≤R→c<H q→q∉connectedComponentIn {w:s.carrier|c<H w} o→q∈K:=by
  intro X F H
  obtain ⟨o,above,cones⟩:=above_every_fixed_height_floor_one_original_superlevel_component_of_an_unmarked_surface_contains_all_sufficiently_high_material_in_every_positive_cone_around_the_fixed_spiral_axis s normal mu fixed c
  obtain ⟨T,tp,picks⟩:=cones 2
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  have size(p:s.carrier):‖X p‖≤‖F p‖+|H p|:=by
    have eq:concentrationPlaneInclusion mu (F p)+H p • m=X p:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map mu (Or.inl (rfl:(1:ℝ)=1))).1 _
    calc ‖X p‖=‖concentrationPlaneInclusion mu (F p)+H p • m‖:=congrArg norm eq.symm
         _≤_:= (norm_add_le _ _).trans_eq (by rw [(concentrationPlaneProjection_properties mu).2.2.2,norm_smul,Real.norm_eq_abs,mu,mul_one])
  refine ⟨o,above,?_⟩
  intro R
  let L:=max R (max T |c|)
  let B:=max (‖X o‖) (R+L)
  refine ⟨X ⁻¹' closedBall 0 B,emb.isProperMap.isCompact_preimage (isCompact_closedBall _ _),mem_closedBall_zero_iff.mpr (le_max_left ..),?_⟩
  intro q inside up secondary
  have upper:H q≤L:=by
    by_contra! large
    have t:T≤H q:=(le_max_left ..).trans ((le_max_right ..).trans large.le)
    have noabs:0<H q:=tp.trans_le t
    have high:=size q
    rw [abs_of_pos noabs] at high
    apply secondary (picks q t _)
    linarith only [high,inside,le_max_left R (max T |c|),large]
  have absheight:|H q|≤L:=abs_le.mpr ⟨by linarith only [up,neg_abs_le c,show |c|≤L from (le_max_right ..).trans (le_max_right ..)],upper⟩
  apply mem_closedBall_zero_iff.mpr
  exact (size q).trans ((add_le_add inside absheight).trans (le_max_right ..))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.for_each_fixed_floor_and_horizontal_cylinder_all_material_inside_that_cylinder_of_every_secondary_original_positive_component_lies_in_a_common_compact_set_of_the_original_surface
