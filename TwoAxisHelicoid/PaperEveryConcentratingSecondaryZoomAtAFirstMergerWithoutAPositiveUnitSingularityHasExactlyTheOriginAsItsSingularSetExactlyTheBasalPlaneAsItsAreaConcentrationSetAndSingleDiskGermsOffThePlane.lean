import TwoAxisHelicoid.PaperWithoutAPositiveUnitSecondarySingularityEveryActualConcentratingFirstMergerZoomHasNoAreaOrCurvatureConcentrationAnywhereInTheWholePositiveHalfspaceAndIsLocallyASingleTrueAnalyticDiskThere
import TwoAxisHelicoid.PaperTheExistenceOfAPositiveSecondaryUnitSingularityAtAnyPhysicalPrimaryContactIsInvariantUnderReversingTheNormalByExchangingTheTwoActualGrowingOriginalCores
import TwoAxisHelicoid.PaperTheWholeHorizontalPlaneOfEachGenuineSecondaryCurvatureSingularityIncludingItsPunctureBelongsToTheTrueAreaConcentrationSetForTheActualMovingOriginalRiemannianMeasures
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric InnerProductSpace MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal
/-- The actual singular and area-concentration sets, on the whole ambient
space of every concentrating intermediate zoom, in the case without two
growing cores at positive secondary unit separation. -/
theorem every_concentrating_secondary_zoom_at_a_first_merger_without_a_positive_unit_secondary_singularity_has_exactly_one_curvature_singularity_and_exactly_one_plane_of_original_area_concentration
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (c:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0))
    (none:¬HasPositiveUnitSecondarySingularity D w n):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (c i))
    let b:=fun i=>a i/t i
    let Z:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (c i) (b i) v)
    let S:=secondaryMaterialSingularSet s c a t D.l
    let L:=secondaryMaterialTrace s c b D.l
    let M:=areaConcentrationSet (fun i U=>(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea (Z i ⁻¹' U)) (D.l:Filter ℕ)
    let H:=fun v:E3=>inner ℝ n v
    Tendsto o (D.l:Filter ℕ) (𝓝 w) →
    Tendsto (fun i=>t i*surfaceCurvatureScale (fun v=>a i • s.position v) (c i)) (D.l:Filter ℕ) atTop →
    S={(0:E3)} ∧ M={x:E3|H x=0} ∧ ∀x∈L,H x≠0 →
      ∃Q:CenteredOriginalLimitDisk s c b D.l,coordinateToEuclidean (Q.position 0)=x ∧
        𝓝[L] x=Filter.map (coordinateToEuclidean ∘ Q.position) (𝓝 (0:ℂ)):=by
  intro o b Z S L M H here hot
  have fn:IsFlatBlowdownPlane D.atlas (-n) 0:=by simpa only [neg_zero] using flat_plane_neg_normal D.atlas flat
  have wn:inner ℝ w (-n)=0:=by rw [inner_neg_right,wh,neg_zero]
  have opp:¬HasPositiveUnitSecondarySingularity D w (-n):=fun yes=>none (by simpa only [neg_neg] using a_positive_secondary_unit_singularity_at_a_fixed_physical_contact_also_exists_with_the_opposite_normal D yes)
  have up:=in_every_concentrating_intermediate_zoom_at_a_contact_without_a_positive_unit_secondary_singularity_the_whole_positive_halfspace_has_no_original_area_or_curvature_concentration_and_its_trace_is_locally_a_single_actual_analytic_disk D nz wh flat normal c tp tz none here hot
  have down:=in_every_concentrating_intermediate_zoom_at_a_contact_without_a_positive_unit_secondary_singularity_the_whole_positive_halfspace_has_no_original_area_or_curvature_concentration_and_its_trace_is_locally_a_single_actual_analytic_disk D nz wn fn normal c tp tz opp here hot
  have off (x:E3)(ne:H x≠0):x∉S ∧ x∉M ∧ (x∈L → ∃Q:CenteredOriginalLimitDisk s c b D.l,coordinateToEuclidean (Q.position 0)=x ∧ 𝓝[L] x=Filter.map (coordinateToEuclidean ∘ Q.position) (𝓝 (0:ℂ))):=by
    rcases lt_or_gt_of_ne ne with neg|pos
    · apply down x
      rw [inner_neg_left]
      exact neg_pos.mpr neg
    · exact up x pos
  obtain ⟨origin,_⟩:=every_positive_leaf_at_a_concentrating_intermediate_first_merger_zoom_with_no_positive_secondary_unit_singularity_has_only_origin_singular_accumulation_and_nonconstant_positive_height D nz wh flat normal c tp tz none here hot
  obtain ⟨γ,_,graph⟩:=the_entire_genuine_curvature_concentration_set_in_every_secondary_zoom_about_a_nonzero_flat_level_of_a_first_merger_is_a_single_proper_closed_lipschitz_graph_over_its_normal_heights
  have inj:=(graph D nz wh flat normal (Eventually.of_forall tp) tz here).2.2.1
  have base:=the_entire_horizontal_plane_through_each_true_secondary_curvature_singularity_including_its_puncture_has_diverging_original_rescaled_riemannian_area_in_every_neighborhood D nz wh flat normal c tp tz here 0 origin
  refine ⟨?_,?_,fun x xm ne=>(off x ne).2.2 xm⟩
  · ext x
    constructor
    · intro xs
      have eq:H x=0:=by by_contra h;exact (off x h).1 xs
      apply inj xs origin
      change inner ℝ x n=inner ℝ (0:E3) n
      rw [←real_inner_comm x n,inner_zero_left]
      exact eq
    · rintro rfl
      exact origin
  · ext x
    constructor
    · intro xm
      change H x=0
      by_contra ne
      exact (off x ne).2.1 xm
    · intro zero
      apply base
      change H x=inner ℝ n (0:E3)
      rwa [inner_zero_right]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_concentrating_secondary_zoom_at_a_first_merger_without_a_positive_unit_secondary_singularity_has_exactly_one_curvature_singularity_and_exactly_one_plane_of_original_area_concentration
