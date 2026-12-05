import TwoAxisHelicoid.PaperEveryPositiveSecondaryLeafWithoutAPositivePairOfUnitSeparatedGrowingCoresAccumulatesAtSomeNonzeroPointOfTheTrueBasalSingularPlane
import TwoAxisHelicoid.PaperAFlatCenteredPhysicalGermDeterminesItsUnorientedUnitNormalAndPositiveHarmonicDiskHeightsOnTheCentralQuarterAreWithinThreeTimesTheCenterHeight
import TwoAxisHelicoid.PaperTheMarkedSideOfASingularHorizontalPlaneInAGenuineMovingZoomIsPreservedOnEachEntireTrueDiskMeetingItAndCoincidentOrthogonalProjectionsMeasureDistanceBySignedHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- A positive actual leaf approaching a nonzero punctured-plane point
approaches a fixed disk in that same plane. Harnack controls the heights
of actual points on this very leaf, in uniformly sized true disk sections. -/
theorem the_basal_contact_set_of_each_positive_true_secondary_leaf_contains_a_whole_relative_neighborhood_of_each_of_its_nonzero_points
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (c:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0))
    (none:¬HasPositiveUnitSecondarySingularity D w n):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (c i))
    let b:=fun i=>a i/t i
    let S:=secondaryMaterialSingularSet s c a t D.l
    let L:=secondaryMaterialTrace s c b D.l
    let A:=trueSecondaryLeafAtlas s c a t D.l D.finer D.marks.positive tp
    let H:=fun v:E3=>inner ℝ n v
    Tendsto o (D.l:Filter ℕ) (𝓝 w) →
    Tendsto (fun i=>t i*surfaceCurvatureScale (fun v=>a i • s.position v) (c i)) (D.l:Filter ℕ) atTop →
    ∀x∈L\S,0<H x → ∀y∈closure (A.leaf x),y≠0 → H y=0 →
      ∃r>0,∀p:E3,dist p y<r → H p=0 → p∈closure (A.leaf x):=by
  intro o b S L A H here hot x xr pos y yc yn yh
  obtain ⟨origin,qual⟩:=every_positive_leaf_at_a_concentrating_intermediate_first_merger_zoom_with_no_positive_secondary_unit_singularity_has_only_origin_singular_accumulation_and_nonconstant_positive_height D nz wh flat normal c tp tz none here hot
  have side:= (qual x xr.1 pos).2.2.1
  obtain ⟨sing,_,_⟩:=every_concentrating_secondary_zoom_at_a_first_merger_without_a_positive_unit_secondary_singularity_has_exactly_one_curvature_singularity_and_exactly_one_plane_of_original_area_concentration D nz wh flat normal c tp tz none here hot
  have se:S={(0:E3)}:=sing
  have avoid:y∉S:=by rw [se];exact yn
  have basal:=at_every_actual_secondary_curvature_singularity_of_a_first_merger_genuine_horizontal_minimal_limit_germs_fill_its_whole_punctured_affine_plane D nz wh flat normal c tp tz here 0 origin y (by simpa only [inner_zero_right] using yh) yn
  obtain ⟨Q,u,iu,atU,germ⟩:=basal
  let m:=euclideanUnitChartNormal Q.position u
  have mu:‖m‖=1:=euclideanUnitChartNormal_unit (Q.regular u iu)
  let P:=concentrationPlaneProjection mu
  have sign:m=n ∨ m= -n:=Q.flat_height_determines_its_actual_unoriented_chart_normal iu flat.1 germ
  have cap:=(a_point_of_a_genuine_material_centered_secondary_zoom_has_a_true_uniform_original_curvature_window_iff_it_is_outside_its_secondary_curvature_concentration_set s c D.marks.positive tp D.l y).mpr avoid
  obtain ⟨h,hp,k,kp,build⟩:=Q.all_nearby_true_material_trace_points_have_genuine_graphs_of_one_projected_radius_inside_the_central_quarters_of_their_conformal_parameter_disks D.finer A.positive normal iu (by rw [atU];exact cap) 1 zero_lt_one
  have pd(v w:E3):dist (P v) (P w)≤dist v w:=by simpa only [dist_eq_norm,map_sub,P] using (concentrationPlaneProjection_properties mu).2.2.1 (v-w)
  refine ⟨k/2,half_pos kp,?_⟩
  intro v near zero
  apply Metric.mem_closure_iff.mpr
  intro e ep
  let d:=min h (min (k/2) (e/4))
  have dp:0<d:=lt_min hp (lt_min (half_pos kp) (by positivity))
  obtain ⟨j,jl,jd⟩:=Metric.mem_closure_iff.mp yc d dp
  have jd':dist j y<d:=(dist_comm j y) ▸ jd
  have dh:d≤h:=min_le_left _ _
  have dk:d≤k/2:=(min_le_right _ _).trans (min_le_left _ _)
  have de:d≤e/4:=(min_le_right _ _).trans (min_le_right _ _)
  have jm:j∈L:=(A.leaf_subset_regular xr jl).1
  obtain ⟨G,ctr,r,rp,small,_,T,_,sec,_⟩:=build j jm (atU ▸ jd'.trans_le dh)
  let F:=coordinateToEuclidean ∘ G.position
  have id:F 0=j:=ctr
  have jpos:H (F 0)>0:=id ▸ side j jl
  have hpos:=on_every_genuine_concentrating_first_merger_zoom_each_true_disk_with_positive_center_stays_strictly_positive_on_its_entire_actual_conformal_parameter_disk D nz wh flat normal c tp tz here hot G jpos
  have whole:=A.the_entire_regular_parameter_disk_of_a_true_centered_limit_disk_stays_in_the_leaf_through_its_center G (id ▸ jl) (fun z iz=>⟨G.position_mem_secondaryMaterialTrace z iz,by
    change F z∉S
    rw [se,mem_singleton_iff]
    intro eq
    have p:=hpos z iz
    change 0<H (F z) at p
    rw [eq,show H 0=0 from inner_zero_right _] at p
    exact p.false⟩)
  have inK:P v∈ball (P j) k:=mem_ball.mpr ((pd v j).trans_lt (by linarith only [dist_triangle v y j,near,jd,dk]))
  let p:ball (P j) k:=⟨P v,inK⟩
  let z:=T p
  have iz:‖z‖<r:=mem_ball_zero_iff.mp (sec p).1
  have izG:z∈ball (0:ℂ) G.radius:=mem_ball_zero_iff.mpr (by linarith)
  have proj:P (F z)=P v:=(sec p).2
  have hd:dist (F z) v=|H (F z)-H v|:=by
    have eq:=points_with_the_same_orthogonal_plane_projection_are_separated_by_exactly_the_difference_of_their_signed_heights mu proj
    rcases sign with plus|minus
    · simpa only [plus,H] using eq
    · simpa only [minus,inner_neg_left,neg_sub_neg,abs_sub_comm,H] using eq
  have harm:HarmonicOnNhd (H ∘ F) (ball (0:ℂ) G.radius):=fun z iz=>(G.harmonic z iz).comp_CLM ((innerSL ℝ n).comp coordinateToEuclidean)
  have hb:=a_positive_harmonic_height_on_a_disk_is_bounded_by_three_times_its_center_value_on_its_central_quarter G.positive harm hpos (show ‖z‖<G.radius/4 by linarith)
  have cj:H j≤dist j y:=by
    have eq:H j=inner ℝ n (j-y):=by rw [inner_sub_right,show inner ℝ n y=0 from yh,sub_zero]
    rw [eq,dist_eq_norm]
    simpa only [flat.1,one_mul] using real_inner_le_norm n (j-y)
  refine ⟨F z,whole z izG,?_⟩
  rw [dist_comm,hd,zero,sub_zero,abs_of_pos (show 0<H (F z) from hpos z izG)]
  change H (F z)≤3*H (F 0) at hb
  rw [id] at hb
  linarith only [hb,cj,jd',de,ep]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_basal_contact_set_of_each_positive_true_secondary_leaf_contains_a_whole_relative_neighborhood_of_each_of_its_nonzero_points
