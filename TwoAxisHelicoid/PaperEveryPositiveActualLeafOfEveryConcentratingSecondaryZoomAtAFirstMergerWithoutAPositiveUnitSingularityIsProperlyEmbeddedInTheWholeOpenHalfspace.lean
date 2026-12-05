import TwoAxisHelicoid.PaperEveryConcentratingSecondaryZoomAtAFirstMergerWithoutAPositiveUnitSingularityHasExactlyTheOriginAsItsSingularSetExactlyTheBasalPlaneAsItsAreaConcentrationSetAndSingleDiskGermsOffThePlane
import TwoAxisHelicoid.PaperEveryActualSecondaryLeafInAnOpenRegionWhereEachPointHasJustOnePhysicalDiskGermIsAnIntrinsicProperEmbeddingIntoThatRegionAndItsSpatialImageIsRelativelyClosed
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric InnerProductSpace MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal
/-- The true intrinsic secondary leaf on the open upper side is a proper
smoothly immersed embedded surface there; its spatial image is closed
relative to that whole open halfspace. The position map is the actual one
built from the translated original minimal disks. -/
theorem each_positive_secondary_leaf_at_a_contact_without_a_positive_secondary_unit_singularity_is_properly_embedded_in_its_open_halfspace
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
    let U:={p:E3|0 < inner ℝ n p}
    Tendsto o (D.l:Filter ℕ) (𝓝 w) →
    Tendsto (fun i=>t i*surfaceCurvatureScale (fun v=>a i • s.position v) (c i)) (D.l:Filter ℕ) atTop →
    ∀x:E3,∀reg:x∈L\S,x∈U →
      letI:=A.intrinsicLeafTopology reg
      let X:=IntrinsicSecondaryLeaf.position (A:=A) (x:=x)
      ∃inside:A.leaf x⊆U, closure (A.leaf x)∩U=A.leaf x ∧ IsEmbedding X ∧
        IsClosedEmbedding (U.codRestrict X (fun p=>inside p.mem_leaf)) ∧
        IsProperMap (U.codRestrict X (fun p=>inside p.mem_leaf)):=by
  intro o b S L A U here hot x reg pos
  obtain ⟨_,qual⟩:=every_positive_leaf_at_a_concentrating_intermediate_first_merger_zoom_with_no_positive_secondary_unit_singularity_has_only_origin_singular_accumulation_and_nonconstant_positive_height D nz wh flat normal c tp tz none here hot
  have inside:A.leaf x⊆U:= (qual x reg.1 pos).2.2.1
  have up:=in_every_concentrating_intermediate_zoom_at_a_contact_without_a_positive_unit_secondary_singularity_the_whole_positive_halfspace_has_no_original_area_or_curvature_concentration_and_its_trace_is_locally_a_single_actual_analytic_disk D nz wh flat normal c tp tz none here hot
  refine ⟨inside,A.each_leaf_contained_in_a_single_germ_region_is_an_intrinsically_closed_embedding_proper_over_that_region reg inside (fun y _ uy=>(up y uy).1) ?_⟩
  intro y yr uy
  let P:=A.patches y yr
  rw [P.normalizing_its_parameter_does_not_change_the_spatial_germ]
  have window:=(a_point_of_a_genuine_material_centered_secondary_zoom_has_a_true_uniform_original_curvature_window_iff_it_is_outside_its_secondary_curvature_concentration_set s c D.marks.positive tp D.l y).mpr yr.2
  let Z:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (c i) (b i) v)
  let M:=areaConcentrationSet (fun i V=>(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea (Z i ⁻¹' V)) (D.l:Filter ℕ)
  have no:y∉M:=(up y uy).2.1
  have atc:=P.disk.at_a_curvature_regular_point_outside_actual_area_concentration_the_whole_material_spatial_trace_has_exactly_its_analytic_disk_germ D.finer A.positive normal (mem_ball_self P.disk.positive)
  refine (congrArg (fun p:E3=>𝓝[L] p) P.atCenter).symm.trans (atc ?_ ?_)
  · change ∃R>0,∃B:ℝ,∀ᶠ i in (D.l:Filter ℕ),∀p:s.carrier,dist (Z i p) (coordinateToEuclidean (P.disk.position 0))<R → _
    rw [P.atCenter]
    exact window
  · change coordinateToEuclidean (P.disk.position 0)∉M
    rw [P.atCenter]
    exact no
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_positive_secondary_leaf_at_a_contact_without_a_positive_secondary_unit_singularity_is_properly_embedded_in_its_open_halfspace
