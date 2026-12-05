import TwoAxisHelicoid.PaperTheSignedTrueColumnBandFrameIsAnActualGlobalOrthogonalSpatialIsometryAndItsPhysicalBandFibersRecoverBothOriginalProjectionAndCartesianHeight
import TwoAxisHelicoid.PaperEveryCompactRegularPartOfOneActualFlatBlowdownPlaneHasAUniformPhysicalTubeWhereAllOriginalSheetsHaveSmallCurvatureAndNearlyPolarNormals
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem a_single_thin_height_window_over_the_complete_closed_punctured_annulus_of_a_genuine_nonzero_column_controls_the_unoriented_original_normal_and_curvature_of_every_point_in_each_true_colding_minicozzi_band
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(shr:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (sing:∀z∈S,∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      K<surfaceCurvatureScale (fun w=>a i • s.position w) p)
    (regular:∀z∉S,∃V∈𝓝 z,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun w=>a i • s.position w) p≤B)
    (hits:∀z∈L,∀V∈𝓝 z,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (miss:∀z∉L,∃V∈𝓝 z,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {z m:E3}{c:ℝ}(_nz:z≠0)(zs:z∈S)(level:inner ℝ z m=c)(flat:IsFlatBlowdownPlane A m c)
    {lo hi:ℝ}(lp:0<lo)(small:hi<‖z‖){δ:ℝ}(dp:0<δ):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∃η>0,∀ᶠ i in (l:Filter ℕ),∀e:ℝ,(e=1 ∨ e= -1) → ∀q:s.carrier,∀r∈Icc lo hi,∀φ h:ℝ,|h|<η →
      signedTrueColumnCartesianFrame flat.1 e (X i q-z)=otherHalfBandMap (r,φ,h) →
      surfaceCurvatureScale s.position q<δ*a i ∧
        (‖N (coordinateToEuclidean (s.position q))-m‖<δ ∨ ‖N (coordinateToEuclidean (s.position q))+m‖<δ):=by
  intro X
  let K:=(closedBall z hi) ∩ {x:E3|inner ℝ x m=c ∧ lo≤dist x z}
  have closed:IsClosed {x:E3|inner ℝ x m=c ∧ lo≤dist x z}:=(isClosed_eq (continuous_id.inner continuous_const) continuous_const).inter (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have compact:IsCompact K:=(isCompact_closedBall z hi).inter_right closed
  have plane(x:E3)(hx:x∈K):inner ℝ x m=c ∧ x∉S:=by
    refine ⟨hx.2.1,?_⟩
    intro xs
    have nonzero:z≠x:=(dist_pos.mp (lp.trans_le hx.2.2)).symm
    have seg:=distinct_singularities_in_one_genuine_flat_level_of_any_original_surface_have_the_origin_on_the_segment_between_them s finer shr A sing regular hits miss flat zs xs level hx.2.1 nonzero
    have cs:segment ℝ z x⊆closedBall z hi:=(convex_closedBall z _).segment_subset (mem_closedBall_self (dist_nonneg.trans (mem_closedBall.mp hx.1))) hx.1
    have impossible:=mem_closedBall.mp (cs seg)
    rw [dist_zero_left] at impossible
    exact small.not_ge impossible
  obtain ⟨η,ep,all⟩:=every_compact_regular_piece_of_a_genuine_flat_level_has_one_uniform_tube_where_all_original_material_has_small_rescaled_curvature_and_nearly_polar_normals s normal finer A regular hits miss flat compact plane dp
  refine ⟨η,ep,?_⟩
  filter_upwards [all] with i data
  intro e sg q r hr φ h hp eq
  let J:=concentrationPlaneInclusion flat.1
  let ray:=r • orientationRay ((φ/(2*Real.pi):ℝ):OrientationCircle)
  let foot:=z+J ray
  have distF:dist foot z=r:=by
    change ‖z+J ray-z‖=r
    rw [add_sub_cancel_left,(concentrationPlaneProjection_properties flat.1).2.2.2,norm_smul,Real.norm_of_nonneg (lp.le.trans hr.1),orientationRay_norm,mul_one]
  have lev:inner ℝ foot m=c:=by
    have zero:inner ℝ (J ray) m=0:=(normalReferencePlane_mem m _).mp ((normalReferencePlaneCoordinates flat.1) _).property
    change inner ℝ (z+J ray) m=c
    rw [inner_add_left,zero,add_zero,level]
  have zf:dist (X i q) foot=|h|:=(a_point_of_the_true_colding_minicozzi_band_has_exact_original_polar_projection_height_and_distance_to_its_ambient_plane_foot flat.1 sg z (X i q) r φ h eq).2.2.2
  exact data q foot ⟨mem_closedBall.mpr (distF.trans_le hr.2),lev,distF ▸ hr.1⟩ (zf.trans_lt hp)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_single_thin_height_window_over_the_complete_closed_punctured_annulus_of_a_genuine_nonzero_column_controls_the_unoriented_original_normal_and_curvature_of_every_point_in_each_true_colding_minicozzi_band
