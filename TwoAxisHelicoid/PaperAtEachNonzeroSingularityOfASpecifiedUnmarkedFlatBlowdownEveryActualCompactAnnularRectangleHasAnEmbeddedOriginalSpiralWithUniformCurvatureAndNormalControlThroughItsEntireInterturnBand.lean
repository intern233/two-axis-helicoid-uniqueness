import TwoAxisHelicoid.PaperEveryPrescribedNonzeroSingularityInAnActualFlatLevelOfOneUnmarkedBlowdownSupportsGenuineUniformlyThinOriginalMaterialMultigraphsOnEveryCompactPolarRectangleWithStrictTurnOrder
import TwoAxisHelicoid.PaperOneStrictTurnOrderOfATruePolarMaterialGraphForcesInjectivityAndAGenuineEmbeddedDiskOnTheWholeClosedAnnularRectangle
import TwoAxisHelicoid.PaperEveryCompactRegularPartOfOneActualFlatBlowdownPlaneHasAUniformPhysicalTubeWhereAllOriginalSheetsHaveSmallCurvatureAndNearlyPolarNormals
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex InnerProductSpace
open scoped RealInnerProductSpace Topology Manifold ContDiff
theorem every_nonzero_singularity_in_one_true_flat_level_supports_an_embedded_original_polar_spiral_with_small_curvature_and_nearly_polar_normals_on_its_entire_material_band
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n o:E3}(so:o∈S)(nz:o≠0)(flat:IsFlatBlowdownPlane A n (inner ℝ o n))
    {lo hi:ℝ}(lp:0<lo)(lh:lo≤hi)(small:hi<‖o‖)(B:ℝ){ε:ℝ}(ep:0<ε):
    let Z:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let J:=concentrationPlaneInclusion flat.1
    let D:=Icc lo hi ×ˢ Icc 0 B
    let E:=Icc lo hi ×ˢ Icc 0 (B-1)
    let Y:=fun z:ℝ×ℝ=>o+J (z.1 • orientationRay (z.2:OrientationCircle))
    ∃δ>0,∀ᶠ i in (l:Filter ℕ),∃G:ℝ×ℝ→s.carrier,
      let H:=fun z=>inner ℝ (Z i (G z)-o) n
      IsEmbedding (fun z:D=>G z.val) ∧
        (∀z∈D, |H z| < min δ ε ∧ inner ℝ n (N (coordinateToEuclidean (s.position (G z))))≠0 ∧ Z i (G z)=Y z+H z • n) ∧
        ((∀z∈E,H z<H (z.1,z.2+1)) ∨ (∀z∈E,H (z.1,z.2+1)<H z)) ∧
        ∀z∈D,∀p:s.carrier,dist (Z i p) (Y z)<δ →
          surfaceCurvatureScale s.position p<ε*a i ∧
          (‖N (coordinateToEuclidean (s.position p))-n‖<ε ∨ ‖N (coordinateToEuclidean (s.position p))+n‖<ε):=by
  intro Z J D E Y₀
  let P:=concentrationPlaneProjection flat.1
  let ray:=fun t:ℝ=>orientationRay (t:OrientationCircle)
  have rayC:Continuous ray:=orientationRay_continuous.comp (by fun_prop)
  let Y:=fun (r θ:ℝ)=>o+J (r • ray θ)
  have plane(r θ:ℝ):inner ℝ (Y r θ) n=inner ℝ o n:=by
    have zero:inner ℝ (J (r • ray θ)) n=0:=(normalReferencePlane_mem n _).mp ((normalReferencePlaneCoordinates flat.1) _).property
    exact (inner_add_left _ _ _).trans (by rw [zero,add_zero])
  have reg(r θ:ℝ)(p:0<r)(sml:r<‖o‖):Y r θ∉S:=by
    intro sy
    have sep:dist (Y r θ) o=r:=by
      rw [dist_eq_norm,show Y r θ-o=J (r • ray θ) by simp [Y],(concentrationPlaneProjection_properties flat.1).2.2.2,norm_smul,Real.norm_of_nonneg p.le,show ‖ray θ‖=1 from orientationRay_norm _,mul_one]
    have ne:o≠Y r θ:=(dist_pos.mp (sep.trans_gt p)).symm
    have seg:=distinct_singularities_in_one_genuine_flat_level_of_any_original_surface_have_the_origin_on_the_segment_between_them s finer sh A blow regular hits outside flat so sy rfl (plane r θ) ne
    have incl:segment ℝ o (Y r θ)⊆closedBall o r:=(convex_closedBall o _).segment_subset (mem_closedBall_self p.le) (mem_closedBall.mpr sep.le)
    have bnd:=mem_closedBall.mp (incl seg)
    rw [dist_zero_left] at bnd
    exact sml.not_ge bnd
  have dc:IsCompact D:=isCompact_Icc.prod isCompact_Icc
  have yc:Continuous Y₀:=continuous_const.add (J.continuous.comp (continuous_fst.smul (rayC.comp continuous_snd)))
  let K:=Y₀ '' D
  have dk:IsCompact K:=dc.image yc
  have planeK(y:E3)(yK:y∈K):inner ℝ y n=inner ℝ o n ∧ y∉S:=by
    obtain ⟨z,zd,rfl⟩:=yK
    exact ⟨plane _ _,reg _ _ (lp.trans_le zd.1.1) (zd.1.2.trans_lt small)⟩
  obtain ⟨δ,dp,tube⟩:=every_compact_regular_piece_of_a_genuine_flat_level_has_one_uniform_tube_where_all_original_material_has_small_rescaled_curvature_and_nearly_polar_normals s normal finer A regular hits outside flat dk planeK ep
  have ex:=every_nonzero_singularity_of_a_specified_flat_blowdown_level_has_arbitrarily_thin_original_material_multigraphs_over_every_compact_polar_rectangle_with_strict_turn_order_throughout s normal finer sh A blow regular hits outside so nz flat lp lh small B (lt_min dp ep)
  refine ⟨δ,dp,?_⟩
  filter_upwards [tube,ex] with i cap graph
  obtain ⟨G,gc,track,order⟩:=graph
  let h:=fun p:s.carrier=>inner ℝ (Z i p-o) n
  have proj(z:ℝ×ℝ)(zd:z∈D):P (Z i (G z))=P o+z.1 • orientationRay (z.2:OrientationCircle):=by
    have eq:Z i (G z)=Y₀ z+h (G z) • n:=(track z zd).2.2
    rw [eq]
    change P (o+J _+h (G z) • n)=_
    have pn:P (h (G z) • n)=0:=by rw [map_smul,(concentrationPlaneProjection_properties flat.1).2.1,smul_zero]
    rw [map_add,map_add,pn,add_zero,(concentrationPlaneProjection_properties flat.1).1]
  have emb:=one_strict_turn_order_of_a_genuine_continuous_circular_multigraph_makes_its_entire_closed_polar_rectangle_an_embedded_material_disk G (P ∘ Z i) h (P o) lp gc proj order
  exact ⟨G,emb,track,order,fun z zd p near=>cap p (Y₀ z) ⟨z,zd,rfl⟩ near⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_nonzero_singularity_in_one_true_flat_level_supports_an_embedded_original_polar_spiral_with_small_curvature_and_nearly_polar_normals_on_its_entire_material_band
