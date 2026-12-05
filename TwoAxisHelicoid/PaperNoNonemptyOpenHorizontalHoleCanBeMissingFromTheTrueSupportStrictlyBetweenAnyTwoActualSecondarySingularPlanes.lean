import TwoAxisHelicoid.PaperOneRegularContactOfAnActualOpenSingularSlabWithEitherOfItsFacesForcesThatEntirePuncturedFaceIntoItsClosureAndMakesItsHorizontalProjectionDenseInTheWholePlane
import TwoAxisHelicoid.PaperEveryNonemptyStrictSlabBetweenAdjacentSecondarySingularHeightsHasARegularContactWithOneOfItsBoundingFaces
import TwoAxisHelicoid.PaperThroughEveryTrueCurvatureConcentrationOfAnyMovingSecondaryZoomAtANonzeroFirstMergerFlatLevelTheEntireParallelAffinePlaneBelongsToActualSecondarySupportOnTheOriginalFilter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff Manifold unitInterval

/-- The projected strict slab is either empty or dense in the entire
horizontal plane. This also rules out every bounded open convex hole. -/
theorem every_nonempty_strict_slab_between_two_genuine_secondary_singular_planes_has_dense_horizontal_projection_without_any_exception_near_either_puncture
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Y:=fun i=>centeredCurvatureDilation s.position (p i) (b i)
    let Z:=fun i q=>coordinateToEuclidean (Y i q)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun y:E3=>inner ℝ n y
    let P:=concentrationPlaneProjection flat.1
    let L:=materialSetTrace D.l (fun i=>range (Z i))
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀lo∈S,∀hi∈S,
      let K:={x:E3|x∈L ∧ H x∈Ioo (H lo) (H hi)}
      K.Nonempty → Dense (P '' K) := by
  intro o b Y Z S H P L here lo low hi high K nonempty
  by_cases gap:∀z∈S,H z∉Ioo (H lo) (H hi)
  · obtain ⟨v,vh,hit⟩:=every_nonempty_open_slab_between_adjacent_secondary_singular_heights_has_a_regular_spatial_contact_on_one_of_its_two_faces
      D nz wh flat normal p tp tz here lo low hi high gap nonempty
    exact (one_regular_contact_on_either_face_of_a_secondary_singular_slab_forces_contacts_over_its_entire_punctured_face_and_dense_horizontal_projection_of_the_strict_slab
      D nz wh flat normal p tp tz here lo low hi high v vh hit).2
  push Not at gap
  obtain ⟨x,xs,hx⟩:=gap
  have full:P '' K=univ:=by
    apply eq_univ_of_forall
    intro z
    let J:=concentrationPlaneInclusion flat.1
    let d:=J (z-P x)
    have ortho:inner ℝ d n=0:=(normalReferencePlane_mem n _).mp ((normalReferencePlaneCoordinates flat.1) (z-P x)).property
    have proj:P (x+d)=z:=by rw [map_add,(concentrationPlaneProjection_properties flat.1).1];abel
    refine ⟨x+d,⟨?_,?_⟩,proj⟩
    · intro V Vn
      obtain ⟨r,rp,bv⟩:=Metric.mem_nhds_iff.mp Vn
      have sec:=the_entire_parallel_affine_plane_through_each_genuine_secondary_curvature_singularity_is_supported_by_actual_original_material_on_the_same_filter
        D nz wh flat normal (Eventually.of_forall tp) tz here xs d ortho r rp
      filter_upwards [sec] with i ⟨q,hit⟩
      have same:Z i q=(t i)⁻¹ • (a i • coordinateToEuclidean (s.position q)-o i):=by
        dsimp only [Z,Y,b,o,centeredCurvatureDilation]
        rw [map_smul,map_sub,←smul_sub,smul_smul,div_eq_inv_mul]
      exact ⟨Z i q,mem_range_self _,bv (mem_ball.mpr (same.symm ▸ hit))⟩
    · change inner ℝ n (x+d)∈Ioo (H lo) (H hi)
      rw [inner_add_right,real_inner_comm d n,ortho,add_zero];exact hx
  rw [full];exact dense_univ
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_nonempty_strict_slab_between_two_genuine_secondary_singular_planes_has_dense_horizontal_projection_without_any_exception_near_either_puncture
