import TwoAxisHelicoid.PaperEveryGenuineFirstMergerRawBlowdownOnAnUnmarkedSurfaceHasAnActualNonzeroSpatialCurvatureSingularity
import TwoAxisHelicoid.PaperQuadraticCurvatureDecayOnAnyUnmarkedSurfaceForcesAGenuineFirstMergerWithItsActualNeckOnAnUnboundedFlatLevelFreeSide
import TwoAxisHelicoid.PaperClosedDirectionsQuadraticCurvatureDichotomy

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- On every original unmarked surface the scale-invariant curvature is arbitrarily
large arbitrarily far from the origin. -/
theorem radius_times_curvature_is_unbounded_arbitrarily_far_out_on_every_unmarked_original_minimal_punctured_torus
    (s:PaperSurface)(C R:ℝ):
    ∃q:s.carrier,R≤‖coordinateToEuclidean (s.position q)‖ ∧
      C<‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q:=by
  by_contra! bound
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _:PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  obtain ⟨core⟩:Nonempty s.carrier:=inferInstance
  let D:=|C|+1
  have pos:0<D:=by dsimp [D];positivity
  have le:C≤D:=(le_abs_self C).trans (by dsimp [D];linarith)
  obtain ⟨a,M,iso,_⟩:=quadratic_curvature_decay_on_an_unmarked_original_forces_a_real_first_merger_whose_neck_crosses_its_sphere_and_runs_to_unbounded_height
    s core pos (fun q far=>(bound q far).trans le)
  -- This singular point comes from the same first-merger atlas that the decay bound localizes.
  obtain ⟨x,hx,ne⟩:=every_actual_first_merger_raw_blowdown_has_a_nonzero_curvature_singularity M
  exact ne (iso ▸ hx : x∈({0}:Set E3))

/-- An actual blowdown of every original unmarked surface concentrates curvature
at a point of the unit sphere. Both the convergence atlas and its genuine central
flat plane belong to this same choice of scales. -/
theorem every_unmarked_original_minimal_punctured_torus_has_a_genuine_raw_blowdown_with_curvature_concentrating_on_the_unit_sphere
    (s:PaperSurface):
    ∃(d:ℕ→ℝ)(k:Ultrafilter ℕ)(T P:Set E3)(B:BlowdownRegularAtlas s d k T P),
      Tendsto d atTop (𝓝 0) ∧ (k:Filter ℕ)≤atTop ∧ (0:E3)∈T ∧
      (∀x∈T,∀V∈𝓝 x,∀C:ℝ,∀ᶠ i in atTop,∃p:s.carrier,d i • coordinateToEuclidean (s.position p)∈V ∧ C<surfaceCurvatureScale (fun q=>d i • s.position q) p) ∧
      (∀x∉T,∃V∈𝓝 x,∃C:ℝ,∀ᶠ i in atTop,∀p:s.carrier,d i • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>d i • s.position q) p≤C) ∧
      (∀x∈P,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,d i • coordinateToEuclidean (s.position p)∈V) ∧
      (∀x∉P,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,d i • coordinateToEuclidean (s.position p)∉V) ∧
      ∃n:E3,IsFlatBlowdownPlane B n 0 ∧
      ∃x∈T,‖x‖=1:=by
  rcases closed_directions_have_uniform_decay_or_a_raw_unit_singularity s univ isClosed_univ with bounded|singular
  · obtain ⟨C,_,R,_,cover⟩:=bounded
    obtain ⟨q,far,big⟩:=radius_times_curvature_is_unbounded_arbitrarily_far_out_on_every_unmarked_original_minimal_punctured_torus s C R
    exact (big.not_ge (cover q far (mem_univ _))).elim
  · obtain ⟨d,T,P,k,_,sd,_,_,zero,_,fine,bl,rg,ht,off,⟨B⟩,x,xs,_,xu⟩:=singular
    obtain ⟨n,central,_⟩:=every_actual_blowdown_of_an_unmarked_original_surface_has_a_central_plane_and_a_closed_parallel_flat_height_set s fine sd B bl rg ht off
    exact ⟨d,k,T,P,B,sd,fine,zero,bl,rg,ht,off,n,central,x,xs,xu⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.radius_times_curvature_is_unbounded_arbitrarily_far_out_on_every_unmarked_original_minimal_punctured_torus
#print axioms TwoAxisHelicoid.Paper.every_unmarked_original_minimal_punctured_torus_has_a_genuine_raw_blowdown_with_curvature_concentrating_on_the_unit_sphere
