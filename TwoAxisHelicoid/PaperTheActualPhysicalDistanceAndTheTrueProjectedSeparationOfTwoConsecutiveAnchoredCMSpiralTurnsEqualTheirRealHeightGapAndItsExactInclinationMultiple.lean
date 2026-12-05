import TwoAxisHelicoid.PaperTheTruePlanarRadiusOfEachPointOfAnActualOrderedCMSpiralIsWithinItsFrameTiltAndPhysicalGraphHeightOfItsPrescribedPolarRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Matrix Topology RealInnerProductSpace
theorem two_consecutive_points_of_an_actual_captured_spiral_have_physical_distance_equal_to_the_height_gap_and_true_projected_distance_equal_to_the_gap_times_the_frame_tilt
    {s:PaperSurface}{a:ℝ}{q:s.carrier}{ℓ R:ℝ}{n:ℕ}{slope C D C₃:ℝ}
    (w:OriginalCapturedSpiralGapWitness s a q ℓ R n slope C D C₃){m:E3}(unit:‖m‖=1)
    {ξ:ℂ}(before:ξ∈almostFlatLogRegion (ℓ/4) (R/(2*D)) w.graph.α n)
    (after:ξ+logarithmicGraphStep∈almostFlatLogRegion (ℓ/4) (R/(2*D)) w.graph.α n):
    let X:=fun p:s.carrier=>a • coordinateToEuclidean (s.position p)
    let P:=concentrationPlaneProjection unit
    let p:=w.graph.Ψ ξ
    let p':=w.graph.Ψ (ξ+logarithmicGraphStep)
    let gap:=|w.band.u (ξ+logarithmicGraphStep)-w.band.u ξ|
    dist (X p') (X p)=gap ∧ dist (P (X p')) (P (X p))=‖graphFrameHorizontal w.band.frame m‖*gap:=by
  intro X P p p' gap
  let T:=w.band.frame
  let d:=X p'-X p
  have value(u:ℂ)(hu:u∈almostFlatLogRegion (ℓ/4) (R/(2*D)) w.graph.α n):
      T (surfaceCartesianEquiv (X (w.graph.Ψ u)-X q))=logarithmicGraph w.band.u u:=by
    have h:=w.band.primary.graph u hu
    simp only [sub_self,sub_zero] at h
    change T (surfaceCartesianEquiv (a • coordinateToEuclidean (s.position (w.graph.Ψ u))-a • coordinateToEuclidean (s.position q)))=_
    rw [map_sub,map_smul,map_smul,surfaceCartesian_toEuclidean,surfaceCartesian_toEuclidean]
    exact h
  have coords:T (surfaceCartesianEquiv d)=logarithmicGraph w.band.u (ξ+logarithmicGraphStep)-logarithmicGraph w.band.u ξ:=by
    rw [show d=(X p'-X q)-(X p-X q) by dsimp only [d];abel,surfaceCartesianEquiv.map_sub,T.map_sub,value _ after,value _ before]
  have zh:graphFrameHorizontal T d=0:=by
    apply Complex.ext
    · have h: T (surfaceCartesianEquiv d) 0=(Complex.exp (ξ+logarithmicGraphStep)).re-(Complex.exp ξ).re:=congrFun coords 0
      rw [logarithmicGraph_horizontal_period,sub_self] at h;exact h
    · have h: T (surfaceCartesianEquiv d) 1=(Complex.exp (ξ+logarithmicGraphStep)).im-(Complex.exp ξ).im:=congrFun coords 1
      rw [logarithmicGraph_horizontal_period,sub_self] at h;exact h
  have zv:T (surfaceCartesianEquiv d) 2=w.band.u (ξ+logarithmicGraphStep)-w.band.u ξ:=congrFun coords 2
  have sq:=graphFrameHorizontal_norm_identity T w.band.orthogonal d
  rw [zh,norm_zero,zv] at sq
  have eq:‖d‖^2=(w.band.u (ξ+logarithmicGraphStep)-w.band.u ξ)^2:=by linarith only [sq]
  have norm:‖d‖=gap:=(Real.sqrt_sq (norm_nonneg _)).symm.trans ((congrArg Real.sqrt eq).trans (Real.sqrt_sq_eq_abs _))
  refine ⟨(dist_eq_norm _ _).trans norm,?_⟩
  rw [dist_eq_norm,←P.map_sub]
  exact ((the_true_height_of_every_vector_and_the_true_planar_projection_of_any_graph_vertical_chord_are_controlled_by_the_horizontal_part_of_the_true_normal_in_the_ordered_frame T w.band.orthogonal unit d).2 zh).1.trans (by rw [norm])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_consecutive_points_of_an_actual_captured_spiral_have_physical_distance_equal_to_the_height_gap_and_true_projected_distance_equal_to_the_gap_times_the_frame_tilt
