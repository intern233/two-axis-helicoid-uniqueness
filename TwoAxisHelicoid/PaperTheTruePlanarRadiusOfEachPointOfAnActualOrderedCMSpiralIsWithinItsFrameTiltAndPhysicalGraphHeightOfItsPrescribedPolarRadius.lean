import TwoAxisHelicoid.PaperTheTruePlanarProjectionOfAWholeAlignedOriginalMacroscopicCMSpiralTurnStaysWithinOneEighthOfItsFramedRoundCircleAtEveryActualPhase
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Matrix Topology RealInnerProductSpace
theorem the_true_projected_radius_of_a_point_on_an_actual_captured_spiral_differs_from_its_ordered_frame_radius_by_at_most_the_graph_height_plus_the_radius_times_the_frame_tilt
    {s:PaperSurface}{a:ℝ}{q:s.carrier}{ℓ R:ℝ}{n:ℕ}{slope C D C₃:ℝ}
    (w:OriginalCapturedSpiralGapWitness s a q ℓ R n slope C D C₃){m:E3}(unit:‖m‖=1)
    {r:ℝ}(rp:0<r){ξ:ℂ}
    (inside:ξ∈almostFlatLogRegion (ℓ/4) (R/(2*D)) w.graph.α n)(phase:ξ.re=Real.log r):
    let X:=fun p:s.carrier=>a • coordinateToEuclidean (s.position p)
    let v:=X (w.graph.Ψ ξ)-X q
    let P:=concentrationPlaneProjection unit
    |‖P v‖-r|≤|w.band.u ξ|+r*‖graphFrameHorizontal w.band.frame m‖:=by
  intro X v P
  let T:=w.band.frame
  let H:=graphFrameHorizontal T
  have eq:T (surfaceCartesianEquiv v)=logarithmicGraph w.band.u ξ:=by
    have h:=w.band.primary.graph ξ inside
    simp only [sub_self,sub_zero] at h
    change T (surfaceCartesianEquiv (a • coordinateToEuclidean (s.position (w.graph.Ψ ξ))-a • coordinateToEuclidean (s.position q)))=_
    rw [map_sub,map_smul,map_smul,surfaceCartesian_toEuclidean,surfaceCartesian_toEuclidean]
    exact h
  have horiz:H v=Complex.exp ξ:=by apply Complex.ext <;> [exact congrFun eq 0;exact congrFun eq 1]
  have vertical:T (surfaceCartesianEquiv v) 2=w.band.u ξ:=congrFun eq 2
  have rr:‖Complex.exp ξ‖=r:=by rw [Complex.norm_exp,phase,Real.exp_log rp]
  have ht:=(the_true_height_of_every_vector_and_the_true_planar_projection_of_any_graph_vertical_chord_are_controlled_by_the_horizontal_part_of_the_true_normal_in_the_ordered_frame T w.band.orthogonal unit v).1
  change |inner ℝ v m|≤‖H v‖*‖H m‖+|T (surfaceCartesianEquiv v) 2| at ht
  rw [horiz,vertical,rr] at ht
  have metric:=graphFrameHorizontal_norm_identity T w.band.orthogonal v
  change ‖H v‖^2+(T (surfaceCartesianEquiv v) 2)^2=‖v‖^2 at metric
  rw [horiz,vertical,rr] at metric
  have low:r≤‖v‖:=le_of_sq_le_sq (by nlinarith only [metric,sq_nonneg (w.band.u ξ)]) (norm_nonneg _)
  have high:‖v‖≤r+|w.band.u ξ|:=by
    apply le_of_sq_le_sq _ (add_nonneg rp.le (abs_nonneg _))
    nlinarith only [metric,sq_abs (w.band.u ξ),mul_nonneg rp.le (abs_nonneg (w.band.u ξ))]
  have proj:concentrationPlaneInclusion unit (P v)=v-inner ℝ v m • m:=by
    change (((normalReferencePlaneCoordinates unit) ((normalReferencePlaneCoordinates unit).symm ((normalReferencePlane m).orthogonalProjectionOnto v)):normalReferencePlane m):E3)=_
    rw [LinearIsometryEquiv.apply_symm_apply,normalReferencePlane_projection unit,fixedNormalProjection_apply];rfl
  have space:‖v‖≤‖P v‖+|inner ℝ v m|:=by
    have decomp:v=concentrationPlaneInclusion unit (P v)+inner ℝ v m • m:=by rw [proj,sub_add_cancel]
    calc
      ‖v‖=‖concentrationPlaneInclusion unit (P v)+inner ℝ v m • m‖:=congrArg norm decomp
      _≤_:=by simpa only [(concentrationPlaneProjection_properties unit).2.2.2,norm_smul,Real.norm_eq_abs,unit,mul_one] using norm_add_le (concentrationPlaneInclusion unit (P v)) (inner ℝ v m • m)
  exact abs_le.mpr ⟨by linarith only [low,ht,space],by linarith only [high,(concentrationPlaneProjection_properties unit).2.2.1 v,mul_nonneg rp.le (norm_nonneg (H m))]⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_projected_radius_of_a_point_on_an_actual_captured_spiral_differs_from_its_ordered_frame_radius_by_at_most_the_graph_height_plus_the_radius_times_the_frame_tilt
