import TwoAxisHelicoid.PaperThePhysicalHeightAndTheTrueProjectedLengthOfAnyGraphFrameVerticalChordAreControlledByTheActualAngleBetweenTheTwoPlanes
import TwoAxisHelicoid.PaperEachIntrinsicallyControlledOriginalBlowupCoreExhibitsItsActualCapturedDiskItsMacroscopicCutRadiusAndOneWholeOrderedInterleavingSpiralGapInOneFrame
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Matrix Topology RealInnerProductSpace unitInterval
theorem along_an_entire_turn_of_an_aligned_original_spiral_the_actual_true_planar_projection_in_the_ordered_frame_is_uniformly_within_one_eighth_of_the_fixed_round_circle
    {s:PaperSurface}{a:ℝ}{q:s.carrier}{ℓ R:ℝ}{n:ℕ}{slope C D C₃:ℝ}
    (w:OriginalCapturedSpiralGapWitness s a q ℓ R n slope C D C₃){m:E3}(unit:‖m‖=1)
    (aligned:‖graphFrameHorizontal w.band.frame m‖≤1/32){r:ℝ}(rp:0<r){ξ:ℂ}
    (inside:ξ∈almostFlatLogRegion (ℓ/4) (R/(2*D)) w.graph.α n)(phase:ξ.re=Real.log r)(old:|w.band.u ξ|≤r):
    let X:=fun p:s.carrier=>a • coordinateToEuclidean (s.position p)
    let v:=X (w.graph.Ψ ξ)-X q
    let π:=fun z:E3=>z-inner ℝ z m • m
    dist (graphFrameHorizontal w.band.frame (π v)) (Complex.exp ξ)≤r/8:=by
  intro X v π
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
  have map:H (π v)=H v-inner ℝ v m • H m:=by
    apply Complex.ext <;> simp [π,H,graphFrameHorizontal]
  have cap:=(the_true_height_of_every_vector_and_the_true_planar_projection_of_any_graph_vertical_chord_are_controlled_by_the_horizontal_part_of_the_true_normal_in_the_ordered_frame T w.band.orthogonal unit v).1
  change |inner ℝ v m|≤‖H v‖*‖H m‖+|T (surfaceCartesianEquiv v) 2| at cap
  rw [horiz,rr,vertical] at cap
  have height:|inner ℝ v m|≤2*r:=by nlinarith only [cap,mul_le_mul_of_nonneg_left aligned rp.le,old,rp]
  change dist (H (π v)) (Complex.exp ξ)≤r/8
  rw [map,horiz,dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul height aligned (norm_nonneg _) (by positivity)).trans (by linarith only [rp])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.along_an_entire_turn_of_an_aligned_original_spiral_the_actual_true_planar_projection_in_the_ordered_frame_is_uniformly_within_one_eighth_of_the_fixed_round_circle
