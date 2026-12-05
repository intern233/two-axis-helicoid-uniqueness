import TwoAxisHelicoid.PaperThePhysicalHeightAndTheTrueProjectedLengthOfAnyGraphFrameVerticalChordAreControlledByTheActualAngleBetweenTheTwoPlanes
import TwoAxisHelicoid.PaperAnchoredMacroscopicMultigraphHasSharpSmallSlopeHeightAtEveryIntermediateRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Matrix Topology RealInnerProductSpace
theorem every_point_of_an_aligned_original_anchored_spiral_has_true_height_bounded_by_its_polar_radius_times_the_total_tilt_plus_the_anchoring_error
    {s:PaperSurface}{a:ℝ}{q:s.carrier}{ℓ L σ b:ℝ}{n:ℕ}
    (G:OriginalAnchoredBlowupGraph (fun p=>a • coordinateToEuclidean (s.position p)) (fun p=>a • s.position p) q ℓ L n σ b)
    (positive:0<ℓ)(width:ℓ<L)(slope:0≤σ){m:E3}(unit:‖m‖=1){η:ℝ}(align:‖graphFrameHorizontal G.T m‖≤η)
    {w:ℂ}(inside:w∈almostFlatLogRegion (ℓ/4) L G.α n)(radial:Real.log ℓ≤w.re):
    let X:=fun p:s.carrier=>a • coordinateToEuclidean (s.position p)
    let v:=X (G.Ψ w)-X q
    let r:=Real.exp w.re
    let E:=3*ℓ+σ*(2*Real.pi*(n:ℝ)*ℓ+r)
    graphFrameHorizontal G.T v=Complex.exp w ∧ G.T (surfaceCartesianEquiv v) 2=G.u w ∧
      r≤‖v‖ ∧ ‖v‖≤r+E ∧ |inner ℝ v m|≤r*η+E:=by
  intro X v r E
  have eq:G.T (surfaceCartesianEquiv v)=logarithmicGraph G.u w:=by
    change G.T (surfaceCartesianEquiv (a • coordinateToEuclidean (s.position (G.Ψ w))-a • coordinateToEuclidean (s.position q)))=_
    rw [map_sub,map_smul,map_smul,surfaceCartesian_toEuclidean,surfaceCartesian_toEuclidean]
    exact G.graph.graph w inside
  have horizontal:graphFrameHorizontal G.T v=Complex.exp w:=by
    apply Complex.ext
    · exact congrFun eq 0
    · exact congrFun eq 1
  have vertical:G.T (surfaceCartesianEquiv v) 2=G.u w:=congrFun eq 2
  have cap:|G.u w|≤E:=G.height_le_of_inner_anchor (fun p=>by rw [map_smul]) positive width slope inside radial
  have length:=graphFrameHorizontal_norm_identity G.T G.graph.orthogonal v
  rw [horizontal,Complex.norm_exp,vertical] at length
  have rp:0≤r:=(Real.exp_pos _).le
  have low:r≤‖v‖:=le_of_sq_le_sq (by nlinarith only [length,sq_nonneg (G.u w)]) (norm_nonneg _)
  have high:‖v‖≤r+|G.u w|:=by
    apply le_of_sq_le_sq _ (add_nonneg rp (abs_nonneg _))
    change r^2+(G.u w)^2=‖v‖^2 at length
    nlinarith only [length,sq_abs (G.u w),mul_nonneg rp (abs_nonneg (G.u w))]
  have ht:=(the_true_height_of_every_vector_and_the_true_planar_projection_of_any_graph_vertical_chord_are_controlled_by_the_horizontal_part_of_the_true_normal_in_the_ordered_frame G.T G.graph.orthogonal unit v).1
  change |inner ℝ v m|≤‖graphFrameHorizontal G.T v‖*‖graphFrameHorizontal G.T m‖+|G.T (surfaceCartesianEquiv v) 2| at ht
  rw [horizontal,Complex.norm_exp,vertical] at ht
  exact ⟨horizontal,vertical,low,high.trans (add_le_add_right cap r),ht.trans (add_le_add (mul_le_mul_of_nonneg_left align rp) cap)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_point_of_an_aligned_original_anchored_spiral_has_true_height_bounded_by_its_polar_radius_times_the_total_tilt_plus_the_anchoring_error
