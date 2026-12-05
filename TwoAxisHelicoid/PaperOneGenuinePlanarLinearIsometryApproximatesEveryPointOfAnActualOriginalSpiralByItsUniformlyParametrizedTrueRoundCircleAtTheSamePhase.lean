import TwoAxisHelicoid.PaperTheActualOrthogonalCMFrameHasOneGenuineComplexPlaneIsometryApproximatingTheTrueNormalProjectionOnEveryVectorWithAnExplicitHeightAndInclinationError
import TwoAxisHelicoid.PaperAnActualAlignedCMSpiralTurnAndBothItsOrderedEndsHavePreciseTrueRoundAnnulusAndShortChordEstimatesUniformForEveryNearbyFixedPhysicalCenter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Matrix Topology RealInnerProductSpace unitInterval
theorem one_fixed_physical_planar_isometry_controls_the_distance_from_each_original_spiral_sample_to_its_true_round_circle_at_exactly_the_same_argument_and_controls_its_true_normal_height
    {s:PaperSurface}{a:ℝ}{q:s.carrier}{ℓ R:ℝ}{n:ℕ}{slope C D C₃:ℝ}
    (w:OriginalCapturedSpiralGapWitness s a q ℓ R n slope C D C₃){m:E3}(unit:‖m‖=1)
    {r η:ℝ}(rp:0<r)(ep:0<η)(aligned:‖graphFrameHorizontal w.band.frame m‖≤η/32)(c:ℂ):
    let X:=fun p:s.carrier=>a • coordinateToEuclidean (s.position p)
    let P:=concentrationPlaneProjection unit
    dist (P (X q)) c≤η*r/32 →
    ∃U:ℂ→ₗᵢ[ℝ]ℂ,∀ξ∈almostFlatLogRegion (ℓ/4) (R/(2*D)) w.graph.α n,ξ.re=Real.log r →
      |w.band.u ξ|≤η*r/8 →
      dist (c+U (Complex.exp ξ)) (P (X (w.graph.Ψ ξ)))≤η*r/4 ∧
      |inner ℝ (X (w.graph.Ψ ξ)-X q) m|≤η*r/4:=by
  intro X P center
  let T:=w.band.frame
  let H:=graphFrameHorizontal T
  obtain ⟨U,approx⟩:=an_orthogonal_spiral_frame_admits_a_single_genuine_planar_linear_isometry_approximating_the_true_projection_of_every_physical_vector_by_its_old_horizontal_coordinate T w.band.orthogonal unit
  refine ⟨U,?_⟩
  intro ξ inside phase small
  let v:=X (w.graph.Ψ ξ)-X q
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
  have projected:=approx v
  change dist (P v) (U (H v))≤|T (surfaceCartesianEquiv v) 2|+2*‖H v‖*‖H m‖ at projected
  rw [horiz,vertical,rr] at projected
  have d:dist (P (X q)+U (Complex.exp ξ)) (P (X (w.graph.Ψ ξ)))=dist (P v) (U (Complex.exp ξ)):=by
    rw [dist_comm,dist_eq_norm,dist_eq_norm]
    congr 1
    dsimp only [v]
    rw [P.map_sub]
    abel
  have c':dist (c+U (Complex.exp ξ)) (P (X q)+U (Complex.exp ξ))≤η*r/32:=by
    rw [dist_add_right,dist_comm]
    exact center
  constructor
  · have tri:=dist_triangle (c+U (Complex.exp ξ)) (P (X q)+U (Complex.exp ξ)) (P (X (w.graph.Ψ ξ)))
    rw [d] at tri
    nlinarith only [tri,c',projected,small,mul_le_mul_of_nonneg_left aligned rp.le,mul_pos ep rp]
  · nlinarith only [ht,small,mul_le_mul_of_nonneg_left aligned rp.le,mul_pos ep rp]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_fixed_physical_planar_isometry_controls_the_distance_from_each_original_spiral_sample_to_its_true_round_circle_at_exactly_the_same_argument_and_controls_its_true_normal_height
