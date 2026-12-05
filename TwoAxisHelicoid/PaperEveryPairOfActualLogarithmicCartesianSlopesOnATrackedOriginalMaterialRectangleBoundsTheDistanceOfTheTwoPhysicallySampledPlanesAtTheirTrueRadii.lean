import TwoAxisHelicoid.PaperOnEveryActualFiniteFixedFrameOriginalMaterialSpiralTheCanonicalHeightIsAnalyticLogMinimalAndTheSingleNormalizedDominantHorizontalCoordinateHasItsTrueHolomorphicGaussMapAndExactDifferential
import TwoAxisHelicoid.PaperTheUnorientedNormalsOfAnyTwoGenuineFixedFrameMaterialGraphsDifferByAtMostTwiceTheDifferenceOfTheirActualCartesianGradientsInTheOriginalSpatialFrame
import TwoAxisHelicoid.PaperTheCanonicalLogarithmicCartesianGradientsAroundEveryAngularCircleInEveryTrueOriginalFixedFrameRectangleHaveArbitrarilySmallDiameterSimultaneouslyOverItsEntireRadialHorizon
import TwoAxisHelicoid.PaperTheMeasuredPlaneNormalsAtAllOriginalScalesStayInOneFixedConeOnceEveryTrackedFiniteAnnulusStrictlyImprovesItsOuterPlaneTilt
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology
open scoped Topology RealInnerProductSpace ContDiff

theorem on_every_true_fixed_frame_original_rectangle_any_two_logarithmic_cartesian_slope_marks_control_the_distance_of_the_two_actually_sampled_planes_at_their_true_material_radii
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {u:ℝ→E3}(choice:SamplesOriginalCentralPlanesAtVanishingScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) u):
    ∃η>0,∀ε∈Ioc (0:ℝ) η,∀τ>0,∃d>0,∀a∈Ioo (0:ℝ) d,∀{m:E3}(mu:‖m‖=1){R B:ℝ},1≤R→0≤B→
    (∀r∈Icc (1:ℝ) R,‖u (a/r)-m‖≤ε ∨ ‖u (a/r)+m‖≤ε) →
    ∀F:C(Icc (1:ℝ) R × Icc (0:ℝ) B,s.carrier),
    let X:=coordinateToEuclidean ∘ s.position
    let p:=materialCartesianSlopeOfLogHeight (originalFixedFrameLogHeight s F a m) 1
    (∀(r:Icc (1:ℝ) R)(y:Icc (0:ℝ) B),let q:=F (r,y)
      concentrationPlaneProjection mu (a • X q)=r.val • orientationRay (y.val:OrientationCircle) ∧
      |inner ℝ (a • X q) m|≤8*ε*r.val ∧ (‖N (X q)-m‖≤2*ε ∨ ‖N (X q)+m‖≤2*ε)) →
    ∀z∈originalFixedFrameLogDomain R B,∀w∈originalFixedFrameLogDomain R B,
      coreNormalDistance (u (a/Real.exp z.re)) (u (a/Real.exp w.re))≤2*τ+2*‖p z-p w‖:=by
  obtain ⟨η,ηp,samples⟩:=at_each_single_fixed_physical_radius_in_any_tracked_annulus_all_original_material_inside_its_invariant_height_cone_approaches_the_same_actually_sampled_plane_to_arbitrarily_high_accuracy_independent_of_the_tracking_tolerance s normal choice
  refine ⟨min η (1/16),lt_min ηp (by norm_num),?_⟩
  intro ε eb τ tp
  obtain ⟨d,dp,raw⟩:=samples ε ⟨eb.1,eb.2.trans (min_le_left _ _)⟩ τ tp
  refine ⟨d,dp,?_⟩
  intro a ab m mu R B rp bp track F X p fields
  obtain ⟨_,_,actual⟩:=every_true_fixed_frame_original_material_rectangle_has_one_normalized_dominant_horizontal_coordinate_with_the_true_log_minimal_height_and_holomorphic_gauss_field
    s normal ab.1 rp bp eb.1.le (eb.2.trans (min_le_right _ _)) mu F (fun r y=>(fields r y).1) (fun r y=>(fields r y).2.2) 0 0
  have geometry (z:ℂ)(hz:z∈originalFixedFrameLogDomain R B):
      ∃n:E3,‖n‖=1 ∧ coreNormalDistance n (u (a/Real.exp z.re))≤τ ∧
        concentrationPlaneProjection mu n= -(inner ℝ n m) • p z:=by
    have closed:=originalFixedFrameLogDomain_subset_closed (lt_of_lt_of_le zero_lt_one rp) hz
    let r:Icc (1:ℝ) R:=⟨Real.exp z.re,closed.1⟩
    let t:Icc (0:ℝ) B:=⟨z.im/(2*Real.pi),closed.2⟩
    let v:=F (r,t)
    have axis:‖concentrationPlaneProjection mu (a • X v)‖=r:=by
      rw [(fields r t).1,norm_smul,orientationRay_norm,mul_one,Real.norm_of_nonneg (zero_le_one.trans r.property.1)]
    have atv:=raw a ab r r.property.1 m mu (track r r.property) v axis (fields r t).2.1
    exact ⟨N (X v),normal.unit _ ⟨v,rfl⟩,(min_lt_iff.mpr atv.2).le,(actual z hz).2.2.2.2.1 closed⟩
  intro z hz w hw
  obtain ⟨n₀,u₀,b₀,g₀⟩:=geometry z hz
  obtain ⟨n₁,u₁,b₁,g₁⟩:=geometry w hw
  have measured:=the_true_unoriented_unit_normals_of_any_two_genuine_material_graphs_in_one_fixed_plane_differ_by_at_most_twice_their_actual_cartesian_slope_difference mu u₀ u₁ g₀ g₁
  have tr₀:=the_chord_distance_between_unoriented_physical_plane_normals_obeys_the_triangle_inequality (u (a/Real.exp z.re)) n₀ (u (a/Real.exp w.re))
  have tr₁:=the_chord_distance_between_unoriented_physical_plane_normals_obeys_the_triangle_inequality n₀ n₁ (u (a/Real.exp w.re))
  rw [the_chord_distance_between_unoriented_physical_plane_normals_is_symmetric _ n₀] at tr₀
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_every_true_fixed_frame_original_rectangle_any_two_logarithmic_cartesian_slope_marks_control_the_distance_of_the_two_actually_sampled_planes_at_their_true_material_radii
