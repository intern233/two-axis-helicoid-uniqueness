import TwoAxisHelicoid.PaperTheSignedPlanarCompanionCorrectionVanishesOverTheTrueAxis
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem convergence_of_every_physical_scalar_projection_gives_the_whole_vector_limit
    {ι:Type*}{l:Filter ι}{V:ι→E3}{y:E3}
    (all:∀v:E3,Tendsto (fun i=>inner ℝ v (V i)) l (𝓝 (inner ℝ v y))):Tendsto V l (𝓝 y):=by
  apply surfaceCartesianEquiv.toHomeomorph.isInducing.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  have eq(p:E3):inner ℝ (EuclideanSpace.single i (1:ℝ)) p=(surfaceCartesianEquiv p) i:=by
    rw [EuclideanSpace.inner_single_left,map_one,one_mul];rfl
  change Tendsto (fun j=>(surfaceCartesianEquiv (V j)) i) l (𝓝 ((surfaceCartesianEquiv y) i))
  simpa only [eq] using all (EuclideanSpace.single i 1)

theorem all_signed_planar_remainder_limits_give_the_complete_original_vector_conjugate_profile
    {Q ι:Type*}{l:Filter ι}(a:ι→ℝ)(X Y R:Q→RawSpatialCoordinates)(m:E3)(q:ι→Q){v:E3}
    (all:∀u:E3,Tendsto (fun i=>originalSignedPlaneCompanionRemainder m u (a i) (X (q i)) (Y (q i)) (R (q i))) l (𝓝 (inner ℝ u v))):
    Tendsto (fun i=>a i • coordinateToEuclidean (Y (q i))+
      originalPoleOrientationSign m (coordinateToEuclidean (R (q i))) •
        originalPhysicalPlaneQuarterTurn m (a i • coordinateToEuclidean (X (q i)))) l (𝓝 v):=by
  apply convergence_of_every_physical_scalar_projection_gives_the_whole_vector_limit
  intro u
  simpa only [signed_plane_remainder_is_the_actual_conjugate_plus_the_signed_euclidean_quarter_turn,inner_add_right,
    real_inner_smul_right] using all u
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.convergence_of_every_physical_scalar_projection_gives_the_whole_vector_limit
#print axioms TwoAxisHelicoid.Paper.all_signed_planar_remainder_limits_give_the_complete_original_vector_conjugate_profile

