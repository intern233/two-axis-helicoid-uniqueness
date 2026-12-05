import TwoAxisHelicoid.PaperTheSignedPlanarConjugateRemainderHasVanishingDifferentialOnEachTrueFlatLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace
/-- The Euclidean quarter-turn around the fixed oriented axis acting
on its perpendicular plane, with the axial component sent to zero. -/
def originalPhysicalPlaneQuarterTurn (m:E3):E3→L[ℝ]E3:=
  coordinateToEuclidean.comp ((rawCrossContinuous (surfaceCartesianEquiv m)).comp surfaceCartesianEquiv.toContinuousLinearMap)

theorem originalPhysicalPlaneQuarterTurn_vanishes_on_axis (m:E3)(t:ℝ):
    originalPhysicalPlaneQuarterTurn m (t • m)=0:=by
  rw [map_smul]
  have id:originalPhysicalPlaneQuarterTurn m m=coordinateToEuclidean (surfaceCartesianEquiv m ⨯₃ surfaceCartesianEquiv m):=rfl
  rw [id,cross_self,map_zero,smul_zero]

theorem signed_plane_remainder_is_the_actual_conjugate_plus_the_signed_euclidean_quarter_turn
    (m v:E3)(a:ℝ)(X Y R:RawSpatialCoordinates):
    originalSignedPlaneCompanionRemainder m v a X Y R=inner ℝ v (a • coordinateToEuclidean Y)+
      originalPoleOrientationSign m (coordinateToEuclidean R)*inner ℝ v (originalPhysicalPlaneQuarterTurn m (a • coordinateToEuclidean X)):=by
  have id:originalPhysicalPlaneQuarterTurn m (a • coordinateToEuclidean X)=coordinateToEuclidean (rawCrossContinuous (surfaceCartesianEquiv m) (a • X)):=by
    change coordinateToEuclidean (rawCrossContinuous (surfaceCartesianEquiv m) (surfaceCartesianEquiv (a • coordinateToEuclidean X)))=_
    rw [map_smul];rfl
  rw [id]
  change inner ℝ v (coordinateToEuclidean (a • Y+originalPoleOrientationSign m (coordinateToEuclidean R) •
    rawCrossContinuous (surfaceCartesianEquiv m) (a • X)))=_
  simp only [map_add,map_smul,inner_add_right,real_inner_smul_right]

/-- At any material sequence converging to an axial point, its signed
quarter-turn correction tends to zero without any orientation limit. -/
theorem true_signed_material_plane_remainder_converges_to_the_original_axial_fiber_value
    {Q ι:Type*}{l:Filter ι}(a:ι→ℝ)(X Y R:Q→RawSpatialCoordinates)(m v:E3)(q:ι→Q){t:ℝ}
    (cx:Tendsto (fun i=>a i • coordinateToEuclidean (X (q i))) l (𝓝 (t • m))){h:ℝ}
    (cy:Tendsto (fun i=>inner ℝ v (a i • coordinateToEuclidean (Y (q i)))) l (𝓝 h)):
    Tendsto (fun i=>originalSignedPlaneCompanionRemainder m v (a i) (X (q i)) (Y (q i)) (R (q i))) l (𝓝 h):=by
  let W:=originalPhysicalPlaneQuarterTurn m
  have cw:Tendsto (fun i=>W (a i • coordinateToEuclidean (X (q i)))) l (𝓝 0):=by
    simpa only [Function.comp_def,W,originalPhysicalPlaneQuarterTurn_vanishes_on_axis] using (W.continuous.tendsto (t • m)).comp cx
  have val:Tendsto (fun i=>inner ℝ v (W (a i • coordinateToEuclidean (X (q i))))) l (𝓝 0):=by
    simpa only [inner_zero_right] using ((tendsto_const_nhds (x:=v)).inner cw)
  have term:Tendsto (fun i=>originalPoleOrientationSign m (coordinateToEuclidean (R (q i)))*
      inner ℝ v (W (a i • coordinateToEuclidean (X (q i))))) l (𝓝 0):=by
    apply squeeze_zero_norm (fun i=>?_) (show Tendsto (fun i=>‖inner ℝ v (W (a i • coordinateToEuclidean (X (q i))))‖) l (𝓝 0) from by simpa only [norm_zero] using val.norm)
    rw [norm_mul]
    have id:‖originalPoleOrientationSign m (coordinateToEuclidean (R (q i)))‖=1:=by
      rw [originalPoleOrientationSign];split <;> simp
    rw [id,one_mul]
  simpa only [signed_plane_remainder_is_the_actual_conjugate_plus_the_signed_euclidean_quarter_turn,add_zero,W] using cy.add term
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.originalPhysicalPlaneQuarterTurn_vanishes_on_axis
#print axioms TwoAxisHelicoid.Paper.signed_plane_remainder_is_the_actual_conjugate_plus_the_signed_euclidean_quarter_turn
#print axioms TwoAxisHelicoid.Paper.true_signed_material_plane_remainder_converges_to_the_original_axial_fiber_value

