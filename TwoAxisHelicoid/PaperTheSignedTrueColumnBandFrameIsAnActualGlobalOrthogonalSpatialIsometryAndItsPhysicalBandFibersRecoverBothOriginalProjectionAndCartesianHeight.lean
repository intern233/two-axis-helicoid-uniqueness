import TwoAxisHelicoid.PaperTheSignedCartesianCoordinatesCenteredAtATrueColumnIdentifyItsRadianRaysWithTheCMPhysicalBandMapAndPreserveAllAmbientDistances
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem the_signed_cartesian_frame_of_a_genuine_column_is_a_global_orthogonal_spatial_isometry
    {m:E3}(unit:‖m‖=1){e:ℝ}(sg:e=1 ∨ e= -1):
    ∃T:E3≃ₗᵢ[ℝ]E3,∀x:E3,T x=coordinateToEuclidean (signedTrueColumnCartesianFrame unit e x):=by
  let P:=concentrationPlaneProjection unit
  let A:E3→ₗ[ℝ](Fin 3→ℝ):={
    toFun:=signedTrueColumnCartesianFrame unit e
    map_add':=by intro x y;change ![(P (x+y)).re,(P (x+y)).im,-e*inner ℝ (x+y) m]=_;rw [P.map_add,inner_add_left,mul_add];ext i;fin_cases i <;> rfl
    map_smul':=by intro a x;change ![(P (a • x)).re,(P (a • x)).im,-e*inner ℝ (a • x) m]=_;rw [P.map_smul,real_inner_smul_left];ext i;fin_cases i <;> simp [signedTrueColumnCartesianFrame,Complex.real_smul,P];ring}
  let C:=coordinateToEuclidean.toLinearMap.comp A
  let I:E3→ₗᵢ[ℝ]E3:={C with norm_map':=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map unit sg).2.1}
  exact ⟨LinearIsometryEquiv.ofSurjective I (LinearMap.injective_iff_surjective.mp I.injective),fun _=>rfl⟩
theorem a_point_of_the_true_colding_minicozzi_band_has_exact_original_polar_projection_height_and_distance_to_its_ambient_plane_foot
    {m:E3}(unit:‖m‖=1){e:ℝ}(sg:e=1 ∨ e= -1)(z x:E3)(r φ h:ℝ):
    let P:=concentrationPlaneProjection unit
    let J:=concentrationPlaneInclusion unit
    let ray:=r • orientationRay ((φ/(2*Real.pi):ℝ):OrientationCircle)
    let foot:=z+J ray
    signedTrueColumnCartesianFrame unit e (x-z)=otherHalfBandMap (r,φ,h) →
      P x=P z+ray ∧ -e*(inner ℝ x m-inner ℝ z m)=h ∧
        x=foot+(-e*h) • m ∧ dist x foot=|h|:=by
  intro P J ray foot eq
  let y:=foot+(-e*h) • m
  have j0:inner ℝ (J ray) m=0:=(normalReferencePlane_mem m _).mp ((normalReferencePlaneCoordinates unit) _).property
  have py:P y=P z+ray:=by
    change P (z+J ray+(-e*h) • m)=_
    rw [P.map_add,P.map_smul,(concentrationPlaneProjection_properties unit).2.1,smul_zero,add_zero,P.map_add,(concentrationPlaneProjection_properties unit).1]
  have ny:inner ℝ y m-inner ℝ z m= -e*h:=by
    change inner ℝ (z+J ray+(-e*h) • m) m-inner ℝ z m=_
    rw [inner_add_left,inner_add_left,j0,real_inner_smul_left,real_inner_self_eq_norm_sq,unit];ring
  have rot:(-e)*(-e*h)=h:=by rcases sg with eq|eq <;> rw [eq] <;> ring
  have fr:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map unit sg).2.2.1 y z r φ py
  rw [ny,rot] at fr
  obtain ⟨T,t⟩:=the_signed_cartesian_frame_of_a_genuine_column_is_a_global_orthogonal_spatial_isometry unit sg
  have same:T (x-z)=T (y-z):=by rw [t,t];exact congrArg coordinateToEuclidean (eq.trans fr.symm)
  have xy:x=y:=sub_left_inj.mp (T.injective same)
  rw [xy,ny,rot]
  refine ⟨py,rfl,rfl,?_⟩
  change dist (foot+(-e*h) • m) foot=_
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,unit,mul_one,Real.norm_eq_abs,abs_mul,abs_neg,show |e|=1 by rcases sg with eq|eq <;> simp [eq],one_mul]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_signed_cartesian_frame_of_a_genuine_column_is_a_global_orthogonal_spatial_isometry
#print axioms TwoAxisHelicoid.Paper.a_point_of_the_true_colding_minicozzi_band_has_exact_original_polar_projection_height_and_distance_to_its_ambient_plane_foot
