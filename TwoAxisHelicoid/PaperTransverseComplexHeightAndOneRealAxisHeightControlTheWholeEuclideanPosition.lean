import TwoAxisHelicoid.PaperPhysicalQuarterTurnAndEquatorialVectorLimitsControlNormAndScalarProduct
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Matrix InnerProductSpace Complex
open scoped Topology RealInnerProductSpace

theorem squared_physical_radius_is_the_sum_of_two_transverse_and_one_axial_component
    (m u x:E3)(mu:‖m‖=1)(uu:‖u‖=1)(perp:inner ℝ m u=0):
    ‖x‖^2=(inner ℝ m x)^2+(inner ℝ u x)^2+(inner ℝ u (originalPhysicalPlaneQuarterTurn m x))^2:=by
  let T:=surfaceCartesianEquiv
  have raw(v w:E3):T v ⬝ᵥ T w=inner ℝ v w:=by
    simpa only [T,surfaceEuclidean_toCartesian] using (disk_cartesian_inner (surfaceCartesianEquiv v) (surfaceCartesianEquiv w)).symm
  have triple:originalPhysicalPlaneQuarterTurn u (originalPhysicalPlaneQuarterTurn m x)=inner ℝ u x • m:=by
    apply T.injective
    change T u ⨯₃ (T m ⨯₃ T x)=T (inner ℝ u x • m)
    rw [cross_cross_eq_smul_sub_smul',raw,raw,perp,zero_smul,sub_zero,map_smul]
  have e:‖originalPhysicalPlaneQuarterTurn u (originalPhysicalPlaneQuarterTurn m x)‖^2=(inner ℝ u x)^2:=by
    rw [triple,norm_smul,mu,mul_one,Real.norm_eq_abs,sq_abs]
  rw [(true_spatial_quarter_turn_is_perpendicular_and_has_the_exact_transverse_norm u _ uu).2,
    (true_spatial_quarter_turn_is_perpendicular_and_has_the_exact_transverse_norm m _ mu).2,
    real_inner_comm m x,real_inner_comm u (originalPhysicalPlaneQuarterTurn m x)] at e
  linarith

theorem a_signed_quarter_turn_error_bound_gives_proper_mixed_real_and_complex_projected_coordinates
    (m u x y n:E3)(mu:‖m‖=1)(uu:‖u‖=1)(perp:inner ℝ m u=0)
    (est:‖y+originalPoleOrientationSign m n • originalPhysicalPlaneQuarterTurn m x‖≤|inner ℝ m x|+‖x‖/2):
    ‖x‖≤4*(|inner ℝ m x|+‖((inner ℝ u x:ℝ):ℂ)+I*((inner ℝ u y:ℝ):ℂ)‖):=by
  let h:=inner ℝ m x
  let b:=inner ℝ u x
  let c:=inner ℝ u (originalPhysicalPlaneQuarterTurn m x)
  let d:=inner ℝ u y
  let v:ℂ:=(b:ℂ)+I*(d:ℂ)
  have coord:=squared_physical_radius_is_the_sum_of_two_transverse_and_one_axial_component m u x mu uu perp
  have total:‖x‖≤|h|+|b|+|c|:=by
    change ‖x‖^2=h^2+b^2+c^2 at coord
    nlinarith only [coord,sq_abs h,sq_abs b,sq_abs c,abs_nonneg h,abs_nonneg b,abs_nonneg c,norm_nonneg x,
      mul_nonneg (abs_nonneg h) (abs_nonneg b),mul_nonneg (abs_nonneg h) (abs_nonneg c),mul_nonneg (abs_nonneg b) (abs_nonneg c)]
  have projection:= (abs_real_inner_le_norm u (y+originalPoleOrientationSign m n • originalPhysicalPlaneQuarterTurn m x)).trans (by simpa only [uu,one_mul] using est)
  rw [inner_add_right,real_inner_smul_right] at projection
  have cp:|c|≤|d|+(|h|+‖x‖/2):=by
    change |d+originalPoleOrientationSign m n*c|≤|h|+‖x‖/2 at projection
    have add:=abs_sub (d+originalPoleOrientationSign m n*c) d
    rw [add_sub_cancel_left] at add
    have sign:|originalPoleOrientationSign m n|=1:=by rw [originalPoleOrientationSign];split <;> simp
    rw [abs_mul,sign,one_mul] at add
    linarith
  have bb:|b|≤‖v‖:=by simpa [v] using v.abs_re_le_norm
  have dd:|d|≤‖v‖:=by simpa [v] using v.abs_im_le_norm
  change ‖x‖≤4*(|h|+‖v‖)
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.squared_physical_radius_is_the_sum_of_two_transverse_and_one_axial_component
#print axioms TwoAxisHelicoid.Paper.a_signed_quarter_turn_error_bound_gives_proper_mixed_real_and_complex_projected_coordinates
