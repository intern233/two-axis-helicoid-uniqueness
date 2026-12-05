import TwoAxisHelicoid.PaperEveryAffineHeightOfAnActualNormalizedFiniteGaussDiskHasTheQuadraticGaussPolynomialAsItsHolomorphicDerivative
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff

theorem a_bounded_normalized_finite_gauss_disk_above_any_affine_plane_has_center_curvature_at_most_a_universal_constant_times_its_actual_height_over_the_squared_radius
    (n:E3)(unit:‖n‖=1)(c:ℝ){X:ℂ→Fin 3→ℝ}{g:ℂ→ℂ}{R:ℝ}(rp:0<R)
    (an:AnalyticOnNhd ℂ g (ball 0 R))(bound:∀z∈ball 0 R,‖g z‖≤6)
    (law:∀z∈ball 0 R,HasFDerivAt X (nullRealDerivative (finiteGaussTriple (g z) 1)) z)
    (above:∀z∈ball 0 R,0< inner ℝ n (coordinateToEuclidean (X z))+c):
    chartCurvatureScale X 0*R^2≤3072*(inner ℝ n (coordinateToEuclidean (X 0))+c):=by
  obtain ⟨F,af,eq⟩:=the_actual_affine_height_of_a_normalized_minimal_gauss_disk_has_a_holomorphic_potential_with_derivative_the_unit_height_polynomial n c an law
  let h:=inner ℝ n (coordinateToEuclidean (X 0))+c
  have z0:(0:ℂ)∈ball 0 R:=mem_ball_self rp
  have hp:0<h:=above 0 z0
  have pos(z:ℂ)(hz:z∈ball 0 R):0<(F z).re:=(eq z hz).1 ▸ above z hz
  have hh:(F 0).re=h:=(eq 0 z0).1
  have estimate:=positive_real_part_second_derivative rp af pos
  have first:=positive_real_part_disk_derivative rp af (pos 0 z0) (fun z hz=>(pos z hz).le)
  rw [hh] at first estimate
  have deq:deriv F=ᶠ[𝓝 (0:ℂ)] (fun z=>affineGaussPolynomial n (g z)):=by
    filter_upwards [isOpen_ball.mem_nhds z0] with z hz
    exact (eq z hz).2
  have dg:HasDerivAt g (deriv g 0) 0:=(an 0 z0).differentiableAt.hasDerivAt
  have dd:HasDerivAt (fun z=>affineGaussPolynomial n (g z)) (affineGaussSlope n (g 0)*deriv g 0) 0:=by
    convert! ((((dg.pow 2).const_mul (affineGaussLeading n)).add (dg.const_mul (n 2:ℂ))).add_const (affineGaussConstant n)) using 1
    unfold affineGaussSlope
    ring
  rw [deq.deriv_eq,dd.deriv,norm_mul] at estimate
  rw [(eq 0 z0).2] at first
  have cur:chartCurvatureScale X 0≤4*‖deriv g 0‖:=by
    rw [local_actual_finite_gauss_curvature isOpen_ball an law z0]
    exact div_le_self (by positivity) (by nlinarith [normSq_nonneg (g 0)])
  change chartCurvatureScale X 0*R^2≤3072*h
  have smallR:0<R^2:=sq_pos_of_pos rp
  by_cases tiny:‖affineGaussPolynomial n (g 0)‖≤1/16
  · have lower:=the_derivative_of_the_unit_affine_height_polynomial_in_a_finite_gauss_coordinate_has_norm_at_least_one_half_near_every_small_value n unit (g 0) tiny
    have use:‖deriv g 0‖/2≤96*h/R^2:=by
      linarith only [estimate,mul_le_mul_of_nonneg_right lower (norm_nonneg (deriv g 0))]
    have use':=(le_div_iff₀ smallR).mp use
    nlinarith only [use',mul_le_mul_of_nonneg_right cur smallR.le,hp]
  · have big:=lt_of_not_ge tiny
    have high:=(le_div_iff₀ rp).mp first
    have gr:‖deriv g 0‖≤12/R:=Complex.norm_deriv_le_div_of_mapsTo_ball an.differentiableOn
      (fun w hw=>mem_closedBall.mpr (by rw [dist_eq_norm];exact (norm_sub_le _ _).trans (by linarith only [bound w hw,bound 0 z0]))) rp
    have up:=(le_div_iff₀ rp).mp gr
    have hi:=mul_le_mul_of_nonneg_right cur smallR.le
    nlinarith only [hi,mul_le_mul_of_nonneg_right up rp.le,mul_lt_mul_of_pos_right big rp,high]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_bounded_normalized_finite_gauss_disk_above_any_affine_plane_has_center_curvature_at_most_a_universal_constant_times_its_actual_height_over_the_squared_radius
