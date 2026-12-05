import TwoAxisHelicoid.PaperEveryTrueIntrinsicBallOutsideTheFixedPhysicalGenusCoreHasInjectiveExponentialCoordinatesAndControlledCurvatureWheneverItsTotalCurvatureIsBounded
import TwoAxisHelicoid.CM2Lemma215BumpCore
import TwoAxisHelicoid.ExponentialPolarArea
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle MeasureTheory
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The extrinsic distance to the fixed genus core is the only exterior hypothesis needed.
A quadratic upper bound on one actual intrinsic area gives a pointwise curvature bound throughout
the concentric quarter ball, without any curvature control on neighboring material. -/
theorem the_area_of_one_remote_true_intrinsic_ball_controls_the_largest_normalized_curvature_on_its_concentric_quarter_ball
    (s:PaperSurface):∃B>0,∀M:ℝ,0≤M→∃C:ℝ,∀p:s.carrier,∀r>0,
      B+6*r≤‖coordinateToEuclidean (s.position p)‖ →
      s.physicalRiemannianArea.real {v|riemannianEDistOf s.physicalInducedMetric p v<ENNReal.ofReal (4*r)}≤M*(4*r)^2 →
      ∀q:s.carrier,riemannianEDistOf s.physicalInducedMetric p q<ENNReal.ofReal r →
        (r*surfaceCurvatureScale s.position q)^2≤C:=by
  obtain ⟨B,bp,normal⟩:=every_original_ball_up_to_the_ambient_distance_from_the_fixed_genus_core_is_a_normal_intrinsic_ball s
  obtain ⟨D,_,localCurv⟩:=bounded_total_curvature_on_a_remote_original_intrinsic_ball_controls_the_scale_invariant_curvature_on_its_concentric_half_ball s
  refine ⟨max B D,bp.trans_le (le_max_left _ _),?_⟩
  intro M nonneg
  obtain ⟨C,estimate⟩:=localCurv (32*M) (by positivity)
  refine ⟨C,?_⟩
  intro p r rp far area
  let g:=s.physicalInducedMetric
  let μ:=s.physicalRiemannianArea
  let V:=fun k:ℝ=>{v|riemannianEDistOf g p v<ENNReal.ofReal k}
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _:=s.physical_sigmaCompactSpace
  let _ :MeasurableSpace s.carrier:=borel s.carrier
  let _ :BorelSpace s.carrier:=⟨rfl⟩
  have np:=minimal_nonpos_curv_sectional g s.smooth (fun _ _ _=>rfl) s.regular_charts s.minimal
  have coordinate:IsNormalIntrinsicBall g p (6*r):=normal p (6*r) (by positivity) (by linarith only [far,le_max_left B D])
  have domain(k:ℝ)(kp:0<k)(z:ℂ)(inB:z∈ball (0:ℂ) k):normalFrame g p z∈expDomain g p:=
    framed_exp_domain_of_compact_distance_ball g p (all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s p kp.le) inB
  have areaEq:=cm2_exponential_set_area_eq g p (by positivity:0<6*r) (domain _ (by positivity)) np coordinate.injective measurableSet_ball (ball_subset_ball (by linarith : 4*r≤6*r))
  rw [cm2_normal_ball_image_eq g p (by positivity) (by linarith) coordinate,setIntegral_const,smul_eq_mul,mul_one] at areaEq
  change μ.real (V (4*r))=_ at areaEq
  have pot:=exponential_disk_potential_eq_mass g p (by positivity:0<2*r) (domain _ (by positivity)) np (coordinate.injective.mono (ball_subset_ball (by linarith)))
  rw [cm2_normal_ball_image_eq g p (by positivity) (by linarith) coordinate] at pot
  let K:=∫q in V (2*r), -2*surfaceGaussianCurvature g q ∂μ
  change exponentialDiskPotential g p (2*r)=K at pot
  have polar:=exponential_disk_area_curvature_bound g p (by positivity:0<6*r) (by linarith : 4*r<6*r) rp.le (by linarith:2*r≤4*r) (domain _ (by positivity)) np
  rw [show 4*r-2*r=2*r by ring,pot,←areaEq] at polar
  change μ.real (V (4*r))≤M*(4*r)^2 at area
  have mass:K≤32*M:=by
    apply le_of_mul_le_mul_left (a:=r^2) _ (sq_pos_of_pos rp)
    calc
      _ ≤ 2*(μ.real (V (4*r))-Real.pi*(4*r)^2):=polar
      _ ≤ 2*(M*(4*r)^2):=by linarith only [area,mul_nonneg Real.pi_pos.le (sq_nonneg (4*r))]
      _ = r^2*(32*M):=by ring
  exact estimate p r rp (by linarith only [far,le_max_right B D,rp]) mass
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_area_of_one_remote_true_intrinsic_ball_controls_the_largest_normalized_curvature_on_its_concentric_quarter_ball
