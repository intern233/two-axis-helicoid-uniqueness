import TwoAxisHelicoid.PaperAllFarIntrinsicBallsOfUpToTheDistanceFromTheGenusCoreLieInsideSingleTrueMaterialPlanarPatches
import TwoAxisHelicoid.PaperSingleTangentGraphInducedArea
import TwoAxisHelicoid.MinimalNonpositiveCurvatureAssembly
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle MeasureTheory
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Every intrinsic ball whose radius fits between its center and the fixed physical genus core
has globally injective normal coordinates, with distance equal to tangent-vector length. -/
theorem every_original_ball_up_to_the_ambient_distance_from_the_fixed_genus_core_is_a_normal_intrinsic_ball
    (s:PaperSurface):∃B>0,∀p:s.carrier,∀r>0,B+r≤‖coordinateToEuclidean (s.position p)‖→
      IsNormalIntrinsicBall s.physicalInducedMetric p r:=by
  let g:=s.physicalInducedMetric
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _:=s.physical_sigmaCompactSpace
  obtain ⟨B,bp,all⟩:=every_original_intrinsic_ball_smaller_than_the_physical_distance_from_the_genus_core_lies_in_its_own_planar_material_component s
  refine ⟨B,bp,?_⟩
  intro p r rp far
  obtain ⟨op,⟨E⟩,inside⟩:=all p r rp far
  let _:=E.toHomotopyEquiv.simplyConnectedSpace
  have compact(t:ℝ):IsCompact {q|riemannianEDistOf g p q≤ENNReal.ofReal t}:=by
    by_cases nonneg:0≤t
    · exact all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s p nonneg
    · simpa only [ENNReal.ofReal_of_nonpos (le_of_not_ge nonneg),ENNReal.ofReal_zero] using all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s p (le_refl (0:ℝ))
  exact normal_intrinsic_ball_of_simply_connected_subset g p compact
    (minimal_nonpos_curv_sectional g s.smooth (fun _ _ _=>rfl) s.regular_charts s.minimal) op inside

/-- On every remote original ball a fixed bound for total curvature on the double ball controls
the pointwise curvature throughout the inner ball, uniformly across choices of the material center. -/
theorem bounded_total_curvature_on_a_remote_original_intrinsic_ball_controls_the_scale_invariant_curvature_on_its_concentric_half_ball
    (s:PaperSurface):∃B>0,∀M:ℝ,0≤M→∃C:ℝ,∀p:s.carrier,∀r>0,
      B+2*r≤‖coordinateToEuclidean (s.position p)‖ →
      (∫q in {v|riemannianEDistOf s.physicalInducedMetric p v<ENNReal.ofReal (2*r)},
        -2*surfaceGaussianCurvature s.physicalInducedMetric q ∂s.physicalRiemannianArea)≤M →
      ∀q:s.carrier,riemannianEDistOf s.physicalInducedMetric p q<ENNReal.ofReal r →
        (r*surfaceCurvatureScale s.position q)^2≤C:=by
  obtain ⟨B,bp,normal⟩:=every_original_ball_up_to_the_ambient_distance_from_the_fixed_genus_core_is_a_normal_intrinsic_ball s
  refine ⟨B,bp,?_⟩
  intro M nonneg
  refine ⟨lemma110AssemblyCorollaryConstant 3072 M,?_⟩
  intro p r rp far mass q near
  let X:=coordinateToEuclidean ∘ s.position
  let g:=s.physicalInducedMetric
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _:=s.physical_sigmaCompactSpace
  have localNormal(w:s.carrier)(h:riemannianEDistOf g p w<ENNReal.ofReal r):IsNormalIntrinsicBall g w r:=by
    have distance:dist (X p) (X w)≤r:=ambient_distance_le_marked_intrinsic_radius g s.smooth (fun _ _ _=>rfl) rp.le h.le
    have lower:‖X p‖≤dist (X p) (X w)+‖X w‖:=by simpa only [dist_zero_right] using dist_triangle (X p) (X w) 0
    apply normal w r rp
    change B+r≤‖X w‖
    change B+2*r≤‖X p‖ at far
    linarith only [far,distance,lower]
  have bound:=minimal_nonpos_curv_corollary_one_eighteen g s.smooth (fun _ _ _=>rfl) s.closedEmbedding.injective
    s.regular_charts s.minimal nonneg p rp (all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s p (by positivity:0≤4*r)) localNormal mass q near
  rw [le_div_iff₀ (sq_pos_of_pos rp)] at bound
  simpa only [mul_pow,mul_comm r] using bound
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_ball_up_to_the_ambient_distance_from_the_fixed_genus_core_is_a_normal_intrinsic_ball
#print axioms TwoAxisHelicoid.Paper.bounded_total_curvature_on_a_remote_original_intrinsic_ball_controls_the_scale_invariant_curvature_on_its_concentric_half_ball
