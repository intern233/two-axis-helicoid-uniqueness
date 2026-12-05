import TwoAxisHelicoid.PaperNormalizedIntrinsicPath
import TwoAxisHelicoid.PaperThePhysicalExponentialParametrizationsOfCurvatureNormalizedOriginalSurfacesHaveUniformLipschitzBoundsOnEveryCurvatureControlledSpatialWindow
import TwoAxisHelicoid.PaperAnySmallComplexDifferentialRelativeToPhysicalConformalSpeedHasSmallOscillationOnEveryShortContinuousMaterialPath
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Lift a genuine continuous material path to the geodesic covering plane from any prescribed
lift of its initial point. Its Euclidean endpoint displacement is at most its physical speed
budget, even when the physical path has no differentiability. -/
theorem every_short_physical_material_path_has_a_geodesic_plane_lift_with_endpoint_displacement_bounded_by_its_actual_speed
    (s:PaperSurface)(p:s.carrier)(u:ℂ)(w:s.carrier){L:ℝ}
    (short:HasShortPhysicalPath (coordinateToEuclidean ∘ s.position) (framedExpMap s.physicalInducedMetric p u) w L):
    ∃v:ℂ,framedExpMap s.physicalInducedMetric p v=w ∧ dist v u≤L:=by
  let g:=s.physicalInducedMetric
  let X:=coordinateToEuclidean ∘ s.position
  let E:=framedExpMap g p
  let H:=X ∘ E
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _:=s.physical_sigmaCompactSpace
  have compact(R:ℝ):IsCompact {x|riemannianEDistOf g p x≤ENNReal.ofReal R}:=by
    by_cases non:0≤R
    · exact all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s p non
    · simpa only [ENNReal.ofReal_of_nonpos (le_of_not_ge non),ENNReal.ofReal_zero] using all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s p (le_refl (0:ℝ))
  have np:=minimal_nonpos_curv_sectional g s.smooth (fun _ _ _=>rfl) s.regular_charts s.minimal
  have cov:=normal_intrinsic_ball_exp_isCoveringMap g p compact np
  have domain(z:ℂ):normalFrame g p z∈expDomain g p:=framed_exp_domain_of_compact_distance_ball g p (compact (‖z‖+1)) (mem_ball_zero_iff.mpr (by linarith))
  have localBound(z:ℂ){C:ℝ}(hc:1<C):∀ᶠ v in 𝓝 z,‖v-z‖≤C*dist (H v) (H z):=by
    have sm:ContDiffAt ℝ ∞ (s.position ∘ E) z:=(s.smooth.contMDiffAt.comp z (contMDiffAt_framedExpMap g p (domain z))).contDiffAt
    let A:=coordinateToEuclidean.comp (fderiv ℝ (s.position ∘ E) z)
    have d:HasFDerivAt H A z:=coordinateToEuclidean.hasFDerivAt.comp z (sm.differentiableAt (by simp)).hasFDerivAt
    have speed(v:ℂ):‖v‖≤‖A v‖:=finite_exponential_immersion_speed_lower g s.smooth (fun _ _ _=>rfl) p
      (R:=‖z‖+1) (by positivity) (fun v _=>domain v) np (mem_ball_zero_iff.mpr (by linarith)) v
    have cp:0<C:=zero_lt_one.trans hc
    let e:ℝ:=(C-1)/C
    have ep:0<e:=div_pos (sub_pos.mpr hc) cp
    have ce:C*e=C-1:=by dsimp only [e];field_simp
    filter_upwards [d.isLittleO.bound ep] with v err
    change ‖H v-H z-A (v-z)‖≤e*‖v-z‖ at err
    have tri:=norm_le_norm_add_norm_sub (H v-H z) (A (v-z))
    have low:‖v-z‖≤‖H v-H z‖+e*‖v-z‖:=(speed _).trans (tri.trans (add_le_add_right err _))
    have mul:=mul_le_mul_of_nonneg_left low cp.le
    rw [mul_add,←mul_assoc,ce,sub_mul,one_mul] at mul
    rw [dist_eq_norm];linarith only [mul]
  obtain ⟨γ,K,cap,lip⟩:=short
  let η:=cov.liftPath γ u γ.source
  have h0:η 0=u:=cov.liftPath_zero _ _ _
  have lifts:E ∘ η=γ:=cov.liftPath_lifts _ _ _
  have eq1:E (η 1)=w:=(congrFun lifts 1).trans γ.target
  have hlip:LipschitzWith K (H ∘ η):=by
    change LipschitzWith K (X ∘ (E ∘ η))
    rw [lifts];exact lip
  have bounds(C:ℝ)(hc:1<C):dist (η 1) u≤C*(K:ℝ):=by
    have bound:=complex_observable_oscillation_along_a_material_path_of_bounded_physical_speed H id η
      (zero_lt_one.trans hc).le η.continuous hlip (fun t=>localBound (η t) hc)
    simpa only [id_eq,h0,dist_eq_norm] using bound
  have cv:Tendsto (fun C:ℝ=>C*(K:ℝ)) (𝓝[>] (1:ℝ)) (𝓝 (K:ℝ)):=by
    have hi:Tendsto (fun C:ℝ=>C) (𝓝[>] (1:ℝ)) (𝓝 (1:ℝ)):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [one_mul] using hi.mul_const (K:ℝ)
  refine ⟨η 1,eq1,(le_of_tendsto_of_tendsto tendsto_const_nhds cv ?_).trans cap⟩
  filter_upwards [self_mem_nhdsWithin] with C hc
  exact bounds C hc

/-- Within any sufficiently large genuine normal ball, no short physical path between two
prescribed exponential coordinates can shorten their Euclidean parameter distance. -/
theorem a_short_material_path_between_two_points_of_one_normal_ball_bounds_the_distance_of_their_prescribed_geodesic_parameters
    (s:PaperSurface)(p:s.carrier){R L:ℝ}(normal:IsNormalIntrinsicBall s.physicalInducedMetric p R)
    {u v:ℂ}(room:‖u‖+L<R)(inside:v∈ball (0:ℂ) R)
    (short:HasShortPhysicalPath (coordinateToEuclidean ∘ s.position)
      (framedExpMap s.physicalInducedMetric p u) (framedExpMap s.physicalInducedMetric p v) L):
    dist v u≤L:=by
  obtain ⟨w,eq,travel⟩:=every_short_physical_material_path_has_a_geodesic_plane_lift_with_endpoint_displacement_bounded_by_its_actual_speed s p u _ short
  have far:‖w‖≤dist w u+‖u‖:=by simpa only [dist_zero_right] using dist_triangle w u 0
  have within:w∈ball (0:ℂ) R:=mem_ball_zero_iff.mpr (by linarith only [room,travel,far])
  exact normal.injective within inside eq ▸ travel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_short_physical_material_path_has_a_geodesic_plane_lift_with_endpoint_displacement_bounded_by_its_actual_speed
#print axioms TwoAxisHelicoid.Paper.a_short_material_path_between_two_points_of_one_normal_ball_bounds_the_distance_of_their_prescribed_geodesic_parameters
