import TwoAxisHelicoid.PaperFailureOfWeakChordArcAtOneUniversalFractionOfAPhysicalRadiusForcesActualOriginalCurvatureGreaterThanTwoOverThatRadiusInsideItsDoubleIntrinsicBall
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian

/-- For every material point of a spatially confined path, at least one
endpoint is distant. The entire path lies in the same component at every
intermediate spatial radius, irrespective of its parametrization. -/
theorem every_point_of_a_spatially_confined_material_arc_with_distant_intrinsic_endpoints_fails_weak_chord_arc_on_the_entire_intermediate_radius_interval
    (s:PaperSurface){a δ e:ℝ}(ap:0<a){p z:s.carrier}(γ:Path p z){w:E3}
    (spatial:∀t:unitInterval,(a • coordinateToEuclidean (s.position (γ t)))∈ball w e)
    {R:ℝ}(rp:0<R)(window:2*e≤δ*R)
    (far:R≤a*(riemannianEDistOf s.physicalInducedMetric p z).toReal):
    ∀t:unitInterval,¬OriginalWeakChordArcAt s a δ (γ t) R := by
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let g:=s.physicalInducedMetric
  let _:=intrinsicSurfaceMetric g
  have ed(x q:s.carrier):riemannianEDistOf g x q=ENNReal.ofReal (dist x q):=by rw [←intrinsicSurfaceMetric_edist,edist_dist]
  have length:R≤a*dist p z:=by
    change R≤a*(riemannianEDistOf g p z).toReal at far
    simpa only [ed,ENNReal.toReal_ofReal dist_nonneg] using far
  let X:=fun q:s.carrier=>a • coordinateToEuclidean (s.position q)
  intro t good
  have inc:range γ⊆X ⁻¹' ball (X (γ t)) (δ*R):=by
    rintro _ ⟨u,rfl⟩
    have tri:=dist_triangle (X (γ u)) w (X (γ t))
    rw [dist_comm w] at tri
    exact mem_ball.mpr (by linarith only [tri,mem_ball.mp (spatial t),mem_ball.mp (spatial u),window])
  have component:range γ⊆connectedComponentIn (X ⁻¹' ball (X (γ t)) (δ*R)) (γ t):=
    (isConnected_range γ.continuous).isPreconnected.subset_connectedComponentIn (mem_range_self t) inc
  have short(q:s.carrier)(qj:q∈range γ):a*dist (γ t) q<R/2:=by
    have bd:=good q (component qj)
    rw [ed,ENNReal.ofReal_lt_ofReal_iff (div_pos (half_pos rp) ap),lt_div_iff₀ ap] at bd
    rwa [mul_comm] at bd
  have h₀:=short p ⟨0,γ.source⟩
  have h₁:=short z ⟨1,γ.target⟩
  rw [dist_comm] at h₀
  linarith only [length,h₀,h₁,mul_le_mul_of_nonneg_left (dist_triangle p (γ t) z) ap.le]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_point_of_a_spatially_confined_material_arc_with_distant_intrinsic_endpoints_fails_weak_chord_arc_on_the_entire_intermediate_radius_interval
