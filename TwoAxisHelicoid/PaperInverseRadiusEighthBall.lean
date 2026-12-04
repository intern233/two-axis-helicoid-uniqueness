import TwoAxisHelicoid.PaperPhysicalPositionIntrinsicBound
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- An inverse physical radius curvature bound gives the fixed normalization
required on the whole ordinary intrinsic eighth-ball about its center. -/
theorem inverse_radius_bound_controls_physical_eighth_ball
    {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M] [PreconnectedSpace M] (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (X:M→E3) (lip:letI:=intrinsicSurfaceMetric g;LipschitzWith 1 X)
    (curv:M→ℝ) (kn:∀ q,0≤curv q) (K:ℝ) (bound:∀ q,‖X q‖*curv q≤K)
    (p:M) (np:X p≠0) (z:M) (near:riemannianEDistOf g p z≤ENNReal.ofReal (‖X p‖/8)) :
    curv z≤2*(K/‖X p‖) := by
  have dom:edist (X p) (X z)≤riemannianEDistOf g p z:=by
    let _:=intrinsicSurfaceMetric g
    simpa only [ENNReal.coe_one,one_mul,intrinsicSurfaceMetric_edist] using lip p z
  have dst:dist (X p) (X z)≤‖X p‖/8:=by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity:0≤‖X p‖/8)).mp
    rw [←edist_dist]
    exact dom.trans near
  have d:=norm_sub_norm_le (X p) (X z)
  rw [←dist_eq_norm] at d
  have scale:‖X p‖≤2*‖X z‖:=by linarith only [d,dst,norm_nonneg (X p)]
  rw [←mul_div_assoc,le_div_iff₀ (norm_pos_iff.mpr np)]
  linarith only [mul_le_mul_of_nonneg_right scale (kn z),bound z]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.inverse_radius_bound_controls_physical_eighth_ball
