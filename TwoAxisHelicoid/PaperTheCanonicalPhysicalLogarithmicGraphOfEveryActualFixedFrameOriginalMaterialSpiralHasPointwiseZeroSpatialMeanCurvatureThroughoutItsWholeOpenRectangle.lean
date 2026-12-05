import TwoAxisHelicoid.PaperOnEveryActualFiniteFixedFrameOriginalMaterialSpiralTheCanonicalHeightIsAnalyticLogMinimalAndTheSingleNormalizedDominantHorizontalCoordinateHasItsTrueHolomorphicGaussMapAndExactDifferential
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology
open scoped Topology RealInnerProductSpace ContDiff

theorem a_cartesian_minimal_height_pulled_back_by_the_complex_exponential_has_zero_actual_graph_mean_curvature
    {h u:ℂ→ℝ}{z:ℂ}(equal:h=ᶠ[𝓝 z] u ∘ exp)(au:AnalyticAt ℝ u (exp z))
    (minimal:MinimalGraphEquation u (exp z)):coordinateMeanCurvature (logarithmicGraph h) z=0:=by
  have ae:AnalyticAt ℝ exp z:=analyticAt_cexp.restrictScalars
  have graph:(euclideanGraph u ∘ exp)=ᶠ[𝓝 z] logarithmicGraph h:=by
    filter_upwards [equal] with w hw
    change ![(exp w).re,(exp w).im,u (exp w)]=![(exp w).re,(exp w).im,h w]
    rw [hw];rfl
  exact ((coordinateMeanCurvature_congr graph).symm.trans (minimal_surface_reparametrization
    (euclideanGraph_contDiffAt au.contDiffAt) ae.contDiffAt ((euclideanGraph_zero_mean_curvature_iff au.contDiffAt).mpr minimal)))

theorem the_canonical_logarithmic_height_of_a_true_fixed_frame_original_material_rectangle_has_zero_actual_spatial_mean_curvature_at_each_interior_parameter
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a R B ε:ℝ}(ap:0<a)(rp:1≤R)(bp:0≤B)(ep:0≤ε)(small:ε≤1/8)
    {m:E3}(unit:‖m‖=1)(F:C(Icc (1:ℝ) R × Icc (0:ℝ) B,s.carrier))
    (project:∀(r:Icc (1:ℝ) R)(t:Icc (0:ℝ) B),
      concentrationPlaneProjection unit (a • coordinateToEuclidean (s.position (F (r,t))))=r.val • orientationRay (t.val:OrientationCircle))
    (tilt:∀(r:Icc (1:ℝ) R)(t:Icc (0:ℝ) B),let n:=N (coordinateToEuclidean (s.position (F (r,t))));‖n-m‖≤2*ε ∨ ‖n+m‖≤2*ε):
    ∀z∈originalFixedFrameLogDomain R B,coordinateMeanCurvature (logarithmicGraph (originalFixedFrameLogHeight s F a m)) z=0:=by
  let Ω:=originalFixedFrameLogDomain R B
  have op:=(originalFixedFrameLogDomain_open_convex R B).1
  obtain ⟨f,cont,record⟩:=originalFixedFrameLogHeight_is_the_height_of_a_continuous_actual_material_lift s rp bp unit F project
  let X:=fun q:s.carrier=>coordinateToEuclidean (s.position q)
  let h₁:=fun w=>inner ℝ (a • X (f w)) m
  have hh:EqOn (originalFixedFrameLogHeight s F a m) h₁ Ω:=by intro z hz;obtain ⟨_,_,_,val⟩:=record z hz;exact val
  have pr(z:ℂ)(hz:z∈Ω):concentrationPlaneProjection unit (a • X (f z))=exp z:=by obtain ⟨_,_,val,_⟩:=record z hz;exact val
  have pole (z:ℂ)(hz:z∈Ω):‖N (X (f z))-m‖≤2*ε ∨ ‖N (X (f z))+m‖≤2*ε:=by
    obtain ⟨closed,eq,_,_⟩:=record z hz
    rw [eq];exact tilt _ _
  intro z hz
  obtain ⟨u,law,geom,_⟩:=every_true_continuous_material_logarithmic_section_of_the_original_dilated_surface_has_actual_cartesian_minimal_graph_germs_with_uniform_slope_and_true_normal_recovery
    s normal ap unit op cont pr (by positivity:0≤2*ε) (by linarith) pole z hz
  have both:originalFixedFrameLogHeight s F a m=ᶠ[𝓝 z] u ∘ exp:=(hh.eventuallyEq_of_mem (op.mem_nhds hz)).trans law
  have atz:=geom.self_of_nhds
  exact a_cartesian_minimal_height_pulled_back_by_the_complex_exponential_has_zero_actual_graph_mean_curvature both atz.1 atz.2.1
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_cartesian_minimal_height_pulled_back_by_the_complex_exponential_has_zero_actual_graph_mean_curvature
#print axioms TwoAxisHelicoid.Paper.the_canonical_logarithmic_height_of_a_true_fixed_frame_original_material_rectangle_has_zero_actual_spatial_mean_curvature_at_each_interior_parameter
