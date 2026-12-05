import TwoAxisHelicoid.PaperTheQuadraticTangentPlaneErrorOnEntireOriginalGraphBallsPassesToTheSignedLimitAndForcesOrthogonalityToEveryDifferentiableSpatialParameter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

/-- The same locally uniform geodesic-plane limit inherits a genuine signed spatial normal.
Its value is the limit of the prescribed original normal on every sequence approaching the
given spatial point. Both the first order normal estimate and the quadratic tangent error
hold uniformly on each bounded spatial window. -/
theorem every_raw_pointed_geodesic_plane_with_strong_local_chord_arc_inherits_the_actual_prescribed_signed_geometric_unit_normal_of_its_entire_spatial_image
    (s:PaperSurface)(q:ℕ→s.carrier)(b:ℕ→ℝ)(bp:∀i,0<b i)(l:Ultrafilter ℕ)(N:s.carrier→E3)(nc:Continuous N)(unit:∀v,‖N v‖=1)
    (orth:∀w v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w) v)) (N w)=0)
    (F:ℂ→E3)(limit:TendstoLocallyUniformly (fun i=>s.pointedPhysicalExponential (q i) (b i)) F (l:Filter ℕ))
    (curv:∀R>0,∀ᶠ i in (l:Filter ℕ),∀w:s.carrier,‖b i • (coordinateToEuclidean (s.position w)-coordinateToEuclidean (s.position (q i)))‖<R →
      surfaceCurvatureScale (fun v=>b i • (s.position v-s.position (q i))) w≤2):
    let X:=coordinateToEuclidean ∘ s.position
    let Z:=fun i (v:s.carrier)=>b i • (X v-X (q i))
    (∀T>0,∃δ>0,∀ᶠ i in (l:Filter ℕ),∀w v:s.carrier,‖Z i w‖<T → ‖Z i v‖<T → dist (Z i v) (Z i w)<δ →
      HasShortPhysicalPath (Z i) w v (80*dist (Z i v) (Z i w))) →
    ∃ν:E3→E3,IsGeometricUnitNormalField (range F) ν ∧
      (∀x∈range F,∀w:ℕ→s.carrier,Tendsto (fun i=>Z i (w i)) (l:Filter ℕ) (𝓝 x) →
        Tendsto (N ∘ w) (l:Filter ℕ) (𝓝 (ν x))) ∧
      ∀T>0,∃δ>0,∀x∈range F,∀y∈range F,‖x‖<T → dist y x<δ →
        dist (ν y) (ν x)≤8*dist y x ∧ |inner ℝ (y-x) (ν x)|≤16*dist y x^2:=by
  intro X Z paths
  have graphs:=every_material_point_of_a_bounded_pointed_window_has_a_single_actual_tangent_graph_covering_the_entire_uniform_spatial_subball s q b bp N nc unit orth curv paths
  have tube:=the_whole_curvature_normalized_original_surface_has_uniform_reach_and_normal_chord_control_on_each_uniformly_single_sheeted_window s q b bp N unit graphs
  have quad:=entire_raw_tangent_graph_coverage_gives_quadratic_error_for_all_original_pointed_chords s q b bp N unit orth graphs
  have present:∀x∈range F,∃w:ℕ→s.carrier,Tendsto (fun i=>Z i (w i)) (l:Filter ℕ) (𝓝 x):=by
    rintro _ ⟨v,rfl⟩
    refine ⟨fun i=>framedExpMap s.physicalInducedMetric (q i) ((b i)⁻¹ • v),?_⟩
    exact limit.tendstoLocallyUniformlyOn.tendsto_at (s:=univ) (mem_univ v)
  obtain ⟨ν,cont,un,unique,bound⟩:=a_single_spatially_locally_lipschitz_signed_unit_field_describes_the_limits_of_all_material_samples_in_a_pointed_spatial_trace l Z N unit (range F) present (fun T tp=>by
    obtain ⟨δ,dp,prop⟩:=tube T tp
    exact ⟨δ,dp,prop.mono (fun _ h=>h.2)⟩)
  have estimates(T:ℝ)(tp:0<T):∃δ>0,∀x∈range F,∀y∈range F,‖x‖<T → dist y x<δ →
      dist (ν y) (ν x)≤8*dist y x ∧ |inner ℝ (y-x) (ν x)|≤16*dist y x^2:=by
    obtain ⟨r,rp,h⟩:=bound T tp
    obtain ⟨d,dp,ca⟩:=quad T tp
    refine ⟨min r d,lt_min rp dp,?_⟩
    intro x hx y hy small near
    refine ⟨h x hx y hy small (near.trans_le (min_le_left _ _)),?_⟩
    obtain ⟨w,xc⟩:=present x hx
    obtain ⟨v,yc⟩:=present y hy
    have nc':=unique x hx w xc
    have delta:=yc.dist xc
    apply le_of_tendsto_of_tendsto (((yc.sub xc).inner nc').abs) (tendsto_const_nhds.mul (delta.pow 2))
    filter_upwards [ca,xc.norm.eventually_lt_const small,delta.eventually_lt_const (near.trans_le (min_le_right _ _))] with i bd inside dist'
    exact bd (w i) (v i) inside dist'
  refine ⟨ν,all_differentiable_spatial_parameters_are_tangent_to_an_actual_unit_field_with_quadratic_normal_chord_error cont un ?_,unique,estimates⟩
  intro x hx
  obtain ⟨δ,dp,e⟩:=estimates (‖x‖+1) (by positivity)
  exact ⟨δ,dp,fun y hy near=>(e x hx y hy (by linarith) near).2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_raw_pointed_geodesic_plane_with_strong_local_chord_arc_inherits_the_actual_prescribed_signed_geometric_unit_normal_of_its_entire_spatial_image
