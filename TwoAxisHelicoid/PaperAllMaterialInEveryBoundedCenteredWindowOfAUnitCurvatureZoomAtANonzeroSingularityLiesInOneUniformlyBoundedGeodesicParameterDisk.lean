import TwoAxisHelicoid.PaperEveryShortMaterialPathLiftsToTheGlobalGeodesicPlaneWithEndpointDisplacementAtMostItsActualPhysicalSpeed
import TwoAxisHelicoid.PaperEveryMaterialSheetInAnArbitraryFixedBlowupWindowHasUniformShortPaths
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

/-- All original material in every fixed bounded zoom window admits uniformly bounded
geodesic-plane parameters. The conclusion includes material chosen separately at each index. -/
theorem all_material_in_each_bounded_window_of_a_raw_pointed_unit_curvature_zoom_at_a_nonzero_spatial_singularity_has_bounded_geodesic_parameters
    (s:PaperSurface)(a b:ℕ→ℝ)(ap:∀i,0<a i)(bp:∀i,0<b i)(shr:Tendsto a atTop (𝓝 0))
    (zoom:Tendsto (fun i=>b i/a i) atTop atTop)(q:ℕ→s.carrier){z:E3}(nz:z≠0)
    (hit:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (q i))) atTop (𝓝 z))
    (unit:∀i,surfaceCurvatureScale (fun v=>b i • (s.position v-s.position (q i))) (q i)=1)
    (curv:∀R>0,∀ᶠ i in atTop,∀w:s.carrier,‖b i • (coordinateToEuclidean (s.position w)-coordinateToEuclidean (s.position (q i)))‖<R→
      surfaceCurvatureScale (fun v=>b i • (s.position v-s.position (q i))) w≤2):
    ∀T>0,∃C>0,∀ᶠ i in atTop,∀w:s.carrier,‖b i • (coordinateToEuclidean (s.position w)-coordinateToEuclidean (s.position (q i)))‖<T →
      ∃v∈closedBall (0:ℂ) C,framedExpMap s.physicalInducedMetric (q i) ((b i)⁻¹ • v)=w:=by
  let X:=coordinateToEuclidean ∘ s.position
  let W:=fun i (w:s.carrier)=>b i • X w
  intro T tp
  obtain ⟨C,J,cp,jp,all⟩:=all_original_samples_in_any_fixed_normalized_curvature_window_have_uniform_short_paths T tp
  obtain ⟨B,_,get⟩:=all s
  have sm:Tendsto (fun i=>a i*B+J/(b i/a i)) atTop (𝓝 0):=by
    simpa only [zero_mul,add_zero] using (shr.mul_const B).add (tendsto_const_nhds.div_atTop zoom)
  have free:∀ᶠ i in atTop,b i*B+J≤‖W i (q i)‖:=by
    filter_upwards [sm.eventually_lt hit.norm (norm_pos_iff.mpr nz)] with i room
    change a i*B+J/(b i/a i)<‖a i • X (q i)‖ at room
    rw [norm_smul,Real.norm_of_nonneg (ap i).le] at room
    have eq:J/(b i/a i)=a i*(J/b i):=by field_simp [(ap i).ne',(bp i).ne']
    rw [eq,←mul_add,mul_lt_mul_iff_right₀ (ap i)] at room
    change b i*B+J≤‖b i • X (q i)‖
    rw [norm_smul,Real.norm_of_nonneg (bp i).le]
    have m:=mul_le_mul_of_nonneg_left room.le (bp i).le
    simpa only [mul_add,mul_div_cancel₀ _ (bp i).ne'] using m
  have cur(i:ℕ)(w:s.carrier):surfaceCurvatureScale (fun v=>b i • s.position v) w=
      surfaceCurvatureScale (fun v=>b i • (s.position v-s.position (q i))) w:=by
    rw [positive_surface_dilation_curvature s.regular_charts s.minimal (bp i) (s.position (q i))]
    simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal (bp i) 0 w
  have d(i:ℕ)(v:s.carrier):dist (W i v) (W i (q i))=‖b i • (X v-X (q i))‖:=by rw [dist_eq_norm,smul_sub]
  refine ⟨C,cp,?_⟩
  filter_upwards [free,curv (C+2) (by positivity)] with i far ct w near
  have uq:1 ≤ surfaceCurvatureScale (fun v=>b i • s.position v) (q i):=(cur i (q i)).trans (unit i) |>.ge
  have cap(v:s.carrier)(path:HasShortPhysicalPath (W i) (q i) v (C+1)):surfaceCurvatureScale (fun w=>b i • s.position w) v≤2:=by
    have h:=path.dist_le
    rw [d] at h
    exact (cur i v).trans_le (ct v (h.trans_lt (by linarith)))
  have h:=get (b i) (bp i) (q i) far uq cap w ((d i w).symm ▸ near)
  have scale(k m:s.carrier):dist (X k) (X m)=(b i)⁻¹*dist (W i k) (W i m):=by
    simp only [W,dist_smul₀,Real.norm_of_nonneg (bp i).le,←mul_assoc,inv_mul_cancel₀ (bp i).ne',one_mul]
  have short:HasShortPhysicalPath X (q i) w (C/b i):=by
    simpa only [div_eq_inv_mul] using h.1.of_dist_scale (inv_pos.mpr (bp i)) scale
  have origin:framedExpMap s.physicalInducedMetric (q i) 0=q i:=by simp only [framedExpMap_apply,map_zero,expMap_zero]
  obtain ⟨v,ev,travel⟩:=every_short_physical_material_path_has_a_geodesic_plane_lift_with_endpoint_displacement_bounded_by_its_actual_speed s (q i) 0 w (origin.symm ▸ short)
  refine ⟨b i • v,mem_closedBall_zero_iff.mpr ?_,?_⟩
  · rw [dist_zero_right] at travel
    rw [norm_smul,Real.norm_of_nonneg (bp i).le,mul_comm]
    exact (le_div_iff₀ (bp i)).mp travel
  · rwa [smul_smul,inv_mul_cancel₀ (bp i).ne',one_smul]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_material_in_each_bounded_window_of_a_raw_pointed_unit_curvature_zoom_at_a_nonzero_spatial_singularity_has_bounded_geodesic_parameters
