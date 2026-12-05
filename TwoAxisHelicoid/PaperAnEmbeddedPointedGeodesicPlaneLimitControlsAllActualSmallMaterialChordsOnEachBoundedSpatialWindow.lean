import TwoAxisHelicoid.PaperAllMaterialInEveryBoundedCenteredWindowOfAUnitCurvatureZoomAtANonzeroSingularityLiesInOneUniformlyBoundedGeodesicParameterDisk
import TwoAxisHelicoid.PaperUniformConvergenceToAnInjectiveLimitOnACompactWindowSeparatesAllDistantParameterPairs
import TwoAxisHelicoid.PaperOriginalLipschitzMaterialDisksLiftIntoTheTrueRescaledNormalCoordinatesWithTheSameLipschitzConstantAndPrescribedCenter
import TwoAxisHelicoid.PaperScaledOriginalIntrinsicCurvatureControlTrapsTheWholeConnectedSubball
import TwoAxisHelicoid.PaperTrueOriginalUnitNormalAndShortPhysicalPathsTransportThroughTheActualCenteredDiskFrames
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle
open scoped Topology Manifold ContDiff RealInnerProductSpace ENNReal TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A single embedded geodesic-plane limit controls close chords of every material pair in a
bounded spatial window. The conclusion supplies a path on the original surface with physical
speed at most eighty times the physical chord. -/
theorem every_small_spatial_chord_on_the_actual_original_material_has_a_uniform_short_material_path_when_the_entire_pointed_limit_is_embedded
    (s:PaperSurface)(q:ℕ→s.carrier)(b:ℕ→ℝ)(bp:∀i,0<b i){l:Filter ℕ}(F:ℂ→E3)
    (cf:Continuous F)(inj:Injective F)(lim:TendstoLocallyUniformly (fun i=>s.pointedPhysicalExponential (q i) (b i)) F l)
    (curv:∀R>0,∀ᶠ i in l,∀w:s.carrier,‖b i • (coordinateToEuclidean (s.position w)-coordinateToEuclidean (s.position (q i)))‖<R →
      surfaceCurvatureScale (fun v=>b i • (s.position v-s.position (q i))) w≤2)
    (capture:∀T>0,∃C>0,∀ᶠ i in l,∀w:s.carrier,‖b i • (coordinateToEuclidean (s.position w)-coordinateToEuclidean (s.position (q i)))‖<T →
      ∃v∈closedBall (0:ℂ) C,framedExpMap s.physicalInducedMetric (q i) ((b i)⁻¹ • v)=w):
    let X:=coordinateToEuclidean ∘ s.position
    let Z:=fun i (w:s.carrier)=>b i • (X w-X (q i))
    ∀T>0,∃δ>0,∀ᶠ i in l,∀w v:s.carrier,‖Z i w‖<T → ‖Z i v‖<T → dist (Z i v) (Z i w)<δ →
      HasShortPhysicalPath (Z i) w v (80*dist (Z i v) (Z i w)):=by
  intro X Z T tp
  let W:=fun i (w:s.carrier)=>b i • X w
  let A:=fun i (z:ℂ)=>framedExpMap s.physicalInducedMetric (q i) ((b i)⁻¹ • z)
  let P:=fun i=>s.pointedPhysicalExponential (q i) (b i)
  have id(i:ℕ)(w:s.carrier):Z i w=W i w-W i (q i):=smul_sub _ _ _
  have eq(i:ℕ)(w v:s.carrier):dist (Z i w) (Z i v)=dist (W i w) (W i v):=by rw [id,id,dist_sub_right]
  obtain ⟨C,cp,cap⟩:=capture T tp
  let R:=C+1
  have rp:0<R:=by dsimp only [R];positivity
  let k:=Real.exp (2*R)
  have kp:0<k:=Real.exp_pos _
  obtain ⟨d,dp,_,trap⟩:=scaled_original_intrinsic_curvature_control_traps_a_uniform_small_component
  let η:=d/(4*k)
  have ep:0<η:=div_pos dp (by positivity)
  obtain ⟨δ,pos,sep⟩:=compact_parameter_pairs_with_small_sampled_chord_are_uniformly_close_under_locally_uniform_convergence_to_an_injection cf inj lim (isCompact_closedBall (0:ℂ) C) ep
  refine ⟨δ,pos,?_⟩
  filter_upwards [cap,sep,curv R rp,curv (T+3) (by positivity)] with i lifts separate onDisk onBall w v hw hv close
  obtain ⟨x,hx,ex⟩:=lifts w hw
  obtain ⟨y,hy,ey⟩:=lifts v hv
  change A i x=w at ex
  change A i y=v at ey
  have param(t:ℂ):P i t=Z i (A i t):=rfl
  have ds:dist (P i y) (P i x)<δ:=by rwa [param,param,ex,ey]
  have small:=separate y hy x hx ds
  have within:closedBall (0:ℂ) C⊆ball 0 R:=closedBall_subset_ball (by dsimp only [R];linarith)
  have lips:=(the_physical_exponential_in_curvature_units_is_uniformly_lipschitz_on_every_fixed_disk_with_bounded_spatial_curvature s (q i) (bp i) rp onDisk).2
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _:=s.physical_sigmaCompactSpace
  have ca:Continuous (A i):=by
    change Continuous (framedExpMap s.physicalInducedMetric (q i) ∘ (fun z:ℂ=>(b i)⁻¹ • z))
    apply Continuous.comp _ (show Continuous (fun z:ℂ=>(b i)⁻¹ • z) by fun_prop)
    apply continuous_iff_continuousAt.mpr
    intro z
    have dom:=framed_exp_domain_of_compact_distance_ball s.physicalInducedMetric (q i) (all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s (q i) (by positivity:0≤‖z‖+1)) (mem_ball_zero_iff.mpr (by linarith):z∈ball (0:ℂ) (‖z‖+1))
    exact (contMDiffAt_framedExpMap _ _ dom).continuousAt
  have up(t:ℂ)(ht:t∈ball 0 R)(u:ℂ)(hu:u∈ball 0 R):dist (W i (A i t)) (W i (A i u))≤k*dist t u:=by
    rw [←eq,←param,←param]
    exact lips t ht u hu
  have path:=a_convex_physical_material_chart_bounds_short_material_paths_between_all_parameter_points (W i) (A i) (convex_ball (0:ℂ) R) ca.continuousOn kp.le up x (within hx) y (within hy)
  rw [ex,ey,dist_comm x y] at path
  have room:k*dist y x<(1:ℝ)⁻¹/4*d:=by
    have h:=mul_lt_mul_of_pos_left small kp
    dsimp only [η] at h
    convert h using 1
    field_simp
  have component:=a_short_original_material_path_stays_in_the_true_centered_ball_component path room
  have curvature(t:s.carrier)(travel:HasShortPhysicalPath (W i) w t (2*1)):surfaceCurvatureScale (fun v=>b i • s.position v) t≤2*1:=by
    have reach:‖Z i t‖<T+3:=by
      have tri:=norm_le_norm_add_norm_sub (Z i w) (Z i t)
      have near:=travel.dist_le
      rw [←eq,dist_eq_norm] at near
      rw [norm_sub_rev (Z i w) (Z i t)] at tri
      linarith only [tri,near,hw]
    have c:=onBall t reach
    have raw:=positive_surface_dilation_curvature s.regular_charts s.minimal (bp i) 0 t
    simp only [sub_zero] at raw
    rw [positive_surface_dilation_curvature s.regular_charts s.minimal (bp i) (s.position (q i))] at c
    simpa only [raw,mul_one] using c
  have sharp:HasShortPhysicalPath (W i) w v (80*dist (W i v) (W i w)):=(trap s w (b i) 1 1 (bp i) zero_lt_one zero_lt_one (by norm_num) curvature v component).1
  have same(t u:s.carrier):dist (Z i t) (Z i u)=1*dist (W i t) (W i u):=by rw [one_mul,eq]
  simpa only [one_mul,eq] using sharp.of_dist_scale zero_lt_one same
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_small_spatial_chord_on_the_actual_original_material_has_a_uniform_short_material_path_when_the_entire_pointed_limit_is_embedded
