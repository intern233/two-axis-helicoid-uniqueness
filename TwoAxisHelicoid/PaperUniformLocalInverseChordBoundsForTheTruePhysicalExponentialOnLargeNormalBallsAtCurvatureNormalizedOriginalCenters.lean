import TwoAxisHelicoid.PaperEveryShortMaterialPathLiftsToTheGlobalGeodesicPlaneWithEndpointDisplacementAtMostItsActualPhysicalSpeed
import TwoAxisHelicoid.PaperScaledOriginalIntrinsicCurvatureControlTrapsTheWholeConnectedSubball
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- On each bounded parameter disk, sufficiently close parameter points have bounded inverse
chord distortion in the actual curvature-normalized exponential. The scale is uniform across
all original surfaces satisfying the indicated spatial curvature and normal-ball bounds. -/
theorem genuine_physical_exponentials_have_a_uniform_local_inverse_chord_bound_on_a_fixed_normal_disk_with_bounded_surrounding_spatial_curvature
    (R:ℝ)(rp:0<R):∃η>0,∃T>0,∀(s:PaperSurface)(p:s.carrier)(b:ℝ),0<b →
      IsNormalIntrinsicBall s.physicalInducedMetric p ((R+1)/b) →
      (∀w:s.carrier,‖b • (coordinateToEuclidean (s.position w)-coordinateToEuclidean (s.position p))‖<T →
        surfaceCurvatureScale (fun v=>b • (s.position v-s.position p)) w≤2) →
      ∀u∈ball (0:ℂ) R,∀v∈ball (0:ℂ) R,dist v u<η →
        dist v u≤80*dist (s.pointedPhysicalExponential p b v) (s.pointedPhysicalExponential p b u):=by
  obtain ⟨δ,dp,ds,trap⟩:=scaled_original_intrinsic_curvature_control_traps_a_uniform_small_component
  let k:=Real.exp (2*R)
  have kp:0<k:=Real.exp_pos _
  let η:=δ/(4*k)
  let T:=R+k*R+3
  have ep:0<η:=div_pos dp (by positivity)
  have tp:0<T:=by dsimp only [T];positivity
  refine ⟨η,ep,T,tp,?_⟩
  intro s p b bp normal curv
  let g:=s.physicalInducedMetric
  let X:=coordinateToEuclidean ∘ s.position
  let W:=fun w:s.carrier=>b • X w
  let A:=fun z:ℂ=>framedExpMap g p (b⁻¹ • z)
  let P:=s.pointedPhysicalExponential p b
  have XT(w:s.carrier):b • (X w-X p)=W w-W p:=smul_sub _ _ _
  have equal(u v:ℂ):dist (W (A u)) (W (A v))=dist (P u) (P v):=by
    change _=dist (b • (X (A u)-X p)) (b • (X (A v)-X p))
    rw [XT,XT,dist_sub_right]
  have rt:R<T:=by dsimp only [T];nlinarith [mul_pos kp rp]
  obtain ⟨base,lips⟩:=the_physical_exponential_in_curvature_units_is_uniformly_lipschitz_on_every_fixed_disk_with_bounded_spatial_curvature s p bp rp (fun w hw=>curv w (hw.trans rt))
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _:=s.physical_sigmaCompactSpace
  have ca:Continuous A:=by
    change Continuous (framedExpMap g p ∘ (fun z:ℂ=>b⁻¹ • z))
    apply Continuous.comp _ (show Continuous (fun z:ℂ=>b⁻¹ • z) by fun_prop)
    apply continuous_iff_continuousAt.mpr
    intro z
    have dom:=framed_exp_domain_of_compact_distance_ball g p (all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s p (by positivity:0≤‖z‖+1)) (mem_ball_zero_iff.mpr (by linarith):z∈ball (0:ℂ) (‖z‖+1))
    exact (contMDiffAt_framedExpMap g p dom).continuousAt
  intro u iu v iv uv
  have offset:dist (W (A u)) (W p)≤k*R:=by
    have z:=lips u iu 0 (mem_ball_self rp)
    rw [base,dist_zero_right,dist_zero_right] at z
    change ‖P u‖≤k*‖u‖ at z
    rw [dist_eq_norm,←XT]
    exact z.trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp iu).le kp.le)
  have nearcur(w:s.carrier)(path:HasShortPhysicalPath W (A u) w (2*1)):surfaceCurvatureScale (fun t=>b • s.position t) w≤2*1:=by
    have part:=path.dist_le
    have all:dist (W w) (W p)<T:=by
      have tri:=dist_triangle (W w) (W (A u)) (W p)
      dsimp only [T];linarith only [rp,offset,part,tri]
    have centered:=curv w (by change ‖b • (X w-X p)‖<T;rw [XT,←dist_eq_norm];exact all)
    have id:=positive_surface_dilation_curvature s.regular_charts s.minimal bp 0 w
    simp only [sub_zero] at id
    rw [positive_surface_dilation_curvature s.regular_charts s.minimal bp (s.position p)] at centered
    simpa only [id,mul_one] using centered
  let U:=ball (0:ℂ) R ∩ ball u η
  have inU:u∈U:=⟨iu,mem_ball_self ep⟩
  have inV:v∈U:=⟨iv,mem_ball.mpr uv⟩
  have smulη:k*η=δ/4:=by dsimp only [η];field_simp
  have small(w:ℂ)(hw:w∈U):dist (W (A w)) (W (A u))<δ/4:=by
    rw [equal,←smulη]
    exact (lips w hw.1 u iu).trans_lt (mul_lt_mul_of_pos_left (mem_ball.mp hw.2) kp)
  have component:A v∈connectedComponentIn (W ⁻¹' ball (W (A u)) (δ/4)) (A u):=by
    have conn:IsPreconnected (A '' U):=((convex_ball (0:ℂ) R).inter (convex_ball u η)).isPreconnected.image A ca.continuousOn
    apply conn.subset_connectedComponentIn (mem_image_of_mem A inU) _ (mem_image_of_mem A inV)
    rintro w ⟨t,ht,rfl⟩
    exact small t ht
  have c':A v∈connectedComponentIn (W ⁻¹' ball (W (A u)) ((1:ℝ)⁻¹/4*δ)) (A u):=by
    rwa [show (1:ℝ)⁻¹/4*δ=δ/4 by norm_num;ring]
  have path:HasShortPhysicalPath W (A u) (A v) (80*dist (W (A v)) (W (A u))):=
    (trap s (A u) b 1 1 bp zero_lt_one zero_lt_one (by norm_num) nearcur (A v) c').1
  let L:=80*dist (W (A v)) (W (A u))
  have sl:L<1:=by have h:=small v inV;dsimp only [L];linarith
  have scale(x y:s.carrier):dist (X x) (X y)=b⁻¹*dist (W x) (W y):=by
    simp only [W,dist_smul₀,Real.norm_of_nonneg bp.le,←mul_assoc,inv_mul_cancel₀ bp.ne',one_mul]
  have path':HasShortPhysicalPath X (A u) (A v) (b⁻¹*L):=path.of_dist_scale (inv_pos.mpr bp) scale
  have norm(z:ℂ):‖b⁻¹ • z‖=‖z‖/b:=by rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr bp.le),div_eq_inv_mul]
  have within:b⁻¹ • v∈ball (0:ℂ) ((R+1)/b):=by
    rw [mem_ball_zero_iff,norm,div_lt_div_iff_of_pos_right bp]
    linarith only [mem_ball_zero_iff.mp iv]
  have room:‖b⁻¹ • u‖+b⁻¹*L<(R+1)/b:=by
    rw [norm,←div_eq_inv_mul,←add_div,div_lt_div_iff_of_pos_right bp]
    linarith only [sl,mem_ball_zero_iff.mp iu]
  have inverse:=a_short_material_path_between_two_points_of_one_normal_ball_bounds_the_distance_of_their_prescribed_geodesic_parameters s p normal room within path'
  rw [dist_smul₀,Real.norm_of_nonneg (inv_nonneg.mpr bp.le),mul_le_mul_iff_right₀ (inv_pos.mpr bp)] at inverse
  simpa only [L,equal] using inverse
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.genuine_physical_exponentials_have_a_uniform_local_inverse_chord_bound_on_a_fixed_normal_disk_with_bounded_surrounding_spatial_curvature
