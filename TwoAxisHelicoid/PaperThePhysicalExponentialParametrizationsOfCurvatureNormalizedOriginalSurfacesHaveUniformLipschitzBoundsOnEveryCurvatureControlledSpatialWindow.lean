import TwoAxisHelicoid.PaperEveryTrueIntrinsicBallOutsideTheFixedPhysicalGenusCoreHasInjectiveExponentialCoordinatesAndControlledCurvatureWheneverItsTotalCurvatureIsBounded
import TwoAxisHelicoid.PaperFiniteExponentialMetricUpper
import TwoAxisHelicoid.FiniteExponentialImmersionMetric
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The actual physical position in length-rescaled material geodesic coordinates,
centered on an original material point. -/
def PaperSurface.pointedPhysicalExponential (s:PaperSurface)(p:s.carrier)(b:ℝ)(z:ℂ):E3:=
  b • (coordinateToEuclidean (s.position (framedExpMap s.physicalInducedMetric p (b⁻¹ • z)))-
    coordinateToEuclidean (s.position p))

/-- In curvature units an original pointwise curvature bound of two on one physical window
gives an explicit bound for the Lipschitz constant on its whole geodesic parameter disk. -/
theorem the_physical_exponential_in_curvature_units_is_uniformly_lipschitz_on_every_fixed_disk_with_bounded_spatial_curvature
    (s:PaperSurface)(p:s.carrier){b R:ℝ}(bp:0<b)(rp:0<R)
    (curv:∀w:s.carrier,‖b • (coordinateToEuclidean (s.position w)-coordinateToEuclidean (s.position p))‖<R →
      surfaceCurvatureScale (fun v=>b • (s.position v-s.position p)) w≤2):
    let F:=s.pointedPhysicalExponential p b
    F 0=0 ∧ ∀z∈ball (0:ℂ) R,∀w∈ball (0:ℂ) R,dist (F z) (F w)≤Real.exp (2*R)*dist z w:=by
  intro F
  let g:=s.physicalInducedMetric
  let Y:=s.position
  let X:=coordinateToEuclidean ∘ Y
  let E:=framedExpMap g p
  let f:=X ∘ E
  let ρ:=R/b
  have hρ:0<ρ:=div_pos rp bp
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _:=s.physical_sigmaCompactSpace
  have domain(z:ℂ)(inside:z∈ball (0:ℂ) (3*ρ)):normalFrame g p z∈expDomain g p:=
    framed_exp_domain_of_compact_distance_ball g p (all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s p (by positivity:0≤3*ρ)) inside
  have sub:ball (0:ℂ) ρ⊆ball 0 (3*ρ):=ball_subset_ball (by linarith)
  have np:=minimal_nonpos_curv_sectional g s.smooth (fun _ _ _=>rfl) s.regular_charts s.minimal
  have metric:=finite_exponential_metric_data g p isOpen_ball domain np
  have gaussian(z:ℂ)(iz:z∈ball (0:ℂ) ρ):-(2*b)^2≤coefficientSectional (hadamardMetricCoefficients g p) z 1 Complex.I:=by
    rw [show coefficientSectional (hadamardMetricCoefficients g p) z 1 Complex.I =surfaceGaussianCurvature g (E z) from local_diffeomorph_gaussian_curvature g (metric.2.2.2.2 ⟨z,sub iz⟩)]
    have near:dist (X (E z)) (X p)≤‖z‖:=by
      rw [dist_comm]
      exact ambient_distance_le_marked_intrinsic_radius g s.smooth (fun _ _ _=>rfl) (norm_nonneg _) (finite_exponential_distance_le_norm g p domain (sub iz))
    have w:‖b • (X (E z)-X p)‖<R:=by
      rw [norm_smul,Real.norm_of_nonneg bp.le,←dist_eq_norm,mul_comm]
      apply (lt_div_iff₀ bp).mp
      exact near.trans_lt (mem_ball_zero_iff.mp iz)
    have high:=curv (E z) w
    rw [positive_surface_dilation_curvature s.regular_charts s.minimal bp (s.position p),div_le_iff₀ bp] at high
    have sq:=pow_le_pow_left₀ (surfaceCurvatureScale_nonnegative _ _) high 2
    have eq:=minimal_nonpos_curv_scale_sq g s.smooth (fun _ _ _=>rfl) s.regular_charts s.minimal (E z)
    linarith only [sq,eq]
  have smooth(z:ℂ)(iz:z∈ball (0:ℂ) ρ):ContDiffAt ℝ ∞ (Y ∘ E) z:=(s.smooth.contMDiffAt.comp z (contMDiffAt_framedExpMap g p (domain z (sub iz)))).contDiffAt
  have df(z:ℂ)(iz:z∈ball (0:ℂ) ρ):DifferentiableAt ℝ f z:=
    coordinateToEuclidean.differentiableAt.comp z ((smooth z iz).differentiableAt (by simp))
  have upper(z:ℂ)(iz:z∈ball (0:ℂ) ρ):‖fderiv ℝ f z‖≤Real.exp (2*R):=by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
    intro v
    have up:=finite_exponential_metric_upper_of_local_curvature g p hρ domain np (by positivity:0≤2*b) gaussian iz v
    rw [←finite_exponential_immersion_metric g s.smooth (fun _ _ _=>rfl) p (domain z (sub iz)) v v,real_inner_self_eq_norm_sq] at up
    have eq:(2*b)*ρ=2*R:=by dsimp only [ρ];field_simp
    rw [eq,←mul_pow] at up
    have chain: fderiv ℝ f z=coordinateToEuclidean.comp (fderiv ℝ (Y ∘ E) z):=
      (coordinateToEuclidean.hasFDerivAt.comp z ((smooth z iz).differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [chain,ContinuousLinearMap.comp_apply]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).mp up
  have radius{z:ℂ}(iz:z∈ball (0:ℂ) R):b⁻¹ • z∈ball (0:ℂ) ρ:=by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr bp.le),←div_eq_inv_mul]
    exact (div_lt_div_iff_of_pos_right bp).mpr (mem_ball_zero_iff.mp iz)
  refine ⟨by simp only [F,PaperSurface.pointedPhysicalExponential,smul_zero,framedExpMap_apply,map_zero,expMap_zero,sub_self],?_⟩
  intro z iz w iw
  have dist':dist (f (b⁻¹ • z)) (f (b⁻¹ • w))≤Real.exp (2*R)*dist (b⁻¹ • z) (b⁻¹ • w):=by
    simpa only [dist_eq_norm] using (convex_ball (0:ℂ) ρ).norm_image_sub_le_of_norm_fderiv_le df upper (radius iw) (radius iz)
  change dist (b • (f (b⁻¹ • z)-X p)) (b • (f (b⁻¹ • w)-X p))≤_
  rw [dist_smul₀,Real.norm_of_nonneg bp.le,dist_sub_right]
  apply (mul_le_mul_of_nonneg_left dist' bp.le).trans_eq
  rw [dist_smul₀,Real.norm_of_nonneg (inv_nonneg.mpr bp.le)]
  field_simp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_physical_exponential_in_curvature_units_is_uniformly_lipschitz_on_every_fixed_disk_with_bounded_spatial_curvature
