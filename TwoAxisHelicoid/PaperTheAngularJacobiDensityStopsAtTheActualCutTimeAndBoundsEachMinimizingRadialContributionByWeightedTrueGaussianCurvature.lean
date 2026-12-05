import TwoAxisHelicoid.AlmostFlatSubsectorLength
import TwoAxisHelicoid.DiskCutLocusFreeCutTime
import TwoAxisHelicoid.ExponentialPolarArea
import TwoAxisHelicoid.GaussianCurvatureCoordinates
set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Complex Manifold Bundle Metric Filter MeasureTheory Topology
open scoped ContDiff Manifold Topology ENNReal TwoAxisHelicoid.PlateauOperators RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Integrating the radial Jacobi equation up to the actual first cut time
retains the coefficient two in front of the area density. -/
theorem weighted_radial_jacobi_identity_before_the_first_cut {j k a:ℝ→ℝ}
    (dj:∀t,HasDerivAt j (k t) t)(dk:∀t,HasDerivAt k (a t) t)
    (ca:Continuous a)(j0:j 0=0)(k0:k 0=1)(L:ℝ):
    2*(∫t in (0:ℝ)..L,j t)=L^2+∫t in (0:ℝ)..L,(L-t)^2*a t:=by
  have cj:Continuous j:=continuous_iff_continuousAt.mpr (fun t=>(dj t).continuousAt)
  have ca':Continuous (fun t:ℝ=>(L-t)^2*a t):=((continuous_const.sub continuous_id).pow 2).mul ca
  have diff(t:ℝ):HasDerivAt (fun t=>(L-t)^2*k t+2*(L-t)*j t)
      ((L-t)^2*a t-2*j t) t:=by
    have d:=((hasDerivAt_id' t).const_sub L)
    have h:=(((d.fun_pow 2).mul (dk t)).add ((d.const_mul 2).mul (dj t)))
    convert h using 1
    push_cast
    ring
  have eqn:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=L) (fun t _=>diff t)
    ((ca'.sub (continuous_const.mul cj)).intervalIntegrable _ _)
  have c2:Continuous (fun t=>2*j t):=continuous_const.mul cj
  rw [intervalIntegral.integral_sub (ca'.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,k0,j0] at eqn
  linarith only [eqn]

variable {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]

/-- The genuine ray in a complete nonpositively curved surface contributes at
most the squared radius plus the weighted integrated true curvature. The
radial integral ends precisely when this direction stops minimizing. -/
theorem each_true_cut_time_truncated_exponential_ray_satisfies_the_weighted_area_bound
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)(p:M){R:ℝ}(pos:0<R)
    (cmp:IsCompact {q|riemannianEDistOf g p q≤ENNReal.ofReal (6*R)})
    (npc:∀(x:M)(v Z:TangentSpace 𝓘(ℝ,ℂ) x),g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    (nonpos:∀x:M,surfaceGaussianCurvature g x≤0)(θ:ℝ):
    let τ:=diskCutFreeCutTime g p R θ
    let j:=fun t=>signedPolarDensity (hadamardMetricCoefficients g p) (polarParameterCLM (t,θ))
    let q:=fun t:ℝ=>framedExpMap g p (t • diskCutFreeDir θ)
    2*(∫t in (0:ℝ)..τ,j t)≤R^2+∫t in (0:ℝ)..τ,(R-t)^2*(-surfaceGaussianCurvature g (q t))*j t:=by
  intro τ j q
  let b:=hadamardMetricCoefficients g p
  let c:=radialMetricExtension b (2*R)
  let J:=signedPolarDensity c
  let P:=fun t:ℝ=>polarParameterCLM (t,θ)
  let Q:=fun t:ℝ=>polarCartesian (P t)
  have rad(t:ℝ): (P t).re=t:=by simp [P,Complex.mul_re]
  have ang(t:ℝ): (P t).im=θ:=by simp [P,Complex.mul_im]
  have spatial(t:ℝ):Q t=t • diskCutFreeDir θ:=by change (P t).re • polarUnitDirection (P t).im=_;rw [rad,ang];rfl
  have domain:∀z∈ball (0:ℂ) (3*(2*R)),normalFrame g p z∈expDomain g p:=by
    intro z hz
    apply disk_cut_free_domain g p cmp
    simpa only [show (3:ℝ)*(2*R)=6*R by ring] using hz
  obtain ⟨sc,sy,pc,gc,oc⟩:=exponential_radial_extension_data g p (show 0<2*R by linarith) domain npc
  have sj:ContDiff ℝ ∞ J:=signedPolarDensity_smooth sc pc
  have mt:τ∈Icc 0 R:=(disk_cut_free_cutTime_mem g p cmp pos.le (by linarith) θ).1
  have cp:Continuous P:=polarParameterCLM.continuous.comp (continuous_id.prodMk continuous_const)
  let a:=fun t=>radialPartial (radialPartial J) (P t)
  have ca:Continuous a:=(radialPartial_smooth (radialPartial_smooth sj)).continuous.comp cp
  have eqn:=weighted_radial_jacobi_identity_before_the_first_cut
    (fun t=>almost_flat_ray_hasDerivAt (sj.differentiable (by simp)) θ t)
    (fun t=>almost_flat_ray_hasDerivAt ((radialPartial_smooth sj).differentiable (by simp)) θ t) ca
    (by simp [J]) (by simpa only [P,polarParameterCLM_apply,Complex.ofReal_zero,zero_add,radialPartial] using
      signedPolarDensity_radial_derivative_at_origin sc pc oc θ) τ
  have near(t:ℝ)(ht:t∈Icc 0 τ):Q t∈ball (0:ℂ) (2*R):=by
    rw [spatial,mem_ball_zero_iff,disk_cut_free_smul_dir_norm ht.1]
    linarith only [ht.2,mt.2,pos]
  have same(t:ℝ)(ht:t∈Icc 0 τ):J (P t)=j t:=by
    change _ = signedPolarDensity b (P t)
    exact (radialMetricExtension_density_germ b (show 0<2*R by linarith) (by
      rw [rad,abs_of_nonneg ht.1];linarith only [ht.2,mt.2,pos])).self_of_nhds
  have key(t:ℝ)(ht:t∈Ioc 0 τ):a t=(-surfaceGaussianCurvature g (q t))*j t:=by
    have hj:=gauss_metric_jacobi sc sy pc gc oc (P t) (by rw [rad];exact ht.1)
    have germ:=exponential_radial_extension_germ g p (show 0<2*R by linarith) (near t ⟨ht.1.le,ht.2⟩)
    have loc:=disk_cut_free_local_diffeo g p cmp npc ⟨Q t,ball_subset_ball (by linarith : 2*R≤6*R) (near t ⟨ht.1.le,ht.2⟩)⟩
    have ck:coefficientSectional c (Q t) 1 I=surfaceGaussianCurvature g (q t):=by
      rw [coefficientSectional_germ germ]
      change _ = surfaceGaussianCurvature g (framedExpMap g p (t • diskCutFreeDir θ))
      rw [←spatial]
      exact local_diffeomorph_gaussian_curvature g loc
    change -2*coefficientSectional c (Q t) 1 I*J (P t)=2*a t at hj
    rw [ck,same t ⟨ht.1.le,ht.2⟩] at hj
    linarith only [hj]
  have withJ:(∫ t in (0:ℝ)..τ,J (P t))=∫t in (0:ℝ)..τ,j t:=by
    apply intervalIntegral.integral_congr;rw [uIcc_of_le mt.1];exact same
  change 2*(∫t in (0:ℝ)..τ,J (P t))=τ^2+∫t in (0:ℝ)..τ,(τ-t)^2*a t at eqn
  rw [withJ] at eqn
  have bounded:(∫t in (0:ℝ)..τ,(τ-t)^2*a t)≤∫t in (0:ℝ)..τ,(R-t)^2*a t:=by
    have cc(v:ℝ):Continuous (fun t:ℝ=>(v-t)^2*a t):=((continuous_const.sub continuous_id).pow 2).mul ca
    apply almost_flat_integral_mono_Ioo mt.1 ((cc τ).intervalIntegrable _ _) ((cc R).intervalIntegrable _ _)
    intro t ht
    have nn:0≤a t:=by rw [key t ⟨ht.1,ht.2.le⟩];exact mul_nonneg (neg_nonneg.mpr (nonpos _)) (signedPolarDensity_parameter_nonneg _ ht.1.le θ)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith only [ht.2]) (by linarith only [mt.2]) 2) nn
  have e2:(∫t in (0:ℝ)..τ,(R-t)^2*a t)=∫t in (0:ℝ)..τ,(R-t)^2*(-surfaceGaussianCurvature g (q t))*j t:=by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le mt.1]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [key t ht];ring
  rw [←e2,eqn]
  exact add_le_add (pow_le_pow_left₀ mt.1 mt.2 2) bounded
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.weighted_radial_jacobi_identity_before_the_first_cut
#print axioms TwoAxisHelicoid.each_true_cut_time_truncated_exponential_ray_satisfies_the_weighted_area_bound

