import TwoAxisHelicoid.PaperEveryIntrinsicBallOnAGenuineNonpositivelyCurvedSurfaceHasItsTrueAreaBoundedByTheSquaredDistanceWeightedGaussianCurvature
import TwoAxisHelicoid.PStarLocalizedL1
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]
private local instance :MeasurableSpace M:=borel M
private local instance :BorelSpace M:=⟨rfl⟩

private theorem minimizing_ray_area_at_most_hyperbolic
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)(p:M){R k:ℝ}(pos:0<R)(kp:0<k)
    (cmp:IsCompact {q|riemannianEDistOf g p q≤ENNReal.ofReal (6*R)})
    (npc:∀(x:M)(v Z:TangentSpace 𝓘(ℝ,ℂ) x),g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    (curv:∀x,riemannianEDistOf g p x<ENNReal.ofReal R → -surfaceGaussianCurvature g x≤k^2)(θ:ℝ):
    let τ:=diskCutFreeCutTime g p R θ
    (∫t in (0:ℝ)..τ,signedPolarDensity (hadamardMetricCoefficients g p) (polarParameterCLM (t,θ)))≤
      ∫t in (0:ℝ)..R,Real.sinh (k*t)/k:=by
  intro τ
  let b:=hadamardMetricCoefficients g p
  let c:=radialMetricExtension b (2*R)
  let J:=signedPolarDensity c
  let P:=fun t:ℝ=>polarParameterCLM (t,θ)
  let Q:=fun t:ℝ=>polarCartesian (P t)
  have rad(t:ℝ):(P t).re=t:=by simp [P,Complex.mul_re]
  have ang(t:ℝ):(P t).im=θ:=by simp [P,Complex.mul_im]
  have spatial(t:ℝ):Q t=t • diskCutFreeDir θ:=by change (P t).re • polarUnitDirection (P t).im=_;rw [rad,ang];rfl
  have domain:∀z∈ball (0:ℂ) (3*(2*R)),normalFrame g p z∈expDomain g p:=by
    intro z hz
    apply disk_cut_free_domain g p cmp
    simpa only [show (3:ℝ)*(2*R)=6*R by ring] using hz
  obtain ⟨sc,sy,pc,gc,oc⟩:=exponential_radial_extension_data g p (show 0<2*R by linarith) domain npc
  have sj:ContDiff ℝ ∞ J:=signedPolarDensity_smooth sc pc
  have mt:τ∈Icc 0 R:=(disk_cut_free_cutTime_mem g p cmp pos.le (by linarith) θ).1
  have cp:Continuous P:=polarParameterCLM.continuous.comp (continuous_id.prodMk continuous_const)
  let j:=J ∘ P
  let j₁:=radialPartial J ∘ P
  let j₂:=radialPartial (radialPartial J) ∘ P
  have d₁(t:ℝ):HasDerivAt j (j₁ t) t:=almost_flat_ray_hasDerivAt (sj.differentiable (by simp)) θ t
  have d₂(t:ℝ):HasDerivAt j₁ (j₂ t) t:=almost_flat_ray_hasDerivAt ((radialPartial_smooth sj).differentiable (by simp)) θ t
  have eq₁:deriv j=j₁:=funext fun t=>(d₁ t).deriv
  have eq₂:deriv (deriv j)=j₂:=by rw [eq₁];exact funext fun t=>(d₂ t).deriv
  have cj:Continuous j:=sj.continuous.comp cp
  have zero:j 0=0:=by simp [j,J,P]
  have one:j₁ 0=1:=by simpa only [j₁,Function.comp_apply,P,polarParameterCLM_apply,Complex.ofReal_zero,zero_add,radialPartial] using signedPolarDensity_radial_derivative_at_origin sc pc oc θ
  have sturm:=pstar_sturm_jacobi_le_sinh (J:=j) kp mt.1 cj.continuousOn
    (by rw [eq₁];exact ((radialPartial_smooth sj).continuous.comp cp).continuousOn)
    (one ▸ d₁ 0) (fun t _=>eq₁ ▸ d₁ t) (fun t _=>by rw [eq₂,eq₁];exact d₂ t) zero
  have ode(t:ℝ)(ht:t∈Ioo 0 τ):deriv (deriv j) t≤k^2*j t:=by
    have inside:Q t∈ball (0:ℂ) (2*R):=by rw [spatial,mem_ball_zero_iff,disk_cut_free_smul_dir_norm ht.1.le];linarith only [ht.2,mt.2,pos]
    have germ:=exponential_radial_extension_germ g p (show 0<2*R by linarith) inside
    have loc:=disk_cut_free_local_diffeo g p cmp npc ⟨Q t,ball_subset_ball (by linarith : 2*R≤6*R) inside⟩
    have ck:coefficientSectional c (Q t) 1 I=surfaceGaussianCurvature g (framedExpMap g p (Q t)):=by
      rw [coefficientSectional_germ germ];exact local_diffeomorph_gaussian_curvature g loc
    have dist:=disk_cut_free_cutTime_min g p cmp pos.le (by linarith :R<6*R) θ (show t∈Icc 0 (diskCutFreeCutTime g p R θ) from ⟨ht.1.le,ht.2.le⟩)
    have near:riemannianEDistOf g p (framedExpMap g p (Q t))<ENNReal.ofReal R:=by
      rw [spatial,dist,disk_cut_free_smul_dir_norm ht.1.le]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1.le).mpr (ht.2.trans_le mt.2)
    have jac:=gauss_metric_jacobi sc sy pc gc oc (P t) (by rw [rad];exact ht.1)
    change -2*coefficientSectional c (Q t) 1 I*j t=2*j₂ t at jac
    rw [ck] at jac
    have nn:0≤j t:=signedPolarDensity_parameter_nonneg c ht.1.le θ
    have bound:=mul_le_mul_of_nonneg_right (curv _ near) nn
    rw [eq₂]
    linarith only [bound,jac]
  have same:(∫t in (0:ℝ)..τ,signedPolarDensity b (P t))=∫t in (0:ℝ)..τ,j t:=by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le mt.1]
    intro t ht
    exact ((radialMetricExtension_density_germ b (show 0<2*R by linarith) (by rw [rad,abs_of_nonneg ht.1];linarith only [ht.2,mt.2,pos])).self_of_nhds).symm
  let h:=fun t:ℝ=>Real.sinh (k*t)/k
  have ch:Continuous h:=(Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div_const _
  change (∫t in (0:ℝ)..τ,signedPolarDensity b (P t))≤∫t in (0:ℝ)..R,h t
  rw [same]
  have cmp₁:(∫t in (0:ℝ)..τ,j t)≤∫t in (0:ℝ)..τ,h t:=intervalIntegral.integral_mono_on mt.1 (cj.intervalIntegrable _ _) (ch.intervalIntegrable _ _) (sturm ode)
  apply cmp₁.trans
  have extra:0≤∫t in τ..R,h t:=intervalIntegral.integral_nonneg mt.2 fun t ht=>div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg kp.le (mt.1.trans ht.1))) kp.le
  linarith only [intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (ch.intervalIntegrable 0 τ) (ch.intervalIntegrable τ R),extra]

/-- The lower curvature bound is required only inside the actual metric ball. Each minimizing direction stops at its true cut time. -/
theorem the_area_of_a_true_intrinsic_ball_with_a_lower_curvature_bound_obeys_the_hyperbolic_disk_upper_bound
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)(p:M){R k:ℝ}(pos:0<R)(kp:0<k)
    (compact:∀t:ℝ,IsCompact {q|riemannianEDistOf g p q≤ENNReal.ofReal t})
    (npc:∀(x:M)(v Z:TangentSpace 𝓘(ℝ,ℂ) x),g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    (curv:∀x,riemannianEDistOf g p x<ENNReal.ofReal R → -surfaceGaussianCurvature g x≤k^2):
    let μ:=riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=M) g
    μ.real {x|riemannianEDistOf g p x<ENNReal.ofReal R}≤(2*Real.pi/k^2)*(Real.cosh (k*R)-1):=by
  intro μ
  let V:=fun θ=>∫t in (0:ℝ)..diskCutFreeCutTime g p R θ,signedPolarDensity (hadamardMetricCoefficients g p) (polarParameterCLM (t,θ))
  let h:=fun t:ℝ=>Real.sinh (k*t)/k
  let H:=∫t in (0:ℝ)..R,h t
  let D:=Ioo (-Real.pi) Real.pi
  obtain ⟨iv,area⟩:=every_continuous_test_on_a_true_intrinsic_ball_has_a_multiplicity_one_angular_integral_up_to_its_first_cut_time g p pos compact npc (fun _=>(1:ℝ)) continuous_const
  simp only [mul_one] at iv area
  change IntegrableOn V D at iv
  rw [setIntegral_const,smul_eq_mul,mul_one] at area
  have ih:IntegrableOn (fun _:ℝ=>H) D:=continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have all(θ:ℝ):V θ≤H:=minimizing_ray_area_at_most_hyperbolic g p pos kp (compact _) npc curv θ
  have glob:=integral_mono iv ih all
  change (∫θ in D,V θ)≤∫_ in D,H at glob
  rw [setIntegral_const,smul_eq_mul] at glob
  have size:volume.real D=2*Real.pi:=by rw [Measure.real,Real.volume_Ioo,ENNReal.toReal_ofReal (by linarith [Real.pi_pos])];ring
  rw [size] at glob
  apply (le_of_eq area).trans (glob.trans_eq ?_)
  change 2*Real.pi*(∫t in (0:ℝ)..R,Real.sinh (k*t)/k)=_
  rw [←intervalIntegral.integral_const_mul]
  exact pstar_intrinsic_ball_area_bound kp
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.the_area_of_a_true_intrinsic_ball_with_a_lower_curvature_bound_obeys_the_hyperbolic_disk_upper_bound
