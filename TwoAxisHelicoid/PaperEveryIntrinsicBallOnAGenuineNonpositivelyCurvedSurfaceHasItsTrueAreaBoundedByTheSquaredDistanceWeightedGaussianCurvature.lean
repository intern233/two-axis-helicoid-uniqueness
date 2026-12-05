import TwoAxisHelicoid.PaperCartesianIntegrationOnATrueMinimizingStarEqualsAngularIntegrationUpToEachActualFirstCutTime
import TwoAxisHelicoid.IntrinsicGaussianContinuity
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

/-- Positive-radius intrinsic balls on a nonpositively curved surface
have a multiplicity-one polar integral up to the continuous first cut time. -/
theorem every_continuous_test_on_a_true_intrinsic_ball_has_a_multiplicity_one_angular_integral_up_to_its_first_cut_time
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)(p:M){R:ℝ}(pos:0<R)
    (compact:∀t:ℝ,IsCompact {q|riemannianEDistOf g p q≤ENNReal.ofReal t})
    (npc:∀(x:M)(v Z:TangentSpace 𝓘(ℝ,ℂ) x),g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    (f:M→ℝ)(cf:Continuous f):
    let A:=fun θ=>∫t in (0:ℝ)..diskCutFreeCutTime g p R θ,
      signedPolarDensity (hadamardMetricCoefficients g p) (polarParameterCLM (t,θ))*
        f (framedExpMap g p (t • diskCutFreeDir θ))
    IntegrableOn A (Ioo (-Real.pi) Real.pi) ∧
      (∫q in {x|riemannianEDistOf g p x<ENNReal.ofReal R},f q ∂riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=M) g)=
        ∫θ in Ioo (-Real.pi) Real.pi,A θ:=by
  intro A
  let b:=hadamardMetricCoefficients g p
  let c:=radialMetricExtension b (2*R)
  let G:=fun z=>metricCartesianAreaDensity c z*f (framedExpMap g p z)
  let τ:=diskCutFreeCutTime g p R
  have bound(θ:ℝ):τ θ∈Icc 0 R:=(disk_cut_free_cutTime_mem g p (compact (2*R)) pos.le (by linarith) θ).1
  have ct:Continuous τ:=disk_cut_free_cutTime_continuous g p (compact (2*R)) npc pos.le (by linarith)
  have data:=exponential_radial_extension_data g p (show 0<2*R by linarith)
    (fun z hz=>disk_cut_free_domain g p (compact (3*(2*R))) hz) npc
  have cf':ContinuousOn G (closedBall (0:ℂ) R):=(metricCartesianAreaDensity_continuous data.1.continuous).continuousOn.mul
    (cf.comp_continuousOn ((disk_cut_free_continuousOn g p (compact (2*R))).mono (closedBall_subset_ball (by linarith :R<2*R))))
  obtain ⟨aint,aeq⟩:=planar_integration_on_a_continuously_truncated_slit_star ct bound cf'
  let I:=Ioo (-Real.pi) Real.pi
  have ray(θ:ℝ):(∫t in (0:ℝ)..τ θ,t*G (t • diskCutFreeDir θ))=A θ:=by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (bound θ).1]
    intro t ht
    let w:=polarParameterCLM (t,θ)
    have rad:w.re=t:=by simp [w,Complex.mul_re]
    have ang:w.im=θ:=by simp [w,Complex.mul_im]
    have same:polarCartesian w=t • diskCutFreeDir θ:=by change w.re • polarUnitDirection w.im=_;rw [rad,ang];rfl
    have jc:signedPolarDensity c w=signedPolarDensity b w:=(radialMetricExtension_density_germ b (show 0<2*R by linarith)
      (by rw [rad,abs_of_nonneg ht.1];linarith only [ht.2,(bound θ).2,pos])).self_of_nhds
    change t*(metricCartesianAreaDensity c (t • diskCutFreeDir θ)*_)=signedPolarDensity b w*_
    rw [←jc,signedPolarDensity_eq_radial_area data.2.1 data.2.2.2.1 data.2.2.2.2,rad,same,mul_assoc]
  refine ⟨aint.congr (Eventually.of_forall ray),?_⟩
  rw [every_true_intrinsic_ball_integral_is_counted_once_on_the_minimizing_slit_star g p pos compact npc f]
  have op:= (the_exponential_map_is_a_single_injective_chart_on_its_minimizing_slit_star_and_omits_only_a_null_parameter_set g p pos (compact (2*R)) npc).1
  calc
    _=∫z in minimizingSlitStar g p R,G z:=by
      apply setIntegral_congr_fun op.measurableSet
      intro z hz
      have inside:‖z‖<2*R:=hz.2.trans ((bound z.arg).2.trans_lt (by linarith))
      have cz:c z=b z:=radialMetricExtension_eq_on_inner _ (by linarith) inside.le
      change metricCartesianAreaDensity b z*_ = metricCartesianAreaDensity c z*_
      unfold metricCartesianAreaDensity
      rw [cz]
    _=_:=aeq.trans (setIntegral_congr_fun measurableSet_Ioo (fun θ _=>ray θ))

/-- The integrated Gauss--Bonnet inequality on the genuine metric ball.
Cut points, nontrivial fundamental group and multiple exponential preimages
are handled by the minimizing chart. -/
theorem twice_the_true_intrinsic_ball_area_is_bounded_by_two_pi_radius_squared_and_the_weighted_gaussian_curvature_on_that_same_ball
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)(p:M){R:ℝ}(pos:0<R)
    (compact:∀t:ℝ,IsCompact {q|riemannianEDistOf g p q≤ENNReal.ofReal t})
    (npc:∀(x:M)(v Z:TangentSpace 𝓘(ℝ,ℂ) x),g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    (nonpos:∀x:M,surfaceGaussianCurvature g x≤0):
    let μ:=riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=M) g
    let B:={x|riemannianEDistOf g p x<ENNReal.ofReal R}
    2*μ.real B≤2*Real.pi*R^2+∫q in B,(R-(riemannianEDistOf g p q).toReal)^2*(-surfaceGaussianCurvature g q) ∂μ:=by
  intro μ B
  let τ:=diskCutFreeCutTime g p R
  let j:=fun (t θ:ℝ)=>signedPolarDensity (hadamardMetricCoefficients g p) (polarParameterCLM (t,θ))
  let q:=fun t θ:ℝ=>framedExpMap g p (t • diskCutFreeDir θ)
  let I:=Ioo (-Real.pi) Real.pi
  let f:=fun x:M=>(R-(riemannianEDistOf g p x).toReal)^2*(-surfaceGaussianCurvature g x)
  have cd:Continuous (fun x=>(riemannianEDistOf g p x).toReal):=continuous_iff_continuousAt.mpr fun x=>(ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top g p x)).comp (disk_cut_free_dist_continuous g p).continuousAt
  have cf:Continuous f:=((continuous_const.sub cd).pow 2).mul (surfaceGaussianCurvature_continuous g).neg
  let V:=fun θ=>∫t in (0:ℝ)..τ θ,j t θ
  let W:=fun θ=>∫t in (0:ℝ)..τ θ,j t θ*f (q t θ)
  obtain ⟨iv,ea⟩:=every_continuous_test_on_a_true_intrinsic_ball_has_a_multiplicity_one_angular_integral_up_to_its_first_cut_time g p pos compact npc (fun _=>(1:ℝ)) continuous_const
  obtain ⟨iw,ew⟩:=every_continuous_test_on_a_true_intrinsic_ball_has_a_multiplicity_one_angular_integral_up_to_its_first_cut_time g p pos compact npc f cf
  simp only [mul_one] at iv ea
  change IntegrableOn V I at iv
  change IntegrableOn W I at iw
  change (∫_ in B,(1:ℝ) ∂μ)=∫θ in I,V θ at ea
  change (∫x in B,f x ∂μ)=∫θ in I,W θ at ew
  rw [setIntegral_const,smul_eq_mul,mul_one] at ea
  have ray(θ:ℝ):2*V θ≤R^2+W θ:=by
    have bound:=each_true_cut_time_truncated_exponential_ray_satisfies_the_weighted_area_bound g p pos (compact _) npc nonpos θ
    apply bound.trans_eq
    congr 1
    apply intervalIntegral.integral_congr
    have mt:τ θ∈Icc 0 R:=(disk_cut_free_cutTime_mem g p (compact (2*R)) pos.le (by linarith) θ).1
    rw [uIcc_of_le mt.1]
    intro t ht
    have mn:=disk_cut_free_cutTime_min g p (compact (2*R)) pos.le (by linarith) θ ht
    have distance:(riemannianEDistOf g p (q t θ)).toReal=t:=by
      rw [mn,disk_cut_free_smul_dir_norm ht.1,ENNReal.toReal_ofReal ht.1]
    change (R-t)^2*(-surfaceGaussianCurvature g (q t θ))*j t θ=j t θ*((R-(riemannianEDistOf g p (q t θ)).toReal)^2*(-surfaceGaussianCurvature g (q t θ)))
    rw [distance];ring
  have ic:IntegrableOn (fun _:ℝ=>R^2) I:=(continuous_const.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have total:=integral_mono (iv.const_mul 2) (ic.add iw) ray
  change (∫θ in I,2*V θ)≤∫θ in I,(R^2+W θ) at total
  rw [integral_const_mul,integral_add ic iw,setIntegral_const,smul_eq_mul] at total
  have size:(volume.real I)=2*Real.pi:=by rw [Measure.real,Real.volume_Ioo,ENNReal.toReal_ofReal (by linarith [Real.pi_pos])];ring
  change 2*μ.real B≤2*Real.pi*R^2+∫q in B,f q ∂μ
  rw [ew,ea]
  simpa only [size] using total
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.every_continuous_test_on_a_true_intrinsic_ball_has_a_multiplicity_one_angular_integral_up_to_its_first_cut_time
#print axioms TwoAxisHelicoid.twice_the_true_intrinsic_ball_area_is_bounded_by_two_pi_radius_squared_and_the_weighted_gaussian_curvature_on_that_same_ball

