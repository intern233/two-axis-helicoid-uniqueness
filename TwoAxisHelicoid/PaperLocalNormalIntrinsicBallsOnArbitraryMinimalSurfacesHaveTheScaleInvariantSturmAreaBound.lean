import TwoAxisHelicoid.PStarSurfaceSturm
import TwoAxisHelicoid.CM2Lemma215BumpCore
set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceSturm

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section IntrinsicBallArea

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

private local instance pstarSturmMeasurableSpace : MeasurableSpace M := borel M
private local instance pstarSturmBorelSpace : BorelSpace M := ⟨rfl⟩

/-- **Upper intrinsic ball area bound (Sturm–Liouville / Bishop–Gromov on `(M, g, Y)`):**
If `surfaceCurvatureScale Y q ≤ K₀` (`0 < K₀`) on `ℬ̄_r(p)`, then
`Area_g(ℬ_r(p)) ≤ (2π / K₀²) (cosh(K₀ r) - 1)`. -/
theorem locally_normal_minimal_surface_ball_area_upper
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (p : M) {r R K₀ : ℝ} (hr : 0 < r) (hrR : r < R) (hK₀ : 0 < K₀)
    (compact : IsCompact {q : M | riemannianEDistOf g p q ≤ ENNReal.ofReal (3 * R)})
    (normal : IsNormalIntrinsicBall g p R)
    (curv : ∀ q : M, riemannianEDistOf g p q ≤ ENNReal.ofReal r → surfaceCurvatureScale Y q ≤ K₀) :
    riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g
        {q : M | riemannianEDistOf g p q < ENNReal.ofReal r} ≤
      ENNReal.ofReal ((2 * Real.pi / K₀ ^ 2) * (Real.cosh (K₀ * r) - 1)) := by
  have hR : 0 < R := lt_trans hr hrR
  have nonpos := minimal_nonpos_curv_sectional g smoothY isometric regular minimal
  have domain : ∀ z ∈ ball (0 : ℂ) (3 * R), normalFrame g p z ∈ expDomain g p :=
    fun z hz => framed_exp_domain_of_compact_distance_ball g p compact hz
  have area:=cm2_exponential_set_area_eq g p hR domain nonpos normal.injective measurableSet_ball (ball_subset_ball hrR.le)
  rw [cm2_normal_ball_image_eq g p hr hrR.le normal,setIntegral_const,smul_eq_mul,mul_one] at area
  let μ:=riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=M) g
  let _ : IsFiniteMeasureOnCompacts μ:=riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I:=𝓘(ℝ,ℂ)) (M:=M) g
  have fin:μ {q|riemannianEDistOf g p q<ENNReal.ofReal r}≠⊤:=((measure_mono (fun q hq=>hq.le.trans (ENNReal.ofReal_le_ofReal (by linarith only [hR,hrR])) : {q|riemannianEDistOf g p q<ENNReal.ofReal r}⊆{q|riemannianEDistOf g p q≤ENNReal.ofReal (3*R)})).trans_lt compact.measure_lt_top).ne
  change μ {q|riemannianEDistOf g p q<ENNReal.ofReal r}≤_
  rw [←ENNReal.ofReal_toReal fin,←Measure.real_def]
  change μ.real {q|riemannianEDistOf g p q<ENNReal.ofReal r}=_ at area
  rw [area]
  apply ENNReal.ofReal_le_ofReal
  -- Work with the global radial extension `c` agreeing with `hadamardMetricCoefficients g p` on `ball 0 R`.
  set c := radialMetricExtension (hadamardMetricCoefficients g p) R with hc_def
  obtain ⟨smoothC, symmetricC, positiveC, gaussC, originC⟩ :=
    exponential_radial_extension_data g p hR domain nonpos
  rw [← hc_def] at smoothC symmetricC positiveC gaussC originC
  have hsameArea : (∫ z in ball (0 : ℂ) r, metricCartesianAreaDensity (hadamardMetricCoefficients g p) z) =
      ∫ z in ball (0 : ℂ) r, metricCartesianAreaDensity c z := by
    apply setIntegral_congr_fun measurableSet_ball
    intro z hz
    unfold metricCartesianAreaDensity
    rw [hc_def, (exponential_radial_extension_germ g p hR (ball_subset_ball hrR.le hz)).eq_of_nhds]
  rw [hsameArea, metric_disk_area_eq_integral_polar_length smoothC.continuous symmetricC gaussC originC hr.le]
  -- Apply 1D Sturm–Liouville comparison `pstar_sturm_jacobi_le_sinh` to `L(t) = polarLength j t / (2π)`.
  let j := signedPolarDensity c
  have hsmJ : ContDiff ℝ ∞ j := signedPolarDensity_smooth smoothC positiveC
  obtain ⟨hd1, hd2, hcont2, h0, hinit⟩ := polarLength_second_derivative_data hsmJ
    (signedPolarDensity_axis c) (signedPolarDensity_radial_derivative_at_origin smoothC positiveC originC)
  let L : ℝ → ℝ := fun t => polarLength j t / (2 * Real.pi)
  let L₁ : ℝ → ℝ := fun t => polarLength (radialPartial j) t / (2 * Real.pi)
  let L₂ : ℝ → ℝ := fun t => polarLength (radialPartial (radialPartial j)) t / (2 * Real.pi)
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
  have hL_d1 : ∀ t : ℝ, HasDerivAt L (L₁ t) t := fun t => (hd1 t).div_const (2 * Real.pi)
  have hL_d2 : ∀ t : ℝ, HasDerivAt L₁ (L₂ t) t := fun t => (hd2 t).div_const (2 * Real.pi)
  have hderivL : deriv L = L₁ := funext fun t => (hL_d1 t).deriv
  have hderivL1' : deriv L₁ = L₂ := funext fun t => (hL_d2 t).deriv
  have hderivL1 : deriv (deriv L) = L₂ := by rw [hderivL, hderivL1']
  have hL_cont : ContinuousOn L (Icc 0 r) :=
    (continuous_iff_continuousAt.mpr fun t => (hL_d1 t).continuousAt).continuousOn
  have hL1_cont : ContinuousOn (deriv L) (Icc 0 r) := by
    rw [hderivL]
    exact (continuous_iff_continuousAt.mpr fun t => (hL_d2 t).continuousAt).continuousOn
  have hL_d0 : HasDerivAt L 1 0 := by
    have h := hL_d1 0
    have hval : L₁ 0 = 1 := by dsimp [L₁]; rw [hinit, div_self h2pi_ne]
    rwa [hval] at h
  have hL_0 : L 0 = 0 := by dsimp [L]; rw [h0, zero_div]
  -- Pointwise second-derivative ODE `L''(t) ≤ K₀² L(t)` for `t ∈ (0, r)`.
  have hlocalF : ∀ w ∈ ball (0 : ℂ) (3 * R), IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (framedExpMap g p) w :=
    fun w hw => (finite_exponential_metric_data g p isOpen_ball domain nonpos).2.2.2.2 ⟨w, hw⟩
  have hode : ∀ t ∈ Ioo 0 r, deriv (deriv L) t ≤ K₀ ^ 2 * L t := by
    intro t ht
    rw [hderivL1]
    dsimp [L₂, L]
    rw [show K₀ ^ 2 * (polarLength j t / (2 * Real.pi)) = (K₀ ^ 2 * polarLength j t) / (2 * Real.pi) by ring]
    apply div_le_div_of_nonneg_right _ (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    unfold polarLength
    rw [← intervalIntegral.integral_const_mul]
    have hcont_lhs : Continuous (fun θ : ℝ => radialPartial (radialPartial j) (polarParameterCLM (t, θ))) :=
      (radialPartial_smooth (radialPartial_smooth hsmJ)).continuous.comp
        (polarParameterCLM.continuous.comp (continuous_const.prodMk continuous_id))
    have hcont_rhs : Continuous (fun θ : ℝ => K₀ ^ 2 * j (polarParameterCLM (t, θ))) :=
      continuous_const.mul (hsmJ.continuous.comp
        (polarParameterCLM.continuous.comp (continuous_const.prodMk continuous_id)))
    refine intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (hcont_lhs.intervalIntegrable _ _) (hcont_rhs.intervalIntegrable _ _) fun θ _ => ?_
    set z : ℂ := polarParameterCLM (t, θ) with hz_def
    have hz_re : z.re = t := by simp [hz_def]
    have hjac := gauss_metric_jacobi smoothC symmetricC positiveC gaussC originC z (by rw [hz_re]; exact ht.1)
    have hnorm_pc : ‖polarCartesian z‖ = t := by
      rw [hz_def]; exact polarCartesian_parameter_norm ht.1.le θ
    have hpc_in_R : polarCartesian z ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, hnorm_pc]; exact ht.2.trans hrR
    have hpc_in_3R : polarCartesian z ∈ ball (0 : ℂ) (3 * R) :=
      ball_subset_ball (by linarith only [hR]) hpc_in_R
    have hgerm := exponential_radial_extension_germ g p hR hpc_in_R
    have hsec_eq : coefficientSectional c (polarCartesian z) 1 I =
        surfaceGaussianCurvature g (framedExpMap g p (polarCartesian z)) := by
      rw [hc_def, coefficientSectional_germ hgerm 1 I]
      exact local_diffeomorph_gaussian_curvature g (hlocalF (polarCartesian z) hpc_in_3R)
    have hdist_le : riemannianEDistOf g p (framedExpMap g p (polarCartesian z)) ≤ ENNReal.ofReal r := by
      rw [normal.distance (polarCartesian z) hpc_in_R, hnorm_pc]
      exact ENNReal.ofReal_le_ofReal ht.2.le
    have hκ_le : surfaceCurvatureScale Y (framedExpMap g p (polarCartesian z)) ≤ K₀ :=
      curv _ hdist_le
    have hK_bound : -coefficientSectional c (polarCartesian z) 1 I ≤ K₀ ^ 2 := by
      rw [hsec_eq, ← minimal_nonpos_curv_scale_sq g smoothY isometric regular minimal]
      exact pow_le_pow_left₀ (surfaceCurvatureScale_nonnegative _ _) hκ_le 2
    have hj_nn : 0 ≤ j z := signedPolarDensity_parameter_nonneg c ht.1.le θ
    have hmul := mul_le_mul_of_nonneg_right hK_bound hj_nn
    dsimp only at hjac
    linarith only [hjac, hmul]
  have hsturm := pstar_sturm_jacobi_le_sinh hK₀ hr.le hL_cont hL1_cont hL_d0
    (fun t _ => by rw [hderivL]; exact hL_d1 t)
    (fun t _ => by rw [hderivL, hderivL1']; exact hL_d2 t)
    hL_0 hode
  have hlen_le : ∀ t ∈ Icc (0 : ℝ) r,
      polarLength j t ≤ 2 * Real.pi * (Real.sinh (K₀ * t) / K₀) := fun t ht => by
    have h := hsturm t ht
    dsimp [L] at h
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp h |>.trans_eq (mul_comm _ _)
  have hlen_int : IntervalIntegrable (polarLength j) volume 0 r :=
    (continuous_iff_continuousAt.mpr fun t => (hd1 t).continuousAt).intervalIntegrable 0 r
  have hsinh_int : IntervalIntegrable (fun t : ℝ => 2 * Real.pi * (Real.sinh (K₀ * t) / K₀)) volume 0 r :=
    (continuous_const.mul ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div_const K₀)).intervalIntegrable 0 r
  exact (intervalIntegral.integral_mono_on hr.le hlen_int hsinh_int hlen_le).trans_eq
    (pstar_intrinsic_ball_area_bound hK₀)

/-- Scale-invariant Sturm–Liouville intrinsic ball area bound: if `κ ≤ K₀` on `ℬ̄_r(p)` and
`K₀ * r ≤ M` (`0 < M`), then `Area_g(ℬ_r(p)) ≤ ((2π / M²) (cosh M - 1)) * r²`. -/
theorem locally_normal_minimal_surface_ball_area_upper_scaled
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (p : M) {r R K₀ M_cap : ℝ} (hr : 0 < r) (hrR : r < R) (hMcap : 0 < M_cap)
    (hKr : K₀ * r ≤ M_cap)
    (compact : IsCompact {q : M | riemannianEDistOf g p q ≤ ENNReal.ofReal (3 * R)})
    (normal : IsNormalIntrinsicBall g p R)
    (curv : ∀ q : M, riemannianEDistOf g p q ≤ ENNReal.ofReal r → surfaceCurvatureScale Y q ≤ K₀) :
    riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g
        {q : M | riemannianEDistOf g p q < ENNReal.ofReal r} ≤
      ENNReal.ofReal (((2 * Real.pi / M_cap ^ 2) * (Real.cosh M_cap - 1)) * r ^ 2) := by
  have hK_le : K₀ ≤ M_cap / r := (le_div_iff₀ hr).mpr hKr
  have hup := locally_normal_minimal_surface_ball_area_upper g smoothY isometric regular minimal p hr hrR
    (div_pos hMcap hr) compact normal fun q hq => (curv q hq).trans hK_le
  refine hup.trans_eq (congrArg ENNReal.ofReal ?_)
  have hmr : (M_cap / r) * r = M_cap := div_mul_cancel₀ M_cap hr.ne'
  rw [hmr]
  field_simp [hMcap.ne', hr.ne']


end IntrinsicBallArea
end PStarSurfaceSturm
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.locally_normal_minimal_surface_ball_area_upper
#print axioms TwoAxisHelicoid.locally_normal_minimal_surface_ball_area_upper_scaled
