import TwoAxisHelicoid.PaperAOneLatitudePolynomialBoundForAPuncturedHolomorphicUnitForcesItsTrueLogarithmicDifferentialToExtendMeromorphically
import TwoAxisHelicoid.PaperEveryPossibleMeromorphicHeightAxisHasAPoleOfOrderAtLeastTwoInEveryUnmarkedEndChart
import TwoAxisHelicoid.PaperRawPolarCurvatureAlternative
import TwoAxisHelicoid.PaperRawEssentialGauss
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric Matrix
open scoped Topology Manifold ContDiff

private theorem chart_meromorphic_log_derivative_of_polynomial_height (Y : ℂ → Fin 3 → ℝ)
    (reg : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℝ Y z ∧ ConformalCoordinateDerivatives Y z)
    (analytic : ∀ᶠ z in 𝓝[≠] (0:ℂ), AnalyticAt ℂ (immersionGaussMap Y) z)
    (height : MeromorphicAt (fun z => immersionComplexCoefficient Y z 2) 0)
    (k:ℕ) (order : meromorphicOrderAt (fun z => immersionComplexCoefficient Y z 2) 0 = ((-(k+2:ℕ):ℤ):WithTop ℤ))
    {B T : ℝ} (bn : 0≤B) (shape : ∀ᶠ z in 𝓝[≠] (0:ℂ),
      Real.log ‖immersionGaussMap Y z‖=T → ‖fderiv ℝ (euclideanUnitChartNormal Y) z 1‖ ≤ B*‖coordinateToEuclidean (fderiv ℝ Y z 1)‖) :
    MeromorphicAt (immersionGaussLogDerivative Y) 0 := by
  let h := fun z => immersionComplexCoefficient Y z 2
  obtain ⟨u,au,_,fac⟩ := (meromorphicOrderAt_eq_int_iff height).mp order
  have eq : ∀ᶠ z in 𝓝[≠] (0:ℂ), h z=u z/z^(k+2) := by
    filter_upwards [fac] with z e
    rw [sub_zero,smul_eq_mul] at e
    rw [show (-(k+2:ℕ):ℤ)=-((k+2:ℕ):ℤ) from rfl,_root_.zpow_neg,zpow_natCast] at e
    simpa only [h,div_eq_mul_inv,mul_comm] using e
  let K := ‖u 0‖+1
  have kp : 0≤K := by dsimp [K]; positivity
  have ub : ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖z‖^(k+2)*‖h z‖≤K := by
    filter_upwards [eq,(au.continuousAt.norm.tendsto.eventually (gt_mem_nhds (lt_add_one ‖u 0‖))).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z e b nz
    rw [e,norm_div,norm_pow,mul_div_cancel₀ _ (pow_ne_zero (k+2) (norm_ne_zero_iff.mpr (show z≠0 from nz)))]
    exact b.le
  have hn : ∀ᶠ z in 𝓝[≠] (0:ℂ), h z≠0 := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero height).mp (by rw [order]; norm_num)
  have rg : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ Y w ∧ ConformalCoordinateDerivatives Y w ∧
      immersionComplexCoefficient Y w 2≠0 := by
    have near : ∀ᶠ w in 𝓝[≠] (0:ℂ), DifferentiableAt ℝ Y w ∧ ConformalCoordinateDerivatives Y w ∧ immersionComplexCoefficient Y w 2 ≠ 0 :=
      (reg.and hn).mono (fun _ h => ⟨h.1.1,h.1.2,h.2⟩)
    have e := eventually_eventually_nhdsWithin.mpr near
    filter_upwards [e,self_mem_nhdsWithin] with z hz nz
    simpa only [isOpen_compl_singleton.nhdsWithin_eq nz] using hz
  let g := immersionGaussMap Y
  let u := fun z => Real.log ‖g z‖
  have data : ∀ᶠ z in 𝓝[≠] (0:ℂ), AnalyticAt ℂ g z ∧ g z≠0 ∧
      (u z=T → ‖z‖^(k+2) * ‖logDeriv g z‖ ≤ B*K*(Real.exp T+Real.exp (-T))^2) := by
    filter_upwards [analytic,rg,shape,ub] with z ag r sh b
    have nr : g z≠0 := nullGauss_ne_zero_of_height (immersionComplexCoefficient_null r.self_of_nhds.2.1) r.self_of_nhds.2.2
    refine ⟨ag,nr,?_⟩
    intro high
    have e := arbitrary_shape_controls_log_derivative r ag nr (sh high)
    let t := (Real.exp (u z)+Real.exp (-(u z)))^2
    have tpos : 0≤t := sq_nonneg _
    have ee : ‖logDeriv g z‖ ≤ B*‖h z‖*t := by
      change 4*‖logDeriv g z‖≤B*‖h z‖*t at e
      linarith [norm_nonneg (logDeriv g z)]
    apply (mul_le_mul_of_nonneg_left ee (pow_nonneg (norm_nonneg z) (k+2))).trans
    rw [←high]
    calc
      ‖z‖^(k+2)*(B*‖h z‖*t) = B*(‖z‖^(k+2)*‖h z‖)*t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b bn) tpos
  exact a_finite_polynomial_derivative_bound_on_one_gauss_latitude_forces_the_logarithmic_differential_of_a_punctured_holomorphic_unit_to_extend_meromorphically k T (mul_nonneg (mul_nonneg bn kp) (sq_nonneg _)) data

/-- No pole order is prescribed for the actual height coefficient. Curvature control
restricted to a single latitude forces a meromorphic logarithmic Gauss differential. -/
theorem any_meromorphic_physical_height_and_bounded_curvature_on_one_gauss_latitude_force_the_actual_logarithmic_gauss_differential_to_extend_meromorphically {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3} (normal : IsGeometricUnitNormalField M N)
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) :
    letI := S
    ∀ (E : PuncturedComplexEnd M), E.coord ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    let Y := (fun x : M => WithLp.ofLp (x : E3)) ∘ E.coord.symm
    MeromorphicAt (fun z => immersionComplexCoefficient Y z 2) 0 →
    ∀ T : ℝ, (∃ C : ℝ, 0≤C ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ), Real.log ‖immersionGaussMap Y z‖=T → |chartGaussianCurvature Y z|≤C) →
    MeromorphicAt (immersionGaussLogDerivative Y) 0 := by
  let _ := S
  let _ := hS.1
  intro E hE
  let F := fun x : M => WithLp.ofLp (x : E3)
  let Y := F ∘ E.coord.symm
  intro _ hh T curvature
  obtain ⟨target0,_,_,_,_⟩:=raw_annular_horizontal_chart_data hM normal hS E hE
  have vert:paperChartDirectionalHeight N E.coord e3 =ᶠ[𝓝[≠](0:ℂ)] fun z=>immersionComplexCoefficient Y z 2:=by
    filter_upwards [target0] with z hz
    have eq:=paper_chart_directional_height_actual hM hS normal.continuous normal.unit E.coord hE z hz e3
    simpa [e3,coordinateToEuclidean,Fin.sum_univ_three,Y,F] using eq
  have en:e3≠0:=fun h=>by have eq:=congrArg (fun v:E3=>v 2) h;norm_num [e3,coordinateToEuclidean] at eq
  obtain ⟨d,dn,ord⟩:=every_possible_meromorphic_height_axis_has_a_true_pole_and_is_unique_across_all_actual_end_charts hM normal hS E hE e3 en (hh.congr vert.symm)
  let k:=(-d-2).toNat
  have de:d=(-(k+2:ℕ):ℤ):=by dsimp [k];omega
  have ho:meromorphicOrderAt (fun z=>immersionComplexCoefficient Y z 2) 0=((-(k+2:ℕ):ℤ):WithTop ℤ):=(meromorphicOrderAt_congr vert).symm.trans ((ord E hE).2.1.trans (by rw [de]))
  obtain ⟨C₀,cpos,bound⟩ := curvature
  have charts : ∀ d∈atlas ℂ M,HarmonicImmersionChart F d := by
    intro d hd w hw
    obtain ⟨reg,harm⟩ := paper_induced_atlas_harmonic hM hS normal.continuous normal.unit d hd
    exact ⟨fun i => (harm w hw).1.comp_CLM (ContinuousLinearMap.proj i),(harm w hw).2,(reg w hw).2⟩
  have never : ∀ᶠ z in 𝓝[≠] (0:ℂ), immersionComplexCoefficient Y z 2 ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hh).mp (by rw [ho]; norm_num)
  have he := harmonic_immersion_chart_maximal charts hE
  have rs : RegularImmersionChart F E.coord := by
    intro z hz
    have q := he z hz
    exact ⟨(analyticAt_pi_iff.mpr (fun j => _root_.HarmonicAt.analyticAt (q.1 j))).contDiffAt,q.2.2⟩
  have area {z : ℂ} (hz : z∈E.coord.target) : coordinateMeanCurvature Y z=0 := by
    have q := he z hz
    have ha := spatial_harmonic_of_coordinates q.1
    have ⟨a,b⟩ := (conformalCoordinateDerivatives_iff_dot ((rs z hz).1.differentiableAt (by norm_num))).mp q.2.1
    exact conformal_harmonic_coordinate_mean_curvature_zero ha rfl a.symm b
  have target : E.coord.target ∈ 𝓝[≠] (0:ℂ) := by
    rw [E.target_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  have regular : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℝ Y z ∧ ConformalCoordinateDerivatives Y z := by
    filter_upwards [target] with z hz
    exact ⟨(rs z hz).1.differentiableAt (by norm_num),(he z hz).2.1⟩
  have shape : ∀ᶠ z in 𝓝[≠] (0:ℂ), Real.log ‖immersionGaussMap Y z‖=T → ‖fderiv ℝ (euclideanUnitChartNormal Y) z 1‖≤
      Real.sqrt C₀*‖coordinateToEuclidean (fderiv ℝ Y z 1)‖ := by
    filter_upwards [target,bound] with z hz hb
    exact fun high => minimal_gaussian_bound_implies_shape_bound rs hz (area hz) cpos (hb high) 1
  have ag : ∀ᶠ z in 𝓝[≠] (0:ℂ), AnalyticAt ℂ (immersionGaussMap Y) z := by
    filter_upwards [target,never] with z hz non
    have r := he z hz
    apply nullGauss_analyticAt_of_height _ (immersionComplexCoefficient_null r.2.1) non
    exact fun i => scalarComplexCoefficient_analyticAt (r.1 i)
  exact chart_meromorphic_log_derivative_of_polynomial_height Y regular ag hh k ho (Real.sqrt_nonneg _) shape

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_meromorphic_physical_height_and_bounded_curvature_on_one_gauss_latitude_force_the_actual_logarithmic_gauss_differential_to_extend_meromorphically

