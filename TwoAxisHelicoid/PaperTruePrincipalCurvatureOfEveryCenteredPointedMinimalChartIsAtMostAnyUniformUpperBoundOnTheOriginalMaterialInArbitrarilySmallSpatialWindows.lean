import TwoAxisHelicoid.PaperTheSharpNormalSpeedOnTheSameLimitingAnalyticMinimalChartIsBoundedByEveryUpperCurvatureBoundOnAllActualOriginalMaterialInAnySpatialNeighborhood
import TwoAxisHelicoid.LocalMinimalCurvatureTransport
import TwoAxisHelicoid.ConformalMinimalHarmonic
import TwoAxisHelicoid.HarmonicChartUnitNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold
open scoped Topology RealInnerProductSpace ContDiff Manifold Matrix

/-- The true principal curvature at the center of a limiting harmonic conformal chart,
computed from its first and second fundamental forms, is no greater than a uniform
curvature bound on original material in any neighborhood of that point. -/
theorem CenteredOriginalLimitDisk.principal_curvature_le_any_upper_bound_on_original_material_in_one_spatial_window
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}
    (Q:CenteredOriginalLimitDisk s q b l)(bp:∀i,0<b i){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {G:ℂ→E3}(cont:ContinuousAt G 0)(label:∀z∈ball (0:ℂ) Q.radius,
      Tendsto (fun i=>N (coordinateToEuclidean (s.position (Q.parameter i z)))) (l:Filter ℕ) (𝓝 (G z)))
    {R C:ℝ}(rp:0<R)(cp:0≤C)
    (control:∀ᶠ i in (l:Filter ℕ),∀w:s.carrier,
      dist (coordinateToEuclidean (centeredCurvatureDilation s.position (q i) (b i) w)) (coordinateToEuclidean (Q.position 0))<R →
      surfaceCurvatureScale (fun t=>b i • s.position t) w≤C):
    chartCurvatureScale Q.position 0≤C:=by
  let D:=ball (0:ℂ) Q.radius
  let J:=euclideanUnitChartNormal Q.position
  let e:OpenPartialHomeomorph ℂ ℂ:=(Homeomorph.refl ℂ).toOpenPartialHomeomorph
  have zero:(0:ℂ)∈D:=mem_ball_self Q.positive
  have good(z:ℂ)(hz:z∈D):ContDiffAt ℝ ∞ Q.position z ∧ Injective (fderiv ℝ Q.position z):=⟨(Q.analytic z hz).contDiffAt,Q.regular z hz⟩
  have ju(z:ℂ)(hz:z∈D):‖J z‖=1:=euclideanUnitChartNormal_unit (Q.regular z hz)
  have gu(z:ℂ)(hz:z∈D):‖G z‖=1:=by
    apply tendsto_nhds_unique (label z hz).norm
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun i=>(normal.unit _ (mem_range_self (Q.parameter i z))).symm)
  have alt:∀ᶠ z in 𝓝 (0:ℂ),G z=J z ∨ G z= -J z:=by
    filter_upwards [isOpen_ball.mem_nhds zero] with z hz
    let T:=coordinateToEuclidean.comp (fderiv ℝ Q.position z)
    have pn(v:ℂ):inner ℝ (T v) (J z)=0:=(chartEuclideanTangent_iff_unitNormal (F:=Q.position) (e:=e) (Q.regular z hz) _).mp ⟨v,rfl⟩
    have pm(v:ℂ):inner ℝ (T v) (G z)=0:=Q.centered_derivative_perpendicular bp normal hz (label z hz) v
    exact regular_plane_unit_normal_choices (surfaceCartesianEquiv.symm.injective.comp (Q.regular z hz)) (ju z hz) (gu z hz) pn pm
  have js:ContDiffAt ℝ 1 J 0:=euclideanUnitChartNormal_contDiffAt ((good 0 zero).1.of_le (by norm_num)) (good 0 zero).2
  have nz:J 0≠0:=norm_ne_zero_iff.mp ((ju 0 zero).trans_ne one_ne_zero)
  have datum:=harmonicChartNormal_data (Q.analytic 0 zero) (Q.conformal 0 zero) (Q.regular 0 zero)
  have mean:coordinateMeanCurvature Q.position 0=0:=by
    rw [conformal_coordinate_mean_curvature_formula datum.2.1.ne' rfl datum.2.2.1.symm datum.2.2.2.1,(Q.harmonic 0 zero).2.eq_of_nhds]
    simp
  have length:=local_minimal_normal_derivative_length isOpen_ball good zero mean (1:ℂ)
  let V:=coordinateToEuclidean (fderiv ℝ Q.position 0 1)
  have speed:0<‖V‖:=by
    apply norm_pos_iff.mpr
    intro v0
    have h:fderiv ℝ Q.position 0 1=fderiv ℝ Q.position 0 0:=by
      have recovered:=congrArg surfaceCartesianEquiv v0
      change surfaceCartesianEquiv (coordinateToEuclidean _) = surfaceCartesianEquiv 0 at recovered
      simpa only [surfaceCartesian_toEuclidean,map_zero] using recovered
    exact one_ne_zero ((Q.regular 0 zero) h)
  have jd:HasFDerivAt J (fderiv ℝ J 0) 0:=js.differentiableAt_one.hasFDerivAt
  have gd:‖fderiv ℝ G 0 1‖=‖fderiv ℝ J 0 1‖ ∧ DifferentiableAt ℝ G 0:=by
    rcases continuous_sign_choice_germ cont js.continuousAt nz alt with same|opposite
    · exact ⟨congrArg (fun f:ℂ→L[ℝ]E3=>‖f 1‖) same.fderiv_eq,jd.differentiableAt.congr_of_eventuallyEq same⟩
    · refine ⟨?_,jd.neg.differentiableAt.congr_of_eventuallyEq opposite⟩
      rw [opposite.fderiv_eq,jd.fun_neg.fderiv]
      exact norm_neg _
  have line:HasDerivAt (fun t:ℝ=>t • (1:ℂ)) (1:ℂ) 0:=by simpa only [id_eq,one_smul] using (hasDerivAt_id (0:ℝ)).smul_const (1:ℂ)
  have der:HasDerivAt (fun t:ℝ=>G (t • (1:ℂ))) (fderiv ℝ G 0 1) 0:=by
    simpa only [zero_smul,comp_def] using gd.2.hasFDerivAt.comp_hasDerivAt_of_eq 0 line (zero_smul ℝ (1:ℂ)).symm
  have bound:=Q.limiting_signed_normal_speed_le_original_curvature_bound_times_true_physical_speed bp normal label rp cp control 1 der
  change ‖fderiv ℝ G 0 1‖≤C*‖V‖ at bound
  rw [gd.1] at bound
  change ‖fderiv ℝ J 0 1‖=chartCurvatureScale Q.position 0*‖V‖ at length
  exact (mul_le_mul_iff_left₀ speed).mp (length ▸ bound)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalLimitDisk.principal_curvature_le_any_upper_bound_on_original_material_in_one_spatial_window

