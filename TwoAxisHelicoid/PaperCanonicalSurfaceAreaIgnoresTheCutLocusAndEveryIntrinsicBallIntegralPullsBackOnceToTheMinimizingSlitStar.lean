import TwoAxisHelicoid.PaperTheExponentialMapIsInjectiveOnItsOpenMinimizingSlitStarAndTheMissingMinimizingVectorsHavePlanarMeasureZero
import TwoAxisHelicoid.PaperTheAngularJacobiDensityStopsAtTheActualCutTimeAndBoundsEachMinimizingRadialContributionByWeightedTrueGaussianCurvature
import TwoAxisHelicoid.PartialChartIntegral
import TwoAxisHelicoid.PaperActualConformalParameterAreaIdentity
set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Complex Manifold Bundle Metric Filter MeasureTheory Topology
open scoped ContDiff Manifold Topology ENNReal TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
variable {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance :MeasurableSpace M:=borel M
private local instance :BorelSpace M:=⟨rfl⟩

/-- A smooth local diffeomorphism sends every null subset of a compact
parameter region to a true surface-area null set, without injectivity. -/
theorem a_smooth_local_surface_chart_on_a_compact_parameter_set_sends_every_plane_null_subset_to_a_true_area_null_set
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M){K Z:Set ℂ}(compact:IsCompact K)
    {F:ℂ→M}(loc:∀z∈K,IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z)(sub:Z⊆K)(zero:volume Z=0):
    (riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=M) g) (F '' Z)=0:=by
  classical
  let μ:=riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=M) g
  obtain ⟨Z',zz,mz,zr⟩:=exists_measurable_superset_of_null zero
  choose D atD localEq using fun z:K=>loc z z.property
  obtain ⟨t,cover⟩:=compact.elim_finite_subcover (fun z:K=>(D z).source) (fun z=>(D z).open_source)
    (fun z hz=>mem_iUnion.mpr ⟨⟨z,hz⟩,atD ⟨z,hz⟩⟩)
  let A:=fun z:K=>Z' ∩ (D z).source
  have null(z:K):μ ((D z) '' A z)=0:=by
    let e:=D z
    let Ψ:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M 1:=
      ⟨e.toPartialEquiv,e.open_source,e.open_target,e.contMDiffOn_toFun.of_le (by simp),e.contMDiffOn_invFun.of_le (by simp)⟩
    have zm: (modelHaar (E:=ℂ)) (A z)=0:=by
      rw [Measure.isAddLeftInvariant_eq_smul (modelHaar (E:=ℂ)) volume,Measure.smul_apply]
      simp [measure_mono_null (show A z⊆Z' from inter_subset_left) zr]
    change riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=M) g (Ψ '' A z)=0
    rw [riemannianVolumeMeasure_image_param_eq g Ψ (mz.inter e.open_source.measurableSet)
      (show A z⊆Ψ.source from inter_subset_right),Measure.restrict_eq_zero.mpr zm,lintegral_zero_measure]
  apply measure_mono_null _ ((measure_biUnion_null_iff t.countable_toSet).mpr (fun i _=>null i))
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨i,hi⟩:=mem_iUnion.mp (cover (sub hz))
  obtain ⟨hit,hs⟩:=mem_iUnion.mp hi
  refine mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hit,⟨z,⟨zz hz,hs⟩,?_⟩⟩⟩
  exact (localEq i hs).symm

variable [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]
/-- Every integral over the true intrinsic metric ball is an integral in
one exponential chart. All cut parameters and the angular seam have zero
actual image area, including those with multiple minimizing geodesics. -/
theorem every_true_intrinsic_ball_integral_is_counted_once_on_the_minimizing_slit_star
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)(p:M){R:ℝ}(pos:0<R)
    (compact:∀t:ℝ,IsCompact {q|riemannianEDistOf g p q≤ENNReal.ofReal t})
    (npc:∀(x:M)(v Z:TangentSpace 𝓘(ℝ,ℂ) x),g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    (f:M→ℝ):
    (∫q in {x|riemannianEDistOf g p x<ENNReal.ofReal R},f q ∂riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=M) g)=
      ∫z in minimizingSlitStar g p R,metricCartesianAreaDensity (hadamardMetricCoefficients g p) z*f (framedExpMap g p z):=by
  let F:=framedExpMap g p
  let U:=minimizingSlitStar g p R
  let S:Set ℂ:={z|z∈ball (0:ℂ) R ∧ DiskCutFreeMinimizing g p z}
  let B:Set M:={q|riemannianEDistOf g p q<ENNReal.ofReal R}
  let μ:=riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=M) g
  obtain ⟨op,su,zr,⟨Φ,ph,src⟩,onto⟩:=
    the_exponential_map_is_a_single_injective_chart_on_its_minimizing_slit_star_and_omits_only_a_null_parameter_set g p pos (compact _) npc
  change F '' S=B at onto
  have negligible:μ (F '' (S \ U))=0:=by
    apply a_smooth_local_surface_chart_on_a_compact_parameter_set_sends_every_plane_null_subset_to_a_true_area_null_set g (isCompact_closedBall (0:ℂ) R)
    · exact fun z hz=>disk_cut_free_local_diffeo g p (compact (2*R)) npc ⟨z,closedBall_subset_ball (by linarith :R<2*R) hz⟩
    · exact fun z hz=>ball_subset_closedBall hz.1.1
    · exact zr
  have same:B=ᵐ[μ] F '' U:=by
    apply ae_eq_set.mpr
    constructor
    · apply measure_mono_null _ negligible
      rintro x ⟨hx,no⟩
      obtain ⟨z,mem,atx⟩:=(show x∈F '' S from onto.symm ▸ hx)
      exact ⟨z,⟨mem,fun inU=>no ⟨z,inU,atx⟩⟩,atx⟩
    · apply measure_mono_null _ (measure_empty (μ:=μ))
      rintro x ⟨⟨z,hz,rfl⟩,out⟩
      exact (out (onto ▸ (show F z∈F '' S from ⟨z,su hz,rfl⟩))).elim
  have data:=exponential_radial_extension_data g p pos (fun z hz=>disk_cut_free_domain g p (compact (3*R)) hz) npc
  let b:=hadamardMetricCoefficients g p
  let c:=radialMetricExtension b R
  obtain ⟨h,hh⟩:=exists_planar_metric_of_coefficients c data.1 data.2.1 data.2.2.1
  let W:TopologicalSpace.Opens ℂ:=⟨U,op⟩
  have coeff(z:ℂ)(hz:z∈U)(v w:ℂ):h.inner z v w=b z v w:=(hh z v w).trans (congrArg (fun d:ℂ→L[ℝ]ℂ→L[ℝ]ℝ=>d v w)
    (radialMetricExtension_eq_on_inner b pos (mem_ball_zero_iff.mp (su hz).1).le))
  have metric(z:W)(v w:ℂ):h.inner (z:ℂ) v w=g.inner (Φ z)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (z:ℂ) v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (z:ℂ) w):=by
    rw [ph];exact coeff z z.property v w
  change (∫q in B,f q ∂μ)=_
  rw [setIntegral_congr_set same]
  change (∫q in framedExpMap g p '' U,f q ∂μ)=_
  rw [←ph,partialChart_planar_setIntegral g Φ (show (W:Set ℂ)⊆Φ.source from src ▸ Subset.rfl) h metric f op.measurableSet Subset.rfl]
  apply setIntegral_congr_fun op.measurableSet
  intro z hz
  have eqb:planarMetricCoefficients h z=b z:=by ext v w;exact coeff z hz v w
  change metricCartesianAreaDensity (planarMetricCoefficients h) z*f (Φ z)=_
  rw [ph];congr 1
  unfold metricCartesianAreaDensity
  rw [eqb]
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.a_smooth_local_surface_chart_on_a_compact_parameter_set_sends_every_plane_null_subset_to_a_true_area_null_set
#print axioms TwoAxisHelicoid.every_true_intrinsic_ball_integral_is_counted_once_on_the_minimizing_slit_star

