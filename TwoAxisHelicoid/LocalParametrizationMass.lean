import TwoAxisHelicoid.LocalIsometryMassDomination
import TwoAxisHelicoid.BallChartIntrinsicStability
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.LocalDiffeomorph.Open

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold MeasureTheory Metric
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private local instance (U : TopologicalSpace.Opens ℂ) : SigmaCompactSpace U := by
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  infer_instance

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens ℂ) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens ℂ) : BorelSpace U := ⟨rfl⟩
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Measure

/-- Target mass is bounded by the actual weighted coordinate area of
an arbitrary local parametrization. The canonical measure and all
multiplicities are accounted for without an injectivity hypothesis. -/
theorem local_parametrization_mass_domination
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {V : M → ℝ} (continuousV : Continuous V)
    (nonnegativeV : ∀ x,0≤V x)
    {F : ℂ → M} {R : ℝ} (positiveR : 0<R)
    (localF : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F (ball (0:ℂ) (3*R)))
    {u : ℂ → ℝ} (continuousU : Continuous u) (compact : HasCompactSupport u)
    (nonnegativeU : ∀ z,0≤u z) (support : tsupport u⊆ball (0:ℂ) R)
    {A : Set M} (measurableA : @MeasurableSet M (borel M) A)
    (covered : ∀ y∈A,∃ z∈ball (0:ℂ) R,F z=y ∧ 1≤u z) :
    (∫ y in A,V y ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
      (I := 𝓘(ℝ,ℂ)) (M := M) g)≤
      ∫ z : ℂ,V (F z)*u z*metricCartesianAreaDensity (pullbackMetricCoefficients g F) z := by
  let b := pullbackMetricCoefficients g F
  have smoothB : ContDiffOn ℝ ∞ b (ball (0:ℂ) (3*R)) :=
    contDiffOn_pullback_metric_coefficients g isOpen_ball localF.contMDiffOn
  have symmetric (z : ℂ) (_ : z∈ball (0:ℂ) (3*R)) (v w : ℂ) : b z v w=b z w v := g.symm _ _ _
  have positive (z : ℂ) (hz : z∈ball (0:ℂ) (3*R)) (v : ℂ) (hv : v≠0) : 0<b z v v :=
    pullbackMetricCoefficients_pos g ((localF ⟨z,hz⟩).mfderivToContinuousLinearEquiv (by simp)).injective hv
  let c := radialMetricExtension b R
  obtain ⟨h,coefficients⟩ := exists_planar_metric_of_coefficients c
    (radialMetricExtension_smooth positiveR smoothB)
    (radialMetricExtension_symmetric positiveR symmetric)
    (radialMetricExtension_positive positiveR positive)
  let U : TopologicalSpace.Opens ℂ := ⟨ball (0:ℂ) R,isOpen_ball⟩
  have localU : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F U :=
    fun x => localF ⟨x,ball_subset_ball (by linarith : R≤3*R) x.property⟩
  have derivative (x : U) :
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (fun z : U => F z) x=mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F (x:ℂ) := by
    have chain := mfderiv_comp x ((localU x).contMDiffAt.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I := 𝓘(ℝ,ℂ)) (n := ∞)).mdifferentiableAt (by simp))
    rw [mfderiv_subtype_val] at chain
    exact chain.trans (by ext v; rfl)
  have same (x : U) (v w : TangentSpace 𝓘(ℝ,ℂ) x) :
      (h.restrictOpen U).inner x v w=g.inner (F x)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (fun z : U => F z) x v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (fun z : U => F z) x w) := by
    rw [derivative,SmoothRiemannianMetric.restrictOpen_inner]
    exact (coefficients x v w).trans (congrArg (fun B => B v w)
      (radialMetricExtension_eq_on_inner b positiveR (mem_ball_zero_iff.mp x.property).le))
  have weightContinuous : Continuous (fun x : U => u x) := continuousU.comp continuous_subtype_val
  have weightCompact := compactSupport_restrict_to_containing_open U compact support
  have coverage (y : M) (hy : y∈A) : ∃ x : U,F x=y ∧ 1≤u x := by
    obtain ⟨z,hz,equal,weight⟩ := covered y hy
    exact ⟨⟨z,hz⟩,equal,weight⟩
  have mass := local_isometry_mass_domination (h.restrictOpen U) g
    (isLocalDiffeomorph_restrict_open U localU) same continuousV nonnegativeV
    weightContinuous weightCompact (fun x => nonnegativeU x) measurableA coverage
  have embedding : MeasurableEmbedding (Subtype.val : U → ℂ) :=
    U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel U)
  have transported := embedding.integral_map
    (μ := riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := U) (h.restrictOpen U))
    (fun z => V (F z)*u z)
  rw [riemannianVolumeMeasure_map_restrictOpen h U] at transported
  have whole : (∫ z in (U : Set ℂ),V (F z)*u z
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := ℂ) h)=
      ∫ z,V (F z)*u z ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := ℂ) h := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z outside
    have zero : u z=0 := image_eq_zero_of_notMem_tsupport (fun hz => outside (support hz))
    rw [zero,mul_zero]
  rw [←transported,whole,planar_riemannian_integral] at mass
  have agreement : (∫ z : ℂ,metricCartesianAreaDensity (planarMetricCoefficients h) z*(V (F z)*u z))=
      ∫ z : ℂ,V (F z)*u z*metricCartesianAreaDensity b z := by
    apply integral_congr_ae
    filter_upwards with z
    by_cases inside : z∈tsupport u
    · have equalB : planarMetricCoefficients h z=b z := by
        ext v w
        exact (coefficients z v w).trans (congrArg (fun B => B v w)
          (radialMetricExtension_eq_on_inner b positiveR (mem_ball_zero_iff.mp (support inside)).le))
      simp only [metricCartesianAreaDensity,equalB]
      ring
    · rw [image_eq_zero_of_notMem_tsupport inside]
      simp only [mul_zero,zero_mul]
  rwa [agreement] at mass

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.local_parametrization_mass_domination
