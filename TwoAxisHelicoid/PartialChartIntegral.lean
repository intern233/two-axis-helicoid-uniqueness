import TwoAxisHelicoid.IntrinsicJacobiPartialChart
import TwoAxisHelicoid.PlanarOpenMetricIntegral

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Measure

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens ℂ) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens ℂ) : BorelSpace U := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : SigmaCompactSpace U := by
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact ℂ M
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ,ℂ)
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  infer_instance
private local instance (U : TopologicalSpace.Opens ℂ) : SigmaCompactSpace U := by
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  infer_instance

/-- The canonical measure of an actual chart metric maps to the
restriction of the surface's canonical Riemannian volume. -/
theorem partialChartMetric_map_volume
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    {U : TopologicalSpace.Opens ℂ} (within : (U : Set ℂ) ⊆ Φ.source) :
    Measure.map (fun q : U => Φ q)
      (riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := U) (partialChartMetric g Φ within)) =
      (riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g).restrict (Φ '' (U : Set ℂ)) := by
  let W : TopologicalSpace.Opens M := ⟨Φ '' (U : Set ℂ),image_opens_isOpen Φ within⟩
  let Ψ := DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo Φ within
  have chartMeasurable : Measurable (fun q : U => Φ q) :=
    (continuous_subtype_val.comp Ψ.continuous).measurable
  change Measure.map (fun q : U => Φ q)
    (riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := U)
      (Diffeomorph.pullbackMetricCross (g.restrictOpen W) Ψ)) = _
  rw [riemannianVolumeMeasure_pullback_cross,
    Measure.map_map chartMeasurable Ψ.symm.continuous.measurable]
  have same : (fun q : U => Φ q) ∘ (Ψ.symm : W → U) = (Subtype.val : W → M) := by
    funext q
    exact congrArg (Subtype.val : W → M) (Ψ.apply_symm_apply q)
  rw [same]
  exact riemannianVolumeMeasure_map_restrictOpen g W

/-- Integration over a chart image agrees with integration in the
actual pullback metric. No integral or measure is assumed as chart data. -/
theorem partialChartMetric_setIntegral
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    {U : TopologicalSpace.Opens ℂ} (within : (U : Set ℂ) ⊆ Φ.source)
    (f : M → ℝ) {A : Set ℂ} (inside : A ⊆ U) :
    (∫ p in Φ '' A,f p ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) =
      ∫ q in (Subtype.val : U → ℂ) ⁻¹' A,f (Φ q)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := U) (partialChartMetric g Φ within) := by
  let W : TopologicalSpace.Opens M := ⟨Φ '' (U : Set ℂ),image_opens_isOpen Φ within⟩
  let Ψ := DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo Φ within
  have embedding : MeasurableEmbedding (fun q : U => Φ q) :=
    (W.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel W)).comp
      Ψ.toHomeomorph.isClosedEmbedding.measurableEmbedding
  have preimage : (fun q : U => Φ q) ⁻¹' (Φ '' A) =
      (Subtype.val : U → ℂ) ⁻¹' A := by
    ext q
    constructor
    · rintro ⟨z,hz,heq⟩
      have eq : z = (q : ℂ) := Φ.injOn (within (inside hz)) (within q.property) heq
      change (q : ℂ) ∈ A
      rwa [←eq]
    · intro hq
      exact ⟨q,hq,rfl⟩
  have transport := embedding.setIntegral_map
    (μ := riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := U) (partialChartMetric g Φ within))
    f (Φ '' A)
  rw [partialChartMetric_map_volume g Φ within,
    Measure.restrict_restrict_of_subset (image_mono inside),preimage] at transport
  exact transport

/-- An integral over an actual surface patch can be evaluated in any
smooth planar extension agreeing with the actual pullback metric. -/
theorem partialChart_planar_setIntegral
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    {U : TopologicalSpace.Opens ℂ} (within : (U : Set ℂ) ⊆ Φ.source)
    (h : SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ)
    (same : ∀ (q : U) (v w : ℂ),h.inner (q:ℂ) v w =
      g.inner (Φ q) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (q:ℂ) v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (q:ℂ) w))
    (f : M → ℝ) {A : Set ℂ} (measurableA : MeasurableSet A) (inside : A ⊆ U) :
    (∫ p in Φ '' A,f p ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) =
      ∫ z in A,metricCartesianAreaDensity (planarMetricCoefficients h) z*f (Φ z) := by
  rw [partialChartMetric_setIntegral g Φ within f inside]
  exact planar_open_metric_setIntegral U (partialChartMetric g Φ within) h
    (fun q v w => (partialChartMetric_inner g Φ within q v w).trans (same q v w).symm)
    (f ∘ Φ) measurableA inside

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.partialChart_planar_setIntegral
