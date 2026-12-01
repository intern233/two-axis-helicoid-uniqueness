import TwoAxisHelicoid.IntrinsicJacobiPartialChart
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Measure.OpenSubtypeVolume

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Measure

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace ℂ M] [ChartedSpace ℂ N] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens N) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens N) : BorelSpace U := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : SigmaCompactSpace U := by
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact ℂ M
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ,ℂ)
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  infer_instance
private local instance (U : TopologicalSpace.Opens N) : SigmaCompactSpace U := by
  let : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact ℂ N
  let : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ,ℂ)
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  infer_instance

/-- A genuine partial local isometry transports canonical volume.
The source metric is the given actual surface metric, identified with
the pullback by differentiating the actual partial diffeomorphism. -/
theorem partialLocalIsometry_map_volume
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (h : SmoothRiemannianMetric 𝓘(ℝ,ℂ) N)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) M N ∞)
    {U : TopologicalSpace.Opens M} (within : (U : Set M) ⊆ Φ.source)
    (isometric : ∀ x∈U,∀ v w : TangentSpace 𝓘(ℝ,ℂ) x,g.inner x v w=
      h.inner (Φ x) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ x v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ x w)) :
    Measure.map (fun q : U => Φ q)
      (riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := U) (g.restrictOpen U))=
      (riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := N) h).restrict (Φ '' (U : Set M)) := by
  let W : TopologicalSpace.Opens N := ⟨Φ '' (U : Set M),image_opens_isOpen Φ within⟩
  let Ψ := DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo Φ within
  have metric : g.restrictOpen U=Diffeomorph.pullbackMetricCross (h.restrictOpen W) Ψ := by
    apply SmoothRiemannianMetric.ext_inner
    intro q v w
    rw [Diffeomorph.pullbackMetricCross_inner]
    change g.inner (q:M) v w=h.inner (Φ q)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Ψ q v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Ψ q w)
    rw [DifferentialGeometry.PartialDiffeomorph.mfderiv_toOpensDiffeo,
      DifferentialGeometry.PartialDiffeomorph.mfderiv_toOpensDiffeo]
    exact isometric q q.property v w
  have measurable : Measurable (fun q : U => Φ q) :=
    (continuous_subtype_val.comp Ψ.continuous).measurable
  rw [metric,riemannianVolumeMeasure_pullback_cross,
    Measure.map_map measurable Ψ.symm.continuous.measurable]
  have same : (fun q : U => Φ q) ∘ (Ψ.symm : W → U)=(Subtype.val : W → N) := by
    funext q
    exact congrArg (Subtype.val : W → N) (Ψ.apply_symm_apply q)
  rw [same]
  exact riemannianVolumeMeasure_map_restrictOpen h W

theorem partialLocalIsometry_integral
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (h : SmoothRiemannianMetric 𝓘(ℝ,ℂ) N)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) M N ∞)
    {U : TopologicalSpace.Opens M} (within : (U : Set M) ⊆ Φ.source)
    (isometric : ∀ x∈U,∀ v w : TangentSpace 𝓘(ℝ,ℂ) x,g.inner x v w=
      h.inner (Φ x) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ x v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ x w))
    (k : N → ℝ) :
    (∫ y in Φ '' (U : Set M),k y ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := N) h)=
      ∫ x in (U : Set M),k (Φ x) ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g := by
  let W : TopologicalSpace.Opens N := ⟨Φ '' (U : Set M),image_opens_isOpen Φ within⟩
  let Ψ := DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo Φ within
  have embedding : MeasurableEmbedding (fun q : U => Φ q) :=
    (W.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel W)).comp
      Ψ.toHomeomorph.isClosedEmbedding.measurableEmbedding
  have first := embedding.integral_map
    (μ := riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := U) (g.restrictOpen U)) k
  rw [partialLocalIsometry_map_volume g h Φ within isometric] at first
  have inclusion : MeasurableEmbedding (Subtype.val : U → M) :=
    U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel U)
  have second := inclusion.integral_map
    (μ := riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := U) (g.restrictOpen U)) (fun x => k (Φ x))
  rw [riemannianVolumeMeasure_map_restrictOpen g U] at second
  exact first.trans second.symm

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.partialLocalIsometry_map_volume
#print axioms TwoAxisHelicoid.partialLocalIsometry_integral
