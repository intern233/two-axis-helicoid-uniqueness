import TwoAxisHelicoid.IntrinsicJacobiPullback
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Measure.OpenSubtypeVolume

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Measure

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : SigmaCompactSpace U := by
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact ℂ M
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ,ℂ)
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  infer_instance

omit [SigmaCompactSpace M] in
/-- The actual intrinsic gradient norm is unchanged by restriction to
an open submanifold. -/
theorem normGradSqFun_restrictOpen
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (U : TopologicalSpace.Opens M)
    {f : M → ℝ} (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f) (x : U) :
    normGradSqFun (g.restrictOpen U) (f ∘ Subtype.val) x=normGradSqFun g f (x:M) := by
  apply normGradSqFun_eq_of_pullback_inner (g.restrictOpen U) g (Subtype.val : U → M) x
    ((contMDiff_subtype_val (I := 𝓘(ℝ,ℂ)) (n := ∞)).mdifferentiableAt (by simp))
  · intro v w
    simp only [mfderiv_subtype_val_apply,SmoothRiemannianMetric.restrictOpen_inner]
  · rw [mfderiv_subtype_val]
    exact fun v => ⟨v,rfl⟩
  · exact smooth.mdifferentiableAt (by simp)

/-- Exact agreement of actual Jacobi energies for a test supported in
an open submanifold, including the canonical Riemannian measure. -/
theorem intrinsicJacobiEnergy_restrictOpen
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (U : TopologicalSpace.Opens M) (V : M → ℝ)
    {f : M → ℝ} (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f)
    (support : tsupport f⊆U) :
    intrinsicJacobiEnergy (g.restrictOpen U) (V ∘ Subtype.val) (f ∘ Subtype.val)=
      intrinsicJacobiEnergy g V f := by
  unfold intrinsicJacobiEnergy
  simp_rw [normGradSqFun_restrictOpen g U smooth]
  have embedding : MeasurableEmbedding (Subtype.val : U → M) :=
    U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel U)
  have integral := embedding.integral_map
    (μ := riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := U) (g.restrictOpen U))
    (fun x => normGradSqFun g f x-V x*f x^2)
  rw [riemannianVolumeMeasure_map_restrictOpen g U] at integral
  change (∫ x : U,normGradSqFun g f (x:M)-V (x:M)*f (x:M)^2
    ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := U) (g.restrictOpen U))=_
  rw [←integral]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have outside : x∉tsupport f := fun h => hx (support h)
  have germ : f=ᶠ[𝓝 x] fun _ => (0:ℝ) := notMem_tsupport_iff_eventuallyEq.mp outside
  have derivative : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) f x=0 := by
    simpa only [mfderiv_const,ContinuousLinearMap.comp_zero] using
      germ.mfderiv_eq (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,ℝ))
  rw [normGradSqFun_eq_zero_iff.mpr derivative,image_eq_zero_of_notMem_tsupport outside]
  simp only [zero_pow (by decide : 2≠0),mul_zero,sub_zero]

/-- Intrinsic Jacobi stability is inherited by every open submanifold.
Compact tests are genuinely extended by zero, and their smoothness,
compact support and unchanged energy are proved. -/
theorem intrinsic_jacobi_stability_restrictOpen
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (U : TopologicalSpace.Opens M) (V : M → ℝ)
    (stable : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g V f)
    {φ : U → ℝ} (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ φ)
    (compact : HasCompactSupport φ) :
    0 ≤ intrinsicJacobiEnergy (g.restrictOpen U) (V ∘ Subtype.val) φ := by
  let f : M → ℝ := (Subtype.val : U → M).extend φ 0
  have smoothF : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f := ContMDiff.extend_zero compact smooth
  have compactF : HasCompactSupport f := compact.extend_zero continuous_subtype_val
  have support : tsupport f⊆U :=
    (compact.tsupport_extend_zero_subset continuous_subtype_val).trans (Subtype.coe_image_subset _ _)
  have same : f ∘ Subtype.val=φ := Function.extend_comp Subtype.val_injective φ 0
  have inequality := stable f smoothF compactF
  rw [←intrinsicJacobiEnergy_restrictOpen g U V smoothF support,same] at inequality
  exact inequality

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.intrinsic_jacobi_stability_restrictOpen
