import TwoAxisHelicoid.PaperCompactParameterTestExtension
import TwoAxisHelicoid.PaperCompactPhysicalChartIntegral
import TwoAxisHelicoid.PaperConformalChartGreenFlux

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter MeasureTheory Manifold Complex
open scoped Manifold Topology ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
local instance instMeasurableSpace_PaperIntrinsicParameterWeakLaplacian : MeasurableSpace M := borel M
local instance instBorelSpace_PaperIntrinsicParameterWeakLaplacian : BorelSpace M := ⟨rfl⟩

/-- Intrinsic Green identity read in one genuine conformal disk of the original
surface. All terms are in the same Lebesgue measure, including the two slope terms. -/
theorem intrinsic_parameter_weak_laplacian (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (q:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞) (scale:ℂ→ℝ)
    (pos:∀ z∈q.source,0 ≤ scale z)
    (onto:∀ z∈q.source,Surjective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) q z))
    (gram:∀ z∈q.source,∀ v w:ℂ, g.inner (q z)
      ((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) q z) v) ((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) q z) w)=scale z*inner ℝ v w)
    {h:M→ℝ} (hh:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ h)
    {φ:ℂ→ℝ} (sf:ContDiff ℝ ∞ φ) (cf:HasCompactSupport φ) (sub:tsupport φ⊆q.source):
    ∫ z,φ z*(scale z * ΔG (I:=𝓘(ℝ,ℂ)) g ⟨h,hh⟩ (q z)) +
      (planePartial 1 φ z*planePartial 1 (h ∘ q) z + planePartial I φ z*planePartial I (h ∘ q) z) = 0 := by
  let B:=tsupport φ
  let μ:=riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=M) g
  let _ : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I:=𝓘(ℝ,ℂ)) (M:=M) g
  obtain ⟨ψ,sm,cp,ss,eq⟩:=compact_parameter_test_extension q sf cf sub
  let X:=gradG (I:=𝓘(ℝ,ℂ)) g ⟨h,hh⟩
  let D:=divergenceG (I:=𝓘(ℝ,ℂ)) g X
  let A:=tangentSectionAction (I:=𝓘(ℝ,ℂ)) X ψ
  let J:=fun p=>ψ p*D p + A p
  have dct:Continuous D:=(divergence_g_contMDiff g X).continuous
  have act:Continuous A:=(tangentSectionAction_contMDiff X sm).continuous
  have jc:Continuous J:=(sm.continuous.mul dct).add act
  have off (p:M) (hp:p∉tsupport ψ):A p=0:=by
    change mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ψ p (X p)=0
    have germ : ψ =ᶠ[𝓝 p] (fun _=>0) := notMem_tsupport_iff_eventuallyEq.mp hp
    rw [germ.mfderiv_eq]
    simp
  have ac:HasCompactSupport A:=HasCompactSupport.intro cp off
  have integ:(∫ p,J p ∂μ)=0:=by
    rw [show (∫ p,J p ∂μ)=(∫ p,ψ p*D p ∂μ)+(∫ p,A p ∂μ) from
      integral_add ((sm.continuous.mul dct).integrable_of_hasCompactSupport cp.mul_right)
        (act.integrable_of_hasCompactSupport ac)]
    have gr:=compact_multiplier_gradient_test g sm hh cp
    change (∫ p,ψ p*D p ∂μ)= -(∫ p,A p ∂μ) at gr
    rw [gr,neg_add_cancel]
  have rest:(∫ p in q '' B,J p ∂μ)=0:=by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero,integ]
    intro p hp
    have out:p∉tsupport ψ:=fun hmem=>hp (ss hmem)
    simp [J,image_eq_zero_of_notMem_tsupport out,off p out]
  have chart:=compact_physical_conformal_chart_integral g q cf sub J jc scale (fun z hz=>pos z (sub hz)) (fun z hz=>gram z (sub hz))
  rw [chart] at rest
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=B)]
  · apply Eq.trans _ rest
    apply setIntegral_congr_fun cf.isClosed.measurableSet
    intro z hz
    have i:=sub hz
    have ψeq:(ψ ∘ q)=ᶠ[𝓝 z]φ:=eq.eventuallyEq_of_mem (q.open_source.mem_nhds i)
    have flux:=conformal_parameter_weighted_green_flux g sm hh q z
      (q.contMDiffOn_toFun.mdifferentiableOn (by simp) z i |>.mdifferentiableAt (q.open_source.mem_nhds i))
      (onto z i) (scale z) (gram z i)
    change scale z*A (q z)=_ at flux
    have der(v:ℂ):planePartial v (ψ ∘ q) z=planePartial v φ z:=congrArg (fun L:ℂ→L[ℝ]ℝ=>L v) ψeq.fderiv_eq
    rw [der,der] at flux
    change φ z*(scale z*D (q z))+_=scale z*(ψ (q z)*D (q z)+A (q z))
    rw [mul_add,flux,show ψ (q z)=φ z from eq i]
    ring
  · intro z out
    simp [planePartial,image_eq_zero_of_notMem_tsupport out,fderiv_of_notMem_tsupport ℝ out]

end TwoAxisHelicoid.Paper
