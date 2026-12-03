import TwoAxisHelicoid.PaperNoncompactPotentialCutoffGreen

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter MeasureTheory Manifold
open scoped Manifold Topology ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
local instance instMeasurableSpace_PaperIntrinsicShellGreenBound : MeasurableSpace M := borel M
local instance instBorelSpace_PaperIntrinsicShellGreenBound : BorelSpace M := ⟨rfl⟩

/-- A bound on the derivative of a physical cutoff in its transition
annulus bounds the total Laplacian on the region on which it equals one.
The intrinsic Laplacian, gradient and measure are all from the same metric. -/
theorem cutoff_shell_bounds_positive_laplacian (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {f h : M → ℝ} (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f)
    (hh : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ h) (fc : HasCompactSupport f)
    {K B : Set M} (compact : IsCompact K) (shell : IsCompact B)
    (one : ∀ p ∈ K, f p = 1) (pos : ∀ p, 0 ≤ f p)
    (source : ∀ p, 0 ≤ ΔG (I:=𝓘(ℝ,ℂ)) g ⟨h,hh⟩ p) (C : ℝ)
    (bound : ∀ p, -(tangentSectionAction (I:=𝓘(ℝ,ℂ)) (gradG g ⟨h,hh⟩) f p) ≤
      B.indicator (fun _ => C) p) :
    ∫ p in K, ΔG (I:=𝓘(ℝ,ℂ)) g ⟨h,hh⟩ p ∂(riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=M) g) ≤
      (riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=M) g).real B * C := by
  classical
  let μ := riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=M) g
  let X := gradG (I:=𝓘(ℝ,ℂ)) g ⟨h,hh⟩
  let D := divergenceG (I:=𝓘(ℝ,ℂ)) g X
  let A := tangentSectionAction (I:=𝓘(ℝ,ℂ)) X f
  let _ : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I:=𝓘(ℝ,ℂ)) (M:=M) g
  have dcont : Continuous D := (divergence_g_contMDiff g X).continuous
  have w : Integrable (fun p=>f p*D p) μ :=
    (hf.continuous.mul dcont).integrable_of_hasCompactSupport fc.mul_right
  have iK := (dcont.continuousOn.integrableOn_compact compact (μ:=μ)).integrable_indicator compact.isClosed.measurableSet
  have iB : Integrable (B.indicator (fun _ : M => C)) μ :=
    ((continuous_const : Continuous (fun _ : M => C)).continuousOn.integrableOn_compact shell).integrable_indicator shell.isClosed.measurableSet
  have acont : Continuous A := (tangentSectionAction_contMDiff X hf).continuous
  have ac : HasCompactSupport A := by
    apply HasCompactSupport.intro fc
    intro x hx
    change mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) f x (X x)=0
    have germ:f =ᶠ[𝓝 x] (fun _=>0) := notMem_tsupport_iff_eventuallyEq.mp hx
    rw [germ.mfderiv_eq]
    simp
  have ai := acont.integrable_of_hasCompactSupport (μ:=μ) ac
  have gw := compact_multiplier_gradient_test g hf hh fc
  change (∫ p in K, D p ∂μ) ≤ μ.real B*C
  calc
    _ = ∫ p, K.indicator D p ∂μ := (integral_indicator compact.isClosed.measurableSet).symm
    _ ≤ ∫ p, f p*D p ∂μ := integral_mono iK w (fun p=>by
      by_cases hp:p∈K
      · simp only [indicator_of_mem hp,one p hp,one_mul,le_refl]
      · rw [indicator_of_notMem hp];exact mul_nonneg (pos p) (source p))
    _ = ∫ p, -A p ∂μ := by rw [integral_neg];exact gw
    _ ≤ ∫ p, B.indicator (fun _=>C) p ∂μ := integral_mono ai.neg iB bound
    _ = _ := by rw [integral_indicator shell.isClosed.measurableSet,setIntegral_const,smul_eq_mul]

end TwoAxisHelicoid.Paper
