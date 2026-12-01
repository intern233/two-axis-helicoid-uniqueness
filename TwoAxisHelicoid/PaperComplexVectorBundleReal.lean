import TwoAxisHelicoid.ComplexManifoldRealSmooth
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-! Scalar restriction retains the actual trivializations of a complex
vector bundle. A complex analytic bundle is smooth as a real bundle for
these same charts; this is used to compare the given and transported atlases. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Bundle Set Filter Topology
open scoped Topology ContDiff Manifold

variable {B : Type*} [TopologicalSpace B]
variable (E : B → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)]
  [∀ b,Module ℂ (E b)] [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]

abbrev complexTrivializationRealLinear (e : Trivialization ℂ (π ℂ E)) [e.IsLinear ℂ] :
    e.IsLinear ℝ where
  linear _ hb := (IsLinearMap.mk' _ (e.linear ℂ hb)).restrictScalars ℝ |>.isLinear

instance complexVectorBundleReal : VectorBundle ℝ ℂ E where
  trivialization_linear' e _ := complexTrivializationRealLinear E e
  continuousOn_coordChange' e e' _ _ := by
    let := complexTrivializationRealLinear E e
    let := complexTrivializationRealLinear E e'
    have h := (ContinuousLinearMap.restrictScalarsL ℂ ℂ ℂ ℝ ℝ).continuous.comp_continuousOn
      (VectorBundle.continuousOn_coordChange' (R:=ℂ) e e')
    apply h.congr
    intro b hb
    ext v
    exact (e.coordChangeL_apply e' hb v).trans (e.coordChangeL_apply e' hb v).symm

variable [ChartedSpace ℂ B]

theorem complex_contMDiffWithinAt_real {W M : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
    [TopologicalSpace M] [ChartedSpace ℂ M] {n : ℕ∞ω} {f : M → W} {s : Set M} {x : M}
    (h : ContMDiffWithinAt 𝓘(ℂ) 𝓘(ℂ,W) n f s x) :
    ContMDiffWithinAt 𝓘(ℝ,ℂ) 𝓘(ℝ,W) n f s x := by
  obtain ⟨hc,hd⟩ := contMDiffWithinAt_iff.mp h
  exact contMDiffWithinAt_iff.mpr ⟨hc,hd.restrict_scalars ℝ⟩

instance complexAnalyticVectorBundleReal [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] :
    ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ) where
  contMDiffOn_coordChangeL e e' _ _ := by
    have h := ContMDiffVectorBundle.contMDiffOn_coordChangeL (n:=ω) (IB:=𝓘(ℂ)) e e'
    have hr : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ →L[ℂ] ℂ) ∞
        (fun b => (e.coordChangeL ℂ e' b : ℂ →L[ℂ] ℂ)) (e.baseSet∩e'.baseSet) :=
      fun b hb => (complex_contMDiffWithinAt_real (h b hb)).of_le le_top
    have hs := (ContinuousLinearMap.restrictScalarsL ℂ ℂ ℂ ℝ ℝ).contMDiff.comp_contMDiffOn hr
    apply hs.congr
    intro b hb
    ext v
    exact (e.coordChangeL_apply e' hb v).trans (e.coordChangeL_apply e' hb v).symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.complexVectorBundleReal
#print axioms TwoAxisHelicoid.Paper.complexAnalyticVectorBundleReal
