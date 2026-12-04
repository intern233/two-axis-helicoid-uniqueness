import TwoAxisHelicoid.PaperUniformPointwiseJetCalculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped ContDiff Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The spatial derivative of a genuine inverse germ equals the inverse
matrix of the forward derivative throughout a neighborhood. -/
theorem fderiv_inverse_germ {f : E→F} {g : F→E} {a : E} {b : F}
    (gb : g b = a) (sf : ContDiffAt ℝ ∞ f a) (sg : ContDiffAt ℝ ∞ g b)
    (left : (g ∘ f) =ᶠ[𝓝 a] id) (right : (f ∘ g) =ᶠ[𝓝 b] id) :
    fderiv ℝ g =ᶠ[𝓝 b] ContinuousLinearMap.inverse ∘ (fderiv ℝ f ∘ g) := by
  have tg : Tendsto g (𝓝 b) (𝓝 a) := gb ▸ sg.continuousAt.tendsto
  have hf := (sf.of_le (show (1:ℕ∞ω)≤∞ by simp)).eventually (by simp)
  have hg := (sg.of_le (show (1:ℕ∞ω)≤∞ by simp)).eventually (by simp)
  filter_upwards [tg.eventually hf,hg,tg.eventually left.eventuallyEq_nhds,right.eventuallyEq_nhds,right]
    with y fy gy hleft hright val
  have df := fy.differentiableAt (by simp)
  have dg := gy.differentiableAt (by simp)
  have hy : f (g y) = y := val
  have dg' : DifferentiableAt ℝ g (f (g y)) := by rwa [hy]
  have one := (hright.fderiv_eq (𝕜 := ℝ)).symm.trans (fderiv_comp y df dg)
  have two := (hleft.fderiv_eq (𝕜 := ℝ)).symm.trans (fderiv_comp (g y) dg' df)
  rw [hy] at two
  exact (ContinuousLinearMap.inverse_eq (by simpa using one.symm) (by simpa using two.symm)).symm

/-- A family of smooth Euclidean local inverses, with both inverse
identities and the exact derivative germ for later uniform estimates. -/
theorem local_inverse_with_derivative_germ [CompleteSpace E] (f : E→F) {a : E} (e : E≃L[ℝ]F)
    (s : ContDiffAt ℝ ∞ f a) (h : HasFDerivAt f (e:E→L[ℝ]F) a) :
    ∃ g : F → E, g (f a) = a ∧ ContDiffAt ℝ ∞ g (f a) ∧
      (g ∘ f) =ᶠ[𝓝 a] id ∧ (f ∘ g) =ᶠ[𝓝 (f a)] id ∧
      fderiv ℝ g =ᶠ[𝓝 (f a)] ContinuousLinearMap.inverse ∘ (fderiv ℝ f ∘ g) := by
  let g := s.localInverse h (by simp)
  have val : g (f a)=a := s.localInverse_apply_image h (by simp)
  have sg : ContDiffAt ℝ ∞ g (f a) := s.to_localInverse h (by simp)
  have st := s.hasStrictFDerivAt' h (by simp)
  have left : (g ∘ f) =ᶠ[𝓝 a] id := st.eventually_left_inverse
  have right : (f ∘ g) =ᶠ[𝓝 (f a)] id := st.eventually_right_inverse
  exact ⟨g,val,sg,left,right,fderiv_inverse_germ val s sg left right⟩

#print axioms local_inverse_with_derivative_germ
end TwoAxisHelicoid.Paper
