import TwoAxisHelicoid.PaperLocalInverseDerivativeGerm
import TwoAxisHelicoid.PaperBoundedOperatorInverseJets

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped ContDiff Topology
variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Inverse charts have uniform jets at their centers as soon as the forward
charts have them and their linear inverses have a common operator norm bound.
The domain radii of the inverse charts may depend on the index. -/
theorem uniform_local_inverse_jets (f : ι → E → F) (x : ι → E) (e : ι → E ≃L[ℝ] F)
    (hf : UniformSmoothJetsAt f x) (hder : ∀ i, HasFDerivAt (f i) (e i : E→L[ℝ]F) (x i))
    {A B : ℝ} (centers : ∀ i, ‖x i‖ ≤ A) (boundedInv : ∀ i, ‖((e i).symm : F→L[ℝ]E)‖ ≤ B) :
    ∃ g : ι → F → E, UniformSmoothJetsAt g (fun i => f i (x i)) ∧
      ∀ i, g i (f i (x i)) = x i ∧ (g i ∘ f i) =ᶠ[𝓝 (x i)] id ∧
        (f i ∘ g i) =ᶠ[𝓝 (f i (x i))] id := by
  choose g val sg left right deriv using
    fun i => local_inverse_with_derivative_germ (f i) (e i) (hf.smooth i) (hder i)
  obtain ⟨K,hK⟩ := hf.fderiv.bounded_values
  have be (i : ι) : ‖(e i : E →L[ℝ] F)‖ ≤ K := by rw [←(hder i).fderiv];exact hK i
  have ji := inverse_operator_uniform_jets e be boundedInv
  let y := fun i => f i (x i)
  let inv : (E →L[ℝ] F) → (F →L[ℝ] E) := ContinuousLinearMap.inverse
  have dj : UniformSmoothJetsAt (fun i => fderiv ℝ (f i)) (fun i => g i (y i)) := by
    simpa only [y,val] using hf.fderiv
  have ij : UniformSmoothJetsAt (fun _ : ι => inv) (fun i => fderiv ℝ (f i) (g i (y i))) := by
    simpa only [y,val, (hder _).fderiv] using ji
  have jets (n : ℕ) : UniformJetsThrough n g y := by
    induction n with
    | zero =>
      refine ⟨sg, max 1 A,le_max_left _ _,fun k hk i => ?_⟩
      have hz : k=0 := by omega
      rw [hz,norm_iteratedFDeriv_zero]
      exact (val i ▸ centers i).trans (le_max_right _ _)
    | succ n ih =>
      obtain ⟨D,_,bound⟩ := (UniformJetsThrough.comp (x := y) (f := fun i => fderiv ℝ (f i) ∘ g i) (ij.through n) ((dj.through n).comp ih)).bounds
      obtain ⟨C,one,old⟩ := ih.bounds
      refine ⟨sg,max C D,one.trans (le_max_left _ _),fun k hk i => ?_⟩
      rcases Nat.le_succ_iff_eq_or_le.mp hk with rfl | hs
      · have agreement := ((deriv i).iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds
        rw [←norm_iteratedFDeriv_fderiv,agreement]
        exact (bound n le_rfl i).trans (le_max_right _ _)
      · exact (old k hs i).trans (le_max_left _ _)
  refine ⟨g,⟨sg,fun n => ?_⟩,fun i => ⟨val i,left i,right i⟩⟩
  obtain ⟨C,_,hc⟩ := (jets n).bounds
  exact ⟨C,hc n le_rfl⟩

#print axioms uniform_local_inverse_jets
end TwoAxisHelicoid.Paper
