import TwoAxisHelicoid.PaperSpinMorseParameterStability
import Mathlib.Topology.Baire.CompleteMetrizable

noncomputable section
namespace TwoAxisHelicoid.Paper
open Classical Set Topology Filter Metric InnerProductSpace
open scoped Topology ContDiff Gradient

variable {J : Type} [Fintype J] [DecidableEq J]

/-- In a finite family of chart perturbations, each parameter supplies a
full two-dimensional tilt on its chart core. One parameter vector close to
zero is simultaneously Morse on every core, even when cores overlap. -/
theorem finite_chart_morse_parameters
    (F : J → (J→ℂ) × ℂ → ℝ) (U K : J→Set ℂ)
    (openU : ∀ i,IsOpen (U i)) (compK : ∀ i,IsCompact (K i)) (sub : ∀ i,K i⊆U i)
    (smooth : ∀ i p z,z∈U i → ContDiffAt ℝ ∞ (F i) (p,z))
    (tilt : ∀ i p v,EqOn (fun z=>F i (p-Pi.single i v,z))
      (fun z=>F i (p,z)-(toDual ℝ ℂ v) z) (U i))
    (ε : ℝ) (pos : 0<ε) :
    ∃ p : J→ℂ, ‖p‖<ε ∧ ∀ i,p∈spinMorseParameterGood (F i) (K i) := by
  let A := fun i=>spinMorseParameterGood (F i) (K i)
  have op (i : J) : IsOpen (A i) := spinMorseParameterGood_isOpen (compK i) (fun p z hz=>smooth i p z (sub i hz))
  have dense (i : J) : Dense (A i) := by
    apply Metric.dense_iff.mpr
    intro p r rp
    have sf : ContDiffOn ℝ ∞ (fun z=>F i (p,z)) (U i) :=
      fun z hz=>((smooth i p z hz).comp z (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
    obtain ⟨v,small,good⟩ := planar_function_small_morse_tilt _ (U i) (openU i) sf r rp
    refine ⟨p-Pi.single i v,?_,?_⟩
    · rw [mem_ball,dist_eq_norm,sub_sub_cancel_left,norm_neg,Pi.norm_single]
      exact small
    · intro z hz zero bad
      have uv := sub i hz
      have germ := (tilt i p v).eventuallyEq_of_mem ((openU i).mem_nhds uv)
      have grad := germ.gradient
      apply good z uv (grad.eq_of_nhds ▸ zero)
      exact (grad.fderiv_eq (𝕜:=ℝ)) ▸ bad
  have both : Dense (⋂ i,A i) := dense_iInter_of_isOpen op dense
  obtain ⟨p,small,all⟩ := Metric.dense_iff.mp both 0 ε pos
  exact ⟨p,by simpa only [mem_ball,dist_zero_right] using small,mem_iInter.mp all⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_chart_morse_parameters
