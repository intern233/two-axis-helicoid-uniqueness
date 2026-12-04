import TwoAxisHelicoid.PaperUniformPointwiseJetCalculus
import TwoAxisHelicoid.PaperSpatialOperatorVariation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Filter Function Set Topology
open scoped ContDiff Topology

variable {ι D E F P : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem UniformSmoothJetsAt.congr {f g : ι → D → E} {x : ι → D} (hf : UniformSmoothJetsAt f x)
    (he : ∀ i, g i =ᶠ[𝓝 (x i)] f i) : UniformSmoothJetsAt g x := by
  refine ⟨fun i => (hf.smooth i).congr_of_eventuallyEq (he i),fun n => ?_⟩
  obtain ⟨B,hB⟩ := hf.bounded n
  exact ⟨B,fun i => (((he i).iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds) ▸ hB i⟩

theorem UniformSmoothJetsAt.bounded_values {f : ι → D → E} {x : ι → D} (hf : UniformSmoothJetsAt f x) :
    ∃ B : ℝ, ∀ i, ‖f i (x i)‖ ≤ B := by simpa using hf.bounded 0

theorem UniformSmoothJetsAt.postcomp [ProperSpace E] {f : ι → D → E} {x : ι → D} (hf : UniformSmoothJetsAt f x)
    (g : E → F) (sg : ContDiff ℝ ∞ g) : UniformSmoothJetsAt (fun i => g ∘ f i) x := by
  obtain ⟨B,hB⟩ := hf.bounded_values
  exact (UniformSmoothJetsAt.fixed g sg hB).comp hf

/-- The prolonged spray has controlled jets at bounded physical states when its
original jets are bounded at their base points. Only pointwise bounds at the
chosen centers are needed. -/
theorem spatialOperatorField_uniform_jets
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]
    (V : ι → E → E) (q : ι → E × (P →L[ℝ] E))
    (jV : UniformSmoothJetsAt V (fun i => (q i).1))
    (bq : ∃ B : ℝ, ∀ i, ‖q i‖ ≤ B) : UniformSmoothJetsAt (fun i => spatialOperatorField (P := P) (V i)) q := by
  obtain ⟨B,b⟩ := bq
  let L := ContinuousLinearMap.fst ℝ E (P →L[ℝ] E)
  let W := ContinuousLinearMap.snd ℝ E (P →L[ℝ] E)
  have first := UniformSmoothJetsAt.fixed L L.contDiff b
  have d := (jV.fderiv.comp first).prodMk (UniformSmoothJetsAt.fixed W W.contDiff b)
  let comp := fun y : (E →L[ℝ] E) × (P →L[ℝ] E) => y.1.comp y.2
  have sm : ContDiff ℝ ∞ comp := contDiff_fst.clm_comp contDiff_snd
  exact (jV.comp first).prodMk (d.postcomp comp sm)

#print axioms spatialOperatorField_uniform_jets
end TwoAxisHelicoid.Paper
