import TwoAxisHelicoid.PaperProlongedSprayJets

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open scoped ContDiff Topology
variable {ι E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- Tangent lift of a coordinate map in Euclidean position-velocity space. -/
def coordinateTangentLift (f : E → F) (q : E × E) : F × F :=
  (f q.1,fderiv ℝ f q.1 q.2)

omit [FiniteDimensional ℝ E] in
theorem UniformSmoothJetsAt.applyMap {f : ι → E → F →L[ℝ] G} {v : ι → E → F} {x : ι → E}
    (jf : UniformSmoothJetsAt f x) (jv : UniformSmoothJetsAt v x) :
    UniformSmoothJetsAt (fun i y => f i y (v i y)) x := by
  let ev := fun q : (F →L[ℝ] G) × F => q.1 q.2
  have sm : ContDiff ℝ ∞ ev := contDiff_fst.clm_apply contDiff_snd
  exact (jf.prodMk jv).postcomp ev sm

theorem coordinateTangentLift_uniform_jets (f : ι → E → F) (q : ι → E × E)
    (jf : UniformSmoothJetsAt f (fun i => (q i).1)) (bq : ∃ B, ∀ i, ‖q i‖ ≤ B) :
    UniformSmoothJetsAt (fun i => coordinateTangentLift (f i)) q := by
  obtain ⟨B,b⟩ := bq
  let L := ContinuousLinearMap.fst ℝ E E
  let W := ContinuousLinearMap.snd ℝ E E
  have first := UniformSmoothJetsAt.fixed L L.contDiff b
  exact (jf.comp first).prodMk ((jf.fderiv.comp first).applyMap (UniformSmoothJetsAt.fixed W W.contDiff b))

/-- Extend a coordinate vector field to physical phase space by transporting it
through a chart inverse. This formula also applies to the thickening of a
surface parametrization in a fixed normal direction. -/
def pushedPhaseField (f : E→F) (g : F→E) (v : E × E → E × E) (q : F × F) : F × F :=
  fderiv ℝ (coordinateTangentLift f) (coordinateTangentLift g q) (v (coordinateTangentLift g q))

theorem pushedPhaseField_uniform_jets
    (f : ι → E → F) (g : ι → F → E) (v : ι → E × E → E × E) (q : ι → F × F)
    (jf : UniformSmoothJetsAt f (fun i => g i (q i).1)) (jg : UniformSmoothJetsAt g (fun i => (q i).1))
    (jv : UniformSmoothJetsAt v (fun i => coordinateTangentLift (g i) (q i)))
    (bq : ∃ B, ∀ i, ‖q i‖ ≤ B) :
    UniformSmoothJetsAt (fun i => pushedPhaseField (f i) (g i) (v i)) q := by
  have jinv := coordinateTangentLift_uniform_jets g q jg bq
  have jfor := coordinateTangentLift_uniform_jets f (fun i => coordinateTangentLift (g i) (q i))
    jf jinv.bounded_values
  exact (jfor.fderiv.comp jinv).applyMap (jv.comp jinv)

#print axioms pushedPhaseField_uniform_jets
end TwoAxisHelicoid.Paper
