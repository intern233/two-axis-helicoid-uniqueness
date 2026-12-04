import TwoAxisHelicoid.PaperProlongedSprayJets
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

set_option maxHeartbeats 900000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped ContDiff Topology
variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private theorem compact_inverse_graph (a : ι → E ≃L[ℝ] F) {B D : ℝ}
    (ba : ∀ i, ‖(a i : E →L[ℝ] F)‖ ≤ B) (bd : ∀ i, ‖((a i).symm : F →L[ℝ] E)‖ ≤ D) :
    ∃ K : Set ((E →L[ℝ] F) × (F →L[ℝ] E)), IsCompact K ∧
      (∀ i, ((a i).toContinuousLinearMap,(a i).symm.toContinuousLinearMap)∈K) ∧
      ∀ q∈K, ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (E →L[ℝ] F) → (F →L[ℝ] E)) q.1 := by
  let cls : Set ((E →L[ℝ] F) × (F →L[ℝ] E)) :=
    {q | q.1.comp q.2 = ContinuousLinearMap.id ℝ F ∧ q.2.comp q.1 = ContinuousLinearMap.id ℝ E}
  have cont1 : Continuous (fun q : (E →L[ℝ] F) × (F →L[ℝ] E) => q.1.comp q.2) :=
    continuous_fst.clm_comp continuous_snd
  have cont2 : Continuous (fun q : (E →L[ℝ] F) × (F →L[ℝ] E) => q.2.comp q.1) :=
    continuous_snd.clm_comp continuous_fst
  have cl : IsClosed cls := (isClosed_eq cont1 (continuous_const (y := ContinuousLinearMap.id ℝ F))).inter
    (isClosed_eq cont2 (continuous_const (y := ContinuousLinearMap.id ℝ E)))
  let K := (closedBall (0 : E →L[ℝ] F) B ×ˢ closedBall (0 : F →L[ℝ] E) D) ∩ cls
  have kc : IsCompact K := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right cl
  have memK (i : ι) : ((a i).toContinuousLinearMap,(a i).symm.toContinuousLinearMap) ∈ K :=
    ⟨⟨(mem_closedBall_zero_iff).mpr (ba i),(mem_closedBall_zero_iff).mpr (bd i)⟩,
      ContinuousLinearMap.ext fun y => (a i).apply_symm_apply y,
      ContinuousLinearMap.ext fun x => (a i).symm_apply_apply x⟩
  let inv : (E →L[ℝ] F) → (F →L[ℝ] E) := ContinuousLinearMap.inverse
  have smooth (q : (E →L[ℝ] F) × (F →L[ℝ] E)) (hq : q∈K) : ContDiffAt ℝ ∞ inv q.1 := by
    have h1 : q.1.comp q.2 = ContinuousLinearMap.id ℝ F := hq.2.1
    have h2 : q.2.comp q.1 = ContinuousLinearMap.id ℝ E := hq.2.2
    exact (ContinuousLinearMap.IsInvertible.of_inverse h1 h2).contDiffAt_map_inverse
  exact ⟨K,kc,memK,smooth⟩

private theorem uniform_jets_on_compact {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (f : D→G) (x : ι→D) (K : Set D)
    (kc : IsCompact K) (inside : ∀ i, x i∈K) (sm : ∀ y∈K, ContDiffAt ℝ ∞ f y) :
    UniformSmoothJetsAt (fun _ : ι => f) x := by
  refine ⟨fun i => sm _ (inside i),fun n => ?_⟩
  rcases isEmpty_or_nonempty ι with hempty | ⟨ne⟩
  · exact ⟨0,fun i => isEmptyElim i⟩
  let Φ := fun z : D => ‖iteratedFDeriv ℝ n f z‖
  have cont : ContinuousOn Φ K := fun z hz =>
    ((sm z hz).iteratedFDeriv_right (m := 0) (i := n) (by simp)).continuousAt.norm.continuousWithinAt
  obtain ⟨w,_,hm⟩ := kc.exists_isMaxOn ⟨_,inside (Classical.choice ne)⟩ cont
  exact ⟨Φ w,fun i => hm (inside i)⟩

/-- On any uniformly bounded family of linear equivalences with uniformly
bounded inverses, every derivative of matrix inversion is uniformly bounded.
The limits of the pairs are still inverse maps. -/
theorem inverse_operator_uniform_jets (a : ι → E ≃L[ℝ] F) {B D : ℝ}
    (ba : ∀ i, ‖(a i : E →L[ℝ] F)‖ ≤ B) (bd : ∀ i, ‖((a i).symm : F →L[ℝ] E)‖ ≤ D) :
    UniformSmoothJetsAt (fun _ : ι => (ContinuousLinearMap.inverse : (E →L[ℝ] F) → (F →L[ℝ] E)))
      (fun i => (a i : E →L[ℝ] F)) := by
  obtain ⟨K,kc,memK,smooth⟩ := compact_inverse_graph a ba bd
  let inv : (E→L[ℝ]F)→(F→L[ℝ]E) := ContinuousLinearMap.inverse
  apply uniform_jets_on_compact inv (fun i => (a i).toContinuousLinearMap) (Prod.fst '' K)
    (kc.image continuous_fst) (fun i => ⟨_,memK i,rfl⟩)
  rintro y ⟨q,hq,rfl⟩
  exact smooth q hq

#print axioms inverse_operator_uniform_jets
end TwoAxisHelicoid.Paper
