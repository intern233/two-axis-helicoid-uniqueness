import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.Compact
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Function Filter Topology
open scoped Topology
/-- A continuous positive angle deficit on a proper physical trace can
lose its positive lower bound only at arbitrarily large spatial radii. -/
theorem small_positive_quantity_escapes_on_proper_trace {T E : Type*} [TopologicalSpace T]
    [NormedAddCommGroup E] [ProperSpace E] (X : T → E) (proper : IsProperMap X)
    (g : T → ℝ) (cont : Continuous g) (pos : ∀ p, 0 < g p)
    (small : ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ p, δ ≤ g p) :
    ∀ R ε : ℝ, 0 < ε → ∃ p, R < ‖X p‖ ∧ g p < ε := by
  intro R ε ep
  by_contra! outside
  let K := X ⁻¹' closedBall 0 R
  have compact : IsCompact K := proper.isCompact_preimage (isCompact_closedBall _ _)
  have ext (p : T) (hp : p∉K) : ε ≤ g p := outside p (lt_of_not_ge (fun h => hp (mem_closedBall_zero_iff.mpr h)))
  apply small
  by_cases ne : K.Nonempty
  · obtain ⟨q,_,lowest⟩ := compact.exists_isMinOn ne cont.continuousOn
    refine ⟨min ε (g q),lt_min ep (pos q),?_⟩
    intro p
    by_cases inside : p∈K
    · exact (min_le_right _ _).trans (show g q ≤ g p from lowest inside)
    · exact (min_le_left _ _).trans (ext p inside)
  · exact ⟨ε,ep,fun p => ext p (fun hp => ne ⟨p,hp⟩)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.small_positive_quantity_escapes_on_proper_trace
