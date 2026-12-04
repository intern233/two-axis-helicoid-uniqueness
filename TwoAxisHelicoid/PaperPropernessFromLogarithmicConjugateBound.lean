import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Analysis.Normed.Group.Bounded
noncomputable section
namespace TwoAxisHelicoid.Paper
open Bornology Function Metric Set Topology
open scoped Topology

/-- For an actually proper spatial trace, logarithmic radius control in
an open real coordinate makes that coordinate proper and surjective. -/
theorem proper_conjugate_of_log_radial_bound {T E : Type*} [TopologicalSpace T] [Nonempty T]
    [NormedAddCommGroup E] [ProperSpace E] (X : T → E) (spatial : IsProperMap X)
    (v : T → ℝ) (ve : IsOpenEmbedding v) {A : ℝ} (nonneg : 0 ≤ A)
    (growth : ∀ p q : T, |Real.log (1+‖X q‖^2)-Real.log (1+‖X p‖^2)| ≤ A * |v q-v p|) :
    IsProperMap v ∧ Surjective v := by
  obtain ⟨q⟩ := (inferInstance : Nonempty T)
  have proper : IsProperMap v := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨ve.continuous,?_⟩
    intro K compact
    obtain ⟨b,ub⟩ := isBounded_iff_forall_norm_le.mp compact.isBounded
    let C := Real.log (1+‖X q‖^2) + A*(b+|v q|)
    have sub : v ⁻¹' K ⊆ X ⁻¹' closedBall 0 (Real.exp C+1) := by
      intro w hw
      have vbound : |v w-v q| ≤ b + |v q| :=
        (abs_sub _ _).trans (add_le_add (show |v w| ≤ b from ub (v w) hw) le_rfl)
      have le := (le_abs_self _).trans ((growth q w).trans (mul_le_mul_of_nonneg_left vbound nonneg))
      have lc : Real.log (1+‖X w‖^2) ≤ C := by dsimp [C]; linarith only [le]
      have e := Real.exp_le_exp.mpr lc
      rw [Real.exp_log (show 0 < 1+‖X w‖^2 by positivity)] at e
      change X w ∈ closedBall 0 _
      rw [mem_closedBall_zero_iff]
      nlinarith only [e,sq_nonneg (‖X w‖-1)]
    exact (spatial.isCompact_preimage (isCompact_closedBall (0:E) (Real.exp C+1))).of_isClosed_subset
      (compact.isClosed.preimage ve.continuous) sub
  have closed : IsClosed (range v) := proper.isClosedMap.isClosed_range
  have all := (show IsClopen (range v) from ⟨closed,ve.isOpen_range⟩).eq_univ ⟨v q,mem_range_self _⟩
  exact ⟨proper,range_eq_univ.mp all⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.proper_conjugate_of_log_radial_bound
