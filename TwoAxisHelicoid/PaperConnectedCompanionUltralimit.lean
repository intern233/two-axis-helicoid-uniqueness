import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology
variable {ι X E : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [NormedAddCommGroup E] [ProperSpace E] (l : Ultrafilter ι) (W : ι → X → E)

/-- Subtracting one basepoint value produces a single-valued limit on the
entire connected space. Local boundedness of the increments is sufficient. -/
theorem connected_companion_normalized_ultralimit (p : X)
    (loc : ∀ x : X, ∀ᶠ y in 𝓝 x, ∃ C : ℝ, ∀ᶠ j in (l : Filter ι), dist (W j y) (W j x) ≤ C) :
    ∃ F : X → E, F p = 0 ∧ ∀ x : X, Tendsto (fun j => W j x - W j p) (l : Filter ι) (𝓝 (F x)) := by
  let R (x y : X) := ∃ C : ℝ, ∀ᶠ j in (l : Filter ι), dist (W j y) (W j x) ≤ C
  have trans {x y z : X} (h : R x y) (k : R y z) : R x z := by
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := k
    refine ⟨b+a,?_⟩
    filter_upwards [ha,hb] with j hj kj
    exact (dist_triangle _ (W j y) _).trans (add_le_add kj hj)
  have symm {x y : X} (h : R x y) : R y x := by
    obtain ⟨C,h⟩ := h
    exact ⟨C,h.mono (fun j hj => (dist_comm _ _).trans_le hj)⟩
  let U : Set X := {x | R p x}
  have op : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [loc x] with y h using trans hx h
  have co : IsOpen Uᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro x bad
    filter_upwards [loc x] with y h using fun reach => bad (trans reach (symm h))
  have pu : p ∈ U := ⟨0,Eventually.of_forall (fun _ => le_of_eq (dist_self _))⟩
  have full := (IsClopen.eq_univ (s := U) ⟨isOpen_compl_iff.mp co,op⟩ ⟨p,pu⟩)
  have limits (x : X) : ∃ v : E, Tendsto (fun j => W j x - W j p) (l : Filter ι) (𝓝 v) := by
    obtain ⟨C,bd⟩ := (show x ∈ U from full ▸ mem_univ x)
    let V := fun j => W j x - W j p
    have inside : closedBall (0 : E) C ∈ l.map V := by
      apply bd.mono
      intro j b
      simpa only [mem_closedBall,dist_zero_right,dist_eq_norm,sub_zero,V] using b
    obtain ⟨v,_,lim⟩ := (isCompact_closedBall (0 : E) C).ultrafilter_le_nhds' (l.map V) inside
    exact ⟨v,lim⟩
  choose F hF using limits
  refine ⟨F,?_,hF⟩
  exact tendsto_nhds_unique (hF p) (by simpa only [sub_self] using (tendsto_const_nhds (x := (0:E)) (f := (l:Filter ι))))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.connected_companion_normalized_ultralimit

