import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.Linarith

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology

/-- A fixed open marker detects the same label at all sufficiently small
positive scales, if every null sequence has even one scale with a unique
label. The open condition is needed for occurrence, not for absence. -/
theorem unique_open_label_on_small_scales {ι : Type*} (U : ι → Set ℝ)
    (op : ∀ i, IsOpen (U i))
    (test : ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) →
      ∃ n, ∃! i, a n ∈ U i) :
    ∃ i, ∃ R : ℝ, 0 < R ∧ ∀ t∈Ioo (0:ℝ) R, t∈U i ∧ ∀ j, t∈U j → j=i := by
  classical
  have near : ∃ R : ℝ, 0 < R ∧ ∀ t∈Ioo (0:ℝ) R, ∃! i, t∈U i := by
    by_contra! no
    choose a ha hn using fun n : ℕ => no (1/((n:ℝ)+1)) (by positivity)
    have lim : Tendsto a atTop (𝓝 0) := squeeze_zero
      (fun n => (ha n).1.le) (fun n => (ha n).2.le) tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨n,good⟩ := test a (fun n => (ha n).1) lim
    exact hn n good
  obtain ⟨R,hR,unique⟩ := near
  let D := Ioo (0:ℝ) R
  have mid : R/2 ∈ D := ⟨by linarith,by linarith⟩
  obtain ⟨i,hit,_⟩ := unique _ mid
  let V := ⋃ j : {j : ι // j≠i}, U j.val
  have vo : IsOpen V := isOpen_iUnion (fun j => op j.val)
  have cover : D ⊆ U i ∪ V := by
    intro t ht
    obtain ⟨j,hj,_⟩ := unique t ht
    by_cases same : j=i
    · exact Or.inl (same ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j,same⟩,hj⟩)
  have dis : D ∩ (U i ∩ V) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro t ⟨ht,hi,hv⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hv
    exact j.property ((unique t ht).unique hj hi)
  rcases isPreconnected_iff_subset_of_disjoint.mp isPreconnected_Ioo (U i) V (op i) vo cover dis with good|bad
  · exact ⟨i,R,hR,fun t ht => ⟨good ht,fun j hj => (unique t ht).unique hj (good ht)⟩⟩
  · obtain ⟨j,hj⟩ := mem_iUnion.mp (bad mid)
    exact (j.property ((unique _ mid).unique hj hit)).elim

end TwoAxisHelicoid.Paper
