import TwoAxisHelicoid.PaperContinuousBlowdownLabel
import Mathlib.Topology.Order.Compact

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology

private theorem bounded_range_of_compact_cutoff {P : Type*} [TopologicalSpace P]
    {K : Set P} (compact : IsCompact K) (some : K.Nonempty)
    {f : P → ℝ} (cont : Continuous f) (pos : ∀ p, 0 ≤ f p)
    (zero : ∀ p∉K, f p = 0) :
    BddAbove (range f) ∧ sSup (range f) = sSup (f '' K) := by
  have bd := compact.bddAbove_image cont.continuousOn
  obtain ⟨p,hp⟩ := some
  have lb : 0 ≤ sSup (f '' K) := (pos p).trans (le_csSup bd (mem_image_of_mem f hp))
  have upper (q : P) : f q ≤ sSup (f '' K) := by
    by_cases hq : q∈K
    · exact le_csSup bd (mem_image_of_mem f hq)
    · rw [zero q hq]
      exact lb
  have bounded : BddAbove (range f) := ⟨_,fun _ ⟨q,eq⟩ => eq ▸ upper q⟩
  refine ⟨bounded,le_antisymm (csSup_le ⟨_,p,rfl⟩ (fun _ ⟨q,eq⟩ => eq ▸ upper q)) ?_⟩
  exact csSup_le ⟨f p,p,hp,rfl⟩ (fun _ ⟨q,_,eq⟩ => eq ▸ le_csSup bounded (mem_range_self q))

/-- Compact support need only be uniform over a neighborhood of the marked
scale. The curvature itself can be unbounded on the full surface. -/
theorem continuous_sup_of_locally_uniform_compact_cutoff {P : Type*} [TopologicalSpace P]
    {f : ℝ → P → ℝ} (joint : Continuous (Function.uncurry f))
    (pos : ∀ t p, 0≤f t p) (t : ℝ) {K : Set P} (compact : IsCompact K)
    (some : K.Nonempty) (cut : ∀ᶠ b in 𝓝 t, ∀ p∉K, f b p = 0) :
    BddAbove (range (f t)) ∧ ContinuousAt (fun b => sSup (range (f b))) t := by
  have c (b : ℝ) : Continuous (f b) := joint.comp (Continuous.prodMk_right b)
  have order (b : ℝ) (outside : ∀ p∉K, f b p=0) :=
    bounded_range_of_compact_cutoff compact some (c b) (pos b) outside
  refine ⟨(order t cut.self_of_nhds).1,?_⟩
  exact (compact.continuous_sSup joint).continuousAt.congr_of_eventuallyEq
    (cut.mono (fun b hb => (order b hb).2))

end TwoAxisHelicoid.Paper
