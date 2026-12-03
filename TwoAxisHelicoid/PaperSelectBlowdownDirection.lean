import TwoAxisHelicoid.PaperContinuousBlowdownLabel

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology

/-- Relative scores can distinguish candidate axes even if the regular
curvature bound varies from one extracted sequence to another. -/
theorem continuous_scores_select_one_direction {ι : Type*} [Finite ι] (score : ι → ℝ → ℝ)
    (ct : ∀ i t, 0<t → ContinuousAt (score i) t)
    (extract : ∀ a : ℕ → ℝ, (∀ n, 0<a n) → Tendsto a atTop (𝓝 0) →
      ∃ n i, ∀ j, j≠i → score j (a n) < score i (a n)) :
    ∃ i, ∃ R : ℝ, 0<R ∧ ∀ t∈Ioo (0:ℝ) R, ∀ j, j≠i → score j t < score i t := by
  classical
  let U := fun i : ι => {t : ℝ | 0<t ∧ ∀ j, j≠i → score j t < score i t}
  have op (i : ι) : IsOpen (U i) := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have ex (j : ι) : ∀ᶠ b in 𝓝 t, j≠i → score j b < score i b := by
      by_cases h : j=i
      · exact Eventually.of_forall (fun _ ne => (ne h).elim)
      · exact ((ct j t ht.1).eventually_lt (ct i t ht.1) (ht.2 j h)).mono (fun b hb _ => hb)
    exact (lt_mem_nhds ht.1).and (eventually_all.mpr ex)
  obtain ⟨i,R,hr,w⟩ := unique_open_label_on_small_scales U op (by
    intro a pos shrink
    obtain ⟨n,i,win⟩ := extract a pos shrink
    refine ⟨n,i,⟨pos n,win⟩,?_⟩
    intro j hj
    by_contra other
    exact (win j other).asymm (hj.2 i (Ne.symm other)))
  exact ⟨i,R,hr,fun t ht => ((w t ht).1).2⟩

/-- Promote curvature bounds on regular neighborhoods to a common bound
on a compact test region, for any filter of surface rescalings. -/
theorem eventual_uniform_bound_on_regular_compact
    {T P E : Type*} [TopologicalSpace E] (l : Filter T)
    (X : T → P → E) (κ : T → P → ℝ) {K : Set E} (compact : IsCompact K)
    (localBound : ∀ x∈K, ∃ V∈𝓝 x, ∃ B : ℝ, ∀ᶠ n in l, ∀ p, X n p∈V → κ n p≤B) :
    ∃ B : ℝ, ∀ᶠ n in l, ∀ p, X n p∈K → κ n p≤B := by
  apply compact.induction_on (p:=fun A => ∃ B : ℝ, ∀ᶠ n in l, ∀ p, X n p∈A → κ n p≤B)
  · exact ⟨0,Eventually.of_forall fun _ _ h => h.elim⟩
  · rintro A C subset ⟨B,hB⟩
    exact ⟨B,hB.mono fun _ h p hp => h p (subset hp)⟩
  · rintro A C ⟨b,hb⟩ ⟨c,hc⟩
    refine ⟨max b c,?_⟩
    filter_upwards [hb,hc] with n a bnd
    intro p hp
    rcases hp with h|h
    · exact (a p h).trans (le_max_left _ _)
    · exact (bnd p h).trans (le_max_right _ _)
  · intro x hx
    obtain ⟨V,hV,B,h⟩ := localBound x hx
    exact ⟨V,mem_nhdsWithin_of_mem_nhds hV,B,h⟩

end TwoAxisHelicoid.Paper
