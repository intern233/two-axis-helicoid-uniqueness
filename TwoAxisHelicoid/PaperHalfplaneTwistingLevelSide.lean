import TwoAxisHelicoid.PaperTwistingLevelRaySide
import TwoAxisHelicoid.PaperTwoSheetsHeightDoublePole

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex Function
open scoped Topology Manifold ContDiff NNReal

/-- Fixed-level side bound directly in a closed logarithmic half-plane; the
origin of the complex height may lie on either side of the boundary level. -/
theorem halfplane_twisting_level_side (W : ℂ → ℂ)
    (cw : ContinuousOn W {z : ℂ | 0 ≤ z.re}) (iw : InjOn W {z : ℂ | 0 ≤ z.re})
    (turn : (∀ x : ℝ, 0 ≤ x → StrictMono (fun t : ℝ => (W ⟨x,t⟩).re)) ∨
      (∀ x : ℝ, 0 ≤ x → StrictAnti (fun t : ℝ => (W ⟨x,t⟩).re)))
    (onto : ∀ x : ℝ, 0 ≤ x → Surjective (fun t : ℝ => (W ⟨x,t⟩).re)) :
    (∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.re → (W z).re = 0 → (W z).im ≤ C) ∨
      (∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.re → (W z).re = 0 → C ≤ (W z).im) := by
  let j := fun p : ℝ≥0 × ℝ => (⟨p.1,p.2⟩ : ℂ)
  have cj : Continuous j := by
    exact equivRealProdCLM.symm.continuous.comp
      ((NNReal.continuous_coe.comp continuous_fst).prodMk continuous_snd)
  have mem (p : ℝ≥0 × ℝ) : j p ∈ {z : ℂ | 0 ≤ z.re} := p.1.property
  have ij : Injective j := by
    intro x y eq
    exact Prod.ext (Subtype.ext (congrArg Complex.re eq)) (congrArg Complex.im eq)
  have cin : Continuous (W ∘ j) := cw.comp_continuous cj mem
  have iin : Injective (W ∘ j) := fun x y eq => ij (iw (mem x) (mem y) eq)
  have dirs : (∀ x : ℝ≥0, StrictMono (fun t : ℝ => ((W ∘ j) (x,t)).re)) ∨
      (∀ x : ℝ≥0, StrictAnti (fun t : ℝ => ((W ∘ j) (x,t)).re)) := by
    rcases turn with h|h
    · exact Or.inl (fun x => h x x.property)
    · exact Or.inr (fun x => h x x.property)
  rcases twisting_sheet_level_side_both_orientations (W ∘ j) cin iin dirs
    (fun x => onto x x.property) 0 with ⟨C,h⟩|⟨C,h⟩
  · exact Or.inl ⟨C,fun z hz eq => h (⟨z.re,hz⟩,z.im) eq⟩
  · exact Or.inr ⟨C,fun z hz eq => h (⟨z.re,hz⟩,z.im) eq⟩

end TwoAxisHelicoid.Paper
