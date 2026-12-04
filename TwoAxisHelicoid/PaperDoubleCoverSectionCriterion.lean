import TwoAxisHelicoid.PaperDoubleCoverObstruction
import TwoAxisHelicoid.PaperBasedLoopHomologySurjectivity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology CategoryTheory
open scoped Topology unitInterval

variable {X : Type} [TopologicalSpace X] {R : Type*} [TopologicalSpace R]
    (p : R → X) (cov : IsCoveringMap p) (onto : Function.Surjective p)
    {τ : R ≃ₜ R} (free : ∀ r, τ r ≠ r)
    (fib : ∀ r s, p r = p s ↔ r = s ∨ r = τ s)

/-- The vanishing obstruction in Hom(H₁(X;F₂),F₂) is equivalent to a
genuine continuous section of the given double covering map. -/
theorem doubleCover_section_iff_zero [PathConnectedSpace X] [LocallyPathConnectedSpace X] :
    (∃ s : C(X,R), p ∘ s = id) ↔ doubleCoverMonodromyH1 p cov onto free fib = 0 := by
  have ⟨b⟩ := (inferInstance : Nonempty X)
  constructor
  · rintro ⟨s,sectionEq⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    obtain ⟨γ,rfl⟩ := geometric_based_loop_surjective b c
    have h := doubleCoverMonodromyH1_loop p cov onto free fib γ (s.comp γ.toContinuousMap)
      (fun t => congrFun sectionEq (γ t))
    have ends : (s.comp γ.toContinuousMap) 1 = (s.comp γ.toContinuousMap) 0 :=
      congrArg s (γ.target.trans γ.source.symm)
    rw [ends,doubleCoverFiberDiff_self] at h
    exact h
  · intro zero
    obtain ⟨e,he⟩ := onto b
    obtain ⟨s,⟨_,hs⟩,_⟩ := doubleCover_section_of_zero p cov onto free fib zero b e he
    exact ⟨s,hs⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.doubleCover_section_iff_zero
