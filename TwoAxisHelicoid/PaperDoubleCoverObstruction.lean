import TwoAxisHelicoid.PaperGeneralSurfaceSpinWinding

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology CategoryTheory
open scoped Topology unitInterval

variable {X : Type} [TopologicalSpace X] {R : Type*} [TopologicalSpace R]
    (p : R → X) (cov : IsCoveringMap p) (onto : Function.Surjective p)
    {τ : R ≃ₜ R} (free : ∀ r, τ r ≠ r)
    (fib : ∀ r s, p r = p s ↔ r = s ∨ r = τ s)

/-- Vanishing of the singular-homology character implies trivial
transport around each loop, through each point of its fiber. -/
theorem doubleCover_trivial_transport
    (zero : doubleCoverMonodromyH1 p cov onto free fib = 0)
    {x : X} (q : Path.Homotopic.Quotient x x) (e : p ⁻¹' {x}) :
    cov.monodromy q e = e := by
  classical
  obtain ⟨γ⟩ := q
  let F := cov.liftPath γ e.1 (γ.source.trans e.2.symm)
  have h := doubleCoverMonodromyH1_loop p cov onto free fib γ F
    (fun t => congrFun (cov.liftPath_lifts γ e.1 (γ.source.trans e.2.symm)) t)
  rw [zero] at h
  have ends : F 1 = F 0 := by
    by_contra ne
    simp [doubleCoverFiberDiff,ne] at h
  apply Subtype.ext
  change F 1 = e.1
  exact ends.trans (cov.liftPath_zero _ _ _)

/-- In a path-connected, locally path-connected base a vanishing mod-two
character produces an actual continuous global section with any chosen
initial value. -/
theorem doubleCover_section_of_zero [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (zero : doubleCoverMonodromyH1 p cov onto free fib = 0) (b : X) (e : R) (he : p e = b) :
    ∃! s : C(X,R), s b = e ∧ p ∘ s = id := by
  apply cov.isLocalHomeomorph.existsUnique_continuousMap_lifts (ContinuousMap.id X) b e he
  · intro γ start
    obtain ⟨Γ,eq,init⟩ := cov.exists_path_lifts γ e (start.trans he.symm)
    exact ⟨Γ,init,eq⟩
  · intro γ γ' Γ Γ' start start' init init' lifts lifts' term
    let A : Path b (γ 1) := ⟨γ,start,rfl⟩
    let B : Path b (γ 1) := ⟨γ',start',term.symm⟩
    let z : p ⁻¹' {b} := ⟨e,he⟩
    have a : (cov.monodromy (.mk A) z).1 = Γ 1 :=
      cov.monodromy_eq_apply_one (γ:=A) (e:=z) lifts init
    have c : (cov.monodromy (.mk B) z).1 = Γ' 1 :=
      cov.monodromy_eq_apply_one (γ:=B) (e:=z) lifts' init'
    rw [←a,←c]
    apply congrArg Subtype.val
    apply (cov.monodromy_bijective (.mk B.symm)).injective
    rw [←cov.monodromy_trans_apply,←cov.monodromy_trans_apply,
      doubleCover_trivial_transport p cov onto free fib zero,
      doubleCover_trivial_transport p cov onto free fib zero]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.doubleCover_section_of_zero
