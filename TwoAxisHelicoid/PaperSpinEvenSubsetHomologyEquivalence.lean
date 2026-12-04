import TwoAxisHelicoid.PaperSpinRealGraphHomologyCard
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function
open scoped Topology
namespace SpinOddBranchModel
variable (B:SpinOddBranchModel)

theorem enough_even_subsets : 2^(2*B.g)≤Nat.card B.EvenSets := by
  classical
  obtain ⟨e,he⟩:=Finset.card_pos.mp (show 0<B.S.card by rw [B.size];omega)
  let T:=(B.S.erase e).powerset
  have sub (A:↥T) : A.val⊆B.S.erase e := Finset.mem_powerset.mp A.property
  have miss (A:↥T) : e∉A.val := fun h=>Finset.notMem_erase e B.S (sub A h)
  let fill:=fun A:↥T=>if Even A.val.card then A.val else insert e A.val
  have good (A:↥T) : fill A∈B.S.powerset.filter (fun C=>Even C.card) := by
    have inc : A.val⊆B.S := (sub A).trans (Finset.erase_subset _ _)
    by_cases ev : Even A.val.card
    · simp [fill,ev,inc]
    · simp only [fill,ev,↓reduceIte,Finset.mem_filter,Finset.mem_powerset,Finset.insert_subset_iff,
        Finset.card_insert_of_notMem (miss A)]
      exact ⟨⟨he,inc⟩,by rw [Nat.even_iff] at ev ⊢;omega⟩
  let f : ↥T→B.EvenSets := fun A=>⟨fill A,good A⟩
  have erase (A:↥T) : (fill A).erase e=A.val := by
    by_cases ev : Even A.val.card <;> simp [fill,ev,miss A]
  have inj : Injective f := by
    intro A C eq
    apply Subtype.ext
    exact (erase A).symm.trans ((congrArg (fun s:B.EvenSets=>s.val.erase e) eq).trans (erase C))
  have h:=Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,show T.card=2^(2*B.g) by simp [T,Finset.card_erase_of_mem he,B.size]] at h
  exact h

theorem evenCircle_bijective (rs:∀ e∈B.S,e.im=0) : Bijective (fun A:B.EvenSets=>(B.evenCircle rs A).homology) := by
  let _:=compact_riemann_surface_singular_H1_finite (X:=B.Curve)
  exact (B.evenCircle_homology_injective rs).bijective_of_nat_card_le
    ((B.real_compact_singular_homology_card_bound rs).trans B.enough_even_subsets)

def branchHomologyEquiv (rs:∀ e∈B.S,e.im=0) : B.EvenSets ≃ geometricSingularH1 B.Curve :=
  Equiv.ofBijective _ (B.evenCircle_bijective rs)

theorem real_compact_singular_homology_card (rs:∀ e∈B.S,e.im=0) :
    Nat.card (geometricSingularH1 B.Curve)=2^(2*B.g) := by
  apply le_antisymm (B.real_compact_singular_homology_card_bound rs)
  rw [←Nat.card_congr (B.branchHomologyEquiv rs)]
  exact B.enough_even_subsets

end SpinOddBranchModel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.branchHomologyEquiv
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.real_compact_singular_homology_card
