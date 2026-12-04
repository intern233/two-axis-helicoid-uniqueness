import TwoAxisHelicoid.PaperRealHyperellipticAtiyahParity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function
open scoped BigOperators
namespace SpinOddBranchModel
variable (B:SpinOddBranchModel)
abbrev ReducedDivisors := ↥(B.S.powerset.filter (fun D=>D.card≤B.g))
theorem reduced_sub (D:B.ReducedDivisors) : D.val⊆B.S := Finset.mem_powerset.mp (Finset.mem_filter.mp D.property).1
theorem reduced_size (D:B.ReducedDivisors) : D.val.card≤B.g := (Finset.mem_filter.mp D.property).2

theorem reduced_divisors_separated {D F:B.ReducedDivisors}
    (h:∀ A:B.EvenSets,spinBranchIndexValue D.val A.val=spinBranchIndexValue F.val A.val) : D=F := by
  classical
  have outside : ¬B.S⊆D.val∪F.val := by
    intro inc
    have n:=Finset.card_le_card inc
    have m:=Finset.card_union_le D.val F.val
    have ds:=B.reduced_size D
    have fs:=B.reduced_size F
    have sz:=B.size
    omega
  obtain ⟨e,he,hD,hF⟩ : ∃ e∈B.S,e∉D.val ∧ e∉F.val := by
    obtain ⟨e,he,nu⟩:=Finset.not_subset.mp outside
    exact ⟨e,he,fun hh=>nu (Finset.mem_union_left _ hh),fun hh=>nu (Finset.mem_union_right _ hh)⟩
  apply Subtype.ext
  ext x
  by_cases eq : x=e
  · simp [eq,hD,hF]
  by_cases xm : x∈B.S
  · let A:Finset ℂ:={x,e}
    have even : Even A.card := by simp [A,eq]
    have a : A∈B.S.powerset.filter (fun A=>Even A.card) := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset xm (Finset.singleton_subset_iff.mpr he)),even⟩
    have v:=congrArg (·-spinBranchIndexValue ∅ A) (h ⟨A,a⟩)
    change spinBranchIndexValue D.val A-spinBranchIndexValue ∅ A=spinBranchIndexValue F.val A-spinBranchIndexValue ∅ A at v
    rw [spinBranchIndexValue_difference,spinBranchIndexValue_difference] at v
    have inter (V:Finset ℂ) (ev:e∉V) : V∩A=if x∈V then {x} else ∅ := by
      ext y
      by_cases hx:x∈V <;> simp [A,hx] <;> aesop
    rw [inter D.val hD,inter F.val hF] at v
    by_cases xd:x∈D.val <;> by_cases xf:x∈F.val <;> simp_all
  · exact ⟨fun hx=>False.elim (xm (B.reduced_sub D hx)),fun hx=>False.elim (xm (B.reduced_sub F hx))⟩

theorem enough_reduced_divisors : 2^(2*B.g)≤Nat.card B.ReducedDivisors := by
  classical
  obtain ⟨e,he⟩:=Finset.card_pos.mp (show 0<B.S.card by rw [B.size];omega)
  let T:=(B.S.erase e).powerset
  have inc (A:↥T) : A.val⊆B.S := (Finset.mem_powerset.mp A.property).trans (Finset.erase_subset _ _)
  have miss (A:↥T) : e∉A.val := fun h=>Finset.notMem_erase e B.S (Finset.mem_powerset.mp A.property h)
  let fill:=fun A:↥T=>if A.val.card≤B.g then A.val else B.S\A.val
  have good (A:↥T) : fill A∈B.S.powerset.filter (fun D=>D.card≤B.g) := by
    by_cases sm:A.val.card≤B.g
    · simp [fill,sm,inc A]
    · apply Finset.mem_filter.mpr
      simp only [fill,sm,↓reduceIte,Finset.mem_powerset]
      exact ⟨Finset.sdiff_subset,by rw [Finset.card_sdiff_of_subset (inc A),B.size];omega⟩
  let f : ↥T→B.ReducedDivisors := fun A=>⟨fill A,good A⟩
  have undo (A:↥T) : (if e∈fill A then B.S\fill A else fill A)=A.val := by
    by_cases sm:A.val.card≤B.g
    · simp [fill,sm,miss A]
    · simp [fill,sm,he,miss A,Finset.sdiff_sdiff_eq_self (inc A)]
  have inj : Injective f := by
    intro A C h
    exact Subtype.ext ((undo A).symm.trans ((congrArg (fun D:B.ReducedDivisors=>if e∈D.val then B.S\D.val else D.val) h).trans (undo C)))
  have h:=Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,show T.card=2^(2*B.g) by simp [T,Finset.card_erase_of_mem he,B.size]] at h
  exact h

end SpinOddBranchModel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.reduced_divisors_separated
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.enough_reduced_divisors
