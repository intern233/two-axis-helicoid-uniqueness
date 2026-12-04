import TwoAxisHelicoid.PaperSpinEveryEvenSubsetLift
import TwoAxisHelicoid.PaperGeneralSpinHomologyClauses

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle
open scoped Topology ContDiff Manifold BigOperators

def spinBranchIndexValue (D A : Finset ℂ) : ZMod 2 :=
  (((D∩A).card:ℤ)+1-(A.card:ℤ)/2:ℤ)+(1:ZMod 2)

theorem spinBranchIndexValue_difference (D A : Finset ℂ) :
    spinBranchIndexValue D A-spinBranchIndexValue ∅ A=((D∩A).card:ZMod 2) := by
  simp only [spinBranchIndexValue,Finset.empty_inter,Finset.card_empty,Nat.cast_zero,
    zero_add,Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_one]
  abel

namespace SpinOddBranchModel
variable (B : SpinOddBranchModel)

abbrev EvenSets := ↥(B.S.powerset.filter (fun A=>Even A.card))

theorem even_sets_subset (A:B.EvenSets) : A.val⊆B.S :=
  Finset.mem_powerset.mp (Finset.mem_filter.mp A.property).1

theorem even_sets_even (A:B.EvenSets) : Even A.val.card := (Finset.mem_filter.mp A.property).2

theorem even_sets_have_homology_classes (rs : ∀ e∈B.S,e.im=0) (A:B.EvenSets) :
    ∃ u : SpinEmbeddedCircle B.Curve,∀ (D : Finset ℂ) (ds : D⊆B.S)
        (N : SpinDivisorNeighborhoods B.marks (B.evenDifferential ds).c)
        (K : SpinDivisorCanonicalForms (N.overlap (B.evenDifferential ds).k (B.evenDifferential ds).chart (B.evenDifferential ds).zero)),
        K.form false=B.differential D →
        surfaceSpinHomologyQuadratic _ K.square K.original_square u.homology=spinBranchIndexValue D A.val := by
  obtain ⟨c,sm,reg,inj,all⟩:=B.every_even_subset_has_simultaneous_spin_curve rs A.val (B.even_sets_subset A) (B.even_sets_even A)
  let u : SpinEmbeddedCircle B.Curve:=⟨⟨c,sm.of_le (by simp),reg⟩,sm,inj⟩
  refine ⟨u,?_⟩
  intro D ds N K form
  rw [surfaceSpinHomologyQuadratic_on_circle]
  exact all D ds N K form

def evenCircle (rs : ∀ e∈B.S,e.im=0) (A:B.EvenSets) : SpinEmbeddedCircle B.Curve :=
  (B.even_sets_have_homology_classes rs A).choose

theorem evenCircle_q (rs : ∀ e∈B.S,e.im=0) (A:B.EvenSets) (D : Finset ℂ) (ds : D⊆B.S)
        (N : SpinDivisorNeighborhoods B.marks (B.evenDifferential ds).c)
        (K : SpinDivisorCanonicalForms (N.overlap (B.evenDifferential ds).k (B.evenDifferential ds).chart (B.evenDifferential ds).zero))
        (form : K.form false=B.differential D) :
        surfaceSpinHomologyQuadratic _ K.square K.original_square (B.evenCircle rs A).homology=spinBranchIndexValue D A.val :=
  (B.even_sets_have_homology_classes rs A).choose_spec D ds N K form

/-- Distinct even branch subsets give distinct genuine singular classes,
as detected by the differences of the actual divisor spin structures. -/
theorem evenCircle_homology_injective (rs : ∀ e∈B.S,e.im=0) :
    Function.Injective (fun A:B.EvenSets=>(B.evenCircle rs A).homology) := by
  classical
  intro A C eq
  change (B.evenCircle rs A).homology=(B.evenCircle rs C).homology at eq
  have same (D:Finset ℂ) (ds:D⊆B.S) : spinBranchIndexValue D A.val=spinBranchIndexValue D C.val := by
    obtain ⟨N,K,form,_,_⟩:=B.genuine_compact_spin ds
    rw [←B.evenCircle_q rs A D ds N K form,←B.evenCircle_q rs C D ds N K form,eq]
  have zero:=same ∅ (Finset.empty_subset _)
  apply Subtype.ext
  ext e
  by_cases es : e∈B.S
  · have one:=same {e} (Finset.singleton_subset_iff.mpr es)
    have ind : ((({e}:Finset ℂ)∩A.val).card:ZMod 2)=((({e}:Finset ℂ)∩C.val).card:ZMod 2) := by
      rw [←spinBranchIndexValue_difference,←spinBranchIndexValue_difference,zero,one]
    by_cases ea : e∈A.val <;> by_cases ec : e∈C.val <;> simp_all
  · have a : e∉A.val := fun v=>es (B.even_sets_subset A v)
    have c : e∉C.val := fun v=>es (B.even_sets_subset C v)
    simp [a,c]
end SpinOddBranchModel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.evenCircle_homology_injective
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.evenCircle_q
