import TwoAxisHelicoid.PaperSpinMarkedEvenDivisor

set_option maxHeartbeats 1000000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Bundle
open scoped Topology OnePoint ContDiff Manifold
namespace SpinOddBranchModel
variable (B : SpinOddBranchModel)

def markedPoint (i : Option B.S) : B.Curve := i.elim B.infinity B.finiteMark

theorem mark_equivalence : Bijective (fun i : Option B.S=>(⟨B.markedPoint i,by
    classical
    cases i with
    | none => exact Finset.mem_insert_self _ _
    | some e => exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e,Finset.mem_attach _ _,rfl⟩)⟩ : B.marks)) := by
  classical
  constructor
  · intro i j eq
    have he := congrArg Subtype.val eq
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some e => exact False.elim (OnePoint.coe_ne_infty _ he.symm)
    | some e =>
      cases j with
      | none => exact False.elim (OnePoint.coe_ne_infty _ he)
      | some f => exact congrArg some (Subtype.ext (congrArg (fun x=>(B.xy x).1) he))
  · intro a
    rcases Finset.mem_insert.mp a.property with h|h
    · exact ⟨none,Subtype.ext h.symm⟩
    · obtain ⟨e,_,eq⟩ := Finset.mem_image.mp h
      exact ⟨some e,Subtype.ext eq⟩

def markEquiv : Option B.S ≃ B.marks := Equiv.ofBijective _ B.mark_equivalence

def chartByIndex (i : Option B.S) := i.elim B.atInfinity B.finiteParameter
def multiplicityByIndex (D : Finset ℂ) (i : Option B.S) := i.elim (B.infinityMultiplicity D) (B.finiteMultiplicity D)
def unitByIndex (D : Finset ℂ) (i : Option B.S) := i.elim (spinCanonicalInfinityUnit B.S D) (fun e=>spinCanonicalRamifiedUnit B.S D e)

/-- The canonical form P_D(x) dx/y, with exact even divisor, uses the
actual compact curve and the indicated coordinates over each branch. -/
def evenDifferential {D : Finset ℂ} (sub : D⊆B.S) : SpinEvenDifferential B.marks where
  c a := B.chartByIndex (B.markEquiv.symm a)
  chart a := by
    cases B.markEquiv.symm a with
    | none => exact B.infinityChart_maximal
    | some e => exact B.finiteChart_maximal _
  center a := by
    obtain ⟨i,rfl⟩ := B.markEquiv.surjective a
    rw [B.markEquiv.symm_apply_apply]
    cases i with
    | none => exact OnePoint.infty_notMem_image_coe
    | some e => exact (finiteOnePointChart_coe_source _ _).mpr ⟨(spinBranchRamificationUnit_properties B.S e).1,(spinBranchRamificationUnit_properties B.S e).2.1⟩
  zero a := by
    obtain ⟨i,rfl⟩ := B.markEquiv.surjective a
    rw [B.markEquiv.symm_apply_apply]
    cases i with
    | none => rfl
    | some e => exact zero_div _
  k a := B.multiplicityByIndex D (B.markEquiv.symm a)
  u a := B.unitByIndex D (B.markEquiv.symm a)
  analytic a := by
    cases B.markEquiv.symm a with
    | none => exact (spinCanonicalInfinityUnit_at_zero B.S D).1
    | some e => exact (spinCanonicalRamifiedUnit_at_branch B.S D e).1
  nonzero a := by
    cases B.markEquiv.symm a with
    | none =>
      change spinCanonicalInfinityUnit B.S D 0≠0
      rw [(spinCanonicalInfinityUnit_at_zero B.S D).2]
      norm_num
    | some e => exact (spinCanonicalRamifiedUnit_at_branch B.S D e).2
  α := B.differential D
  regular x h := (B.differential_regular sub x h).1
  unit x h := (B.differential_regular sub x h).2
  expansion a := by
    obtain ⟨i,rfl⟩ := B.markEquiv.surjective a
    rw [B.markEquiv.symm_apply_apply]
    cases i with
    | none => exact B.infinity_expansion D
    | some e => exact B.finite_expansion D e

/-- Each selected subset of finite branch points has a genuine
holomorphic spin line on the compact odd-degree double cover. -/
theorem genuine_compact_spin {D : Finset ℂ} (sub : D⊆B.S) :
    let A := B.evenDifferential sub
    ∃ N : SpinDivisorNeighborhoods B.marks A.c,∃ K : SpinDivisorCanonicalForms (N.overlap A.k A.chart A.zero),
      K.form false=B.differential D ∧ K.form true=A.extendedForm N ∧
        IsSurfaceSpinSquare (N.overlap A.k A.chart A.zero).Line K.square :=
  (B.evenDifferential sub).root_exists

end SpinOddBranchModel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.evenDifferential
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.genuine_compact_spin
