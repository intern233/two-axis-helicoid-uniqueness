import TwoAxisHelicoid.TorusGeneratorIntersections

/-! Exact fibers of the two genuine generator paths of the punctured
quotient torus, including both endpoints of each closed path. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology
open scoped Topology
set_option maxHeartbeats 1000000

variable (L : PeriodPair)

theorem puncturedGenerator_at_center_iff (i : Fin 2) (s : unitInterval) :
    puncturedTorusGeneratorLoop L i s=puncturedTorusCenter L ↔ s=0 ∨ s=1 := by
  constructor
  · intro hs
    by_cases h1 : s=1
    · exact Or.inr h1
    · left
      have hslt : (s:ℝ)<1 := lt_of_le_of_ne s.2.2 (fun h => h1 (Subtype.ext h))
      have hz : (s:ℝ)=0 := puncturedBasisLine_projection_injOn L i
        ⟨s.2.1,hslt⟩ ⟨le_rfl,zero_lt_one⟩
        (hs.trans (puncturedTorusGeneratorLoop L i).source.symm)
      exact Subtype.ext hz
  · rintro (rfl | rfl)
    · exact (puncturedTorusGeneratorLoop L i).source
    · exact (puncturedTorusGeneratorLoop L i).target

theorem puncturedGenerator_equal_cases (i j : Fin 2) (s t : unitInterval)
    (he : puncturedTorusGeneratorLoop L i s=puncturedTorusGeneratorLoop L j t) :
    (i=j ∧ s=t) ∨ ((s=0 ∨ s=1) ∧ (t=0 ∨ t=1)) := by
  by_cases hs : s=1
  · right
    refine ⟨Or.inr hs,?_⟩
    apply (puncturedGenerator_at_center_iff L j t).mp
    rw [← he,hs]
    exact (puncturedTorusGeneratorLoop L i).target
  by_cases ht : t=1
  · right
    refine ⟨?_,Or.inr ht⟩
    apply (puncturedGenerator_at_center_iff L i s).mp
    rw [he,ht]
    exact (puncturedTorusGeneratorLoop L j).target
  have hs' : (s:ℝ)∈Ico (0:ℝ) 1 :=
    ⟨s.2.1,lt_of_le_of_ne s.2.2 (fun h => hs (Subtype.ext h))⟩
  have ht' : (t:ℝ)∈Ico (0:ℝ) 1 :=
    ⟨t.2.1,lt_of_le_of_ne t.2.2 (fun h => ht (Subtype.ext h))⟩
  by_cases hij : i=j
  · left
    subst j
    exact ⟨rfl,Subtype.ext (puncturedBasisLine_projection_injOn L i hs' ht' he)⟩
  · right
    have hz : (s:ℝ)=0 ∧ (t:ℝ)=0 := by
      fin_cases i <;> fin_cases j
      · exact False.elim (hij rfl)
      · exact puncturedBasisLines_intersection L hs' ht' he
      · exact (puncturedBasisLines_intersection L ht' hs' he.symm).symm
      · exact False.elim (hij rfl)
    exact ⟨Or.inl (Subtype.ext hz.1),Or.inl (Subtype.ext hz.2)⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.puncturedGenerator_equal_cases
