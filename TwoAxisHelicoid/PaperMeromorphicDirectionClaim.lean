import TwoAxisHelicoid.PaperMeromorphicDirections

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter
open scoped Topology Manifold ContDiff

/-- A unit direction whose actual height form is meromorphic at the
actual end is one of the two vertical unit directions. -/
theorem paper_unit_meromorphic_direction_vertical {M:Set E3} {p:ℝ}
    (standard:InStandardPosition M p) {N:E3 → E3}
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (normal:ContinuousOn N M) (unit:∀ x∈M,‖N x‖=1) :
    letI:=S
    ∀ E:PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    ∀ e:E3,‖e‖=1 → MeromorphicAt (paperChartDirectionalHeight N E.coord e) 0 →
      e=e3 ∨ e= -e3 := by
  let _:=S
  let _:=hS.1
  intro E hE e en mer
  obtain ⟨e0,e1⟩:=paper_meromorphic_height_direction_vertical standard hS normal unit E hE e mer
  have esq:(e 2)^2=1 := by
    have h:=congrArg (fun x:ℝ=>x^2) en
    rw [EuclideanSpace.real_norm_sq_eq] at h
    simpa [Fin.sum_univ_three,e0,e1] using h
  have ev:e=e 2 • e3 := by
    ext j
    fin_cases j <;> simp [e3,e0,e1]
  rcases sq_eq_one_iff.mp esq with positive | negative
  · left
    simpa only [positive,one_smul] using ev
  · right
    simpa only [negative,neg_one_smul] using ev

/-- Literal Claim 5.4, with the manuscript's direction `e = U⁻¹e₃`
before rotation alignment. The rotated-height meromorphy is supplied
by the end construction, and the candidate direction is tested using
its actual geometric Hodge-height form. -/
theorem paper_claim_5_4 {M:Set E3} {p:ℝ}
    (standard:InStandardPosition M p) {N:E3 → E3}
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (normal:ContinuousOn N M) (unit:∀ x∈M,‖N x‖=1) :
    letI:=S
    ∀ E:PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    ∀ U:E3 ≃ₗᵢ[ℝ] E3,paperRotationDeterminant U=1 →
    MeromorphicAt (fun z=>paperHeightDifferentialAmbient (U (N (E.coord.symm z)))
      (U (fderiv ℝ (fun w=>(E.coord.symm w:E3)) z 1))) 0 →
    ∀ e':E3,‖e'‖=1 → MeromorphicAt (paperChartDirectionalHeight N E.coord e') 0 →
      e'=U.symm e3 ∨ e'= -(U.symm e3) := by
  let _:=S
  let _:=hS.1
  intro E hE U proper mer e' unit' mer'
  have hm:MeromorphicAt (paperChartDirectionalHeight N E.coord (U.symm e3)) 0 := by
    simpa only [paperDirectionalHodgeForm_rotation U proper,paperChartDirectionalHeight] using! mer
  have hn:‖U.symm e3‖=1 := by
    rw [U.symm.norm_map,EuclideanSpace.norm_eq]
    simp [e3,Fin.sum_univ_three]
  have first:=paper_unit_meromorphic_direction_vertical standard hS normal unit E hE (U.symm e3) hn hm
  have second:=paper_unit_meromorphic_direction_vertical standard hS normal unit E hE e' unit' mer'
  rcases first with first | first <;> rcases second with second | second
  · exact Or.inl (second.trans first.symm)
  · exact Or.inr (by rw [second,first])
  · exact Or.inr (by rw [second,first,neg_neg])
  · exact Or.inl (second.trans first.symm)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_unit_meromorphic_direction_vertical
#print axioms TwoAxisHelicoid.Paper.paper_claim_5_4
