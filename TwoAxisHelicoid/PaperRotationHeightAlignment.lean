import TwoAxisHelicoid.PaperMeromorphicDirections

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- The rotation appearing in the end construction must preserve the
actual vertical axis. Its only end input is exactly the stated meromorphy
of its height form; the original physical-coordinate pole theorem
supplies all rigidity needed to identify the direction. -/
theorem paper_rotation_height_alignment {M:Set E3} {p:ℝ}
    (standard:InStandardPosition M p) {N:E3 → E3}
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (normal:ContinuousOn N M) (unit:∀ x∈M,‖N x‖=1) :
    letI:=S
    ∀ E:PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    ∀ R:E3 ≃ₗᵢ[ℝ] E3,paperRotationDeterminant R=1 →
    MeromorphicAt (fun z=>paperHeightDifferentialAmbient (R (N (E.coord.symm z)))
      (R (fderiv ℝ (fun w=>(E.coord.symm w:E3)) z 1))) 0 →
    ∃ ε:ℝ,(ε=1 ∨ ε= -1) ∧ R e3=ε • e3 ∧
      ∀ n v:E3,paperHeightDifferentialAmbient (R n) (R v)=(ε:ℂ)*paperHeightDifferentialAmbient n v := by
  let _:=S
  let _:=hS.1
  intro E hE R proper mer
  let e:=R.symm e3
  have hm:MeromorphicAt (paperChartDirectionalHeight N E.coord e) 0 := by
    simpa only [paperDirectionalHodgeForm_rotation R proper,paperChartDirectionalHeight,e] using! mer
  obtain ⟨e0,e1⟩:=paper_meromorphic_height_direction_vertical standard hS normal unit E hE e hm
  have en:‖e‖=1 := by
    rw [R.symm.norm_map,EuclideanSpace.norm_eq]
    simp [e3,Fin.sum_univ_three]
  have esq:(e 2)^2=1 := by
    have h:=congrArg (fun x:ℝ=>x^2) en
    rw [EuclideanSpace.real_norm_sq_eq] at h
    simpa [Fin.sum_univ_three,e0,e1] using h
  have sign:e 2=1 ∨ e 2= -1 := (sq_eq_one_iff).mp esq
  have ev:e=e 2 • e3 := by
    ext j
    fin_cases j <;> simp [e3,e0,e1]
  have axis:R e3=e 2 • e3 := by
    have h:=congrArg R ev
    change R (R.symm e3)=R (e 2 • e3) at h
    rw [R.apply_symm_apply,map_smul] at h
    have h':=congrArg (fun x:E3=>e 2 • x) h
    rw [smul_smul,← pow_two,esq,one_smul] at h'
    exact h'.symm
  refine ⟨e 2,sign,axis,?_⟩
  intro n v
  rw [paperDirectionalHodgeForm_rotation R proper]
  change paperDirectionalHodgeForm e n v=_
  rw [ev,paperDirectionalHodgeForm,real_inner_smul_right,real_inner_smul_right,
    inner_e3,inner_e3,paperHeightDifferentialAmbient_apply]
  push_cast
  simp only [e3]
  dsimp
  ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_rotation_height_alignment
