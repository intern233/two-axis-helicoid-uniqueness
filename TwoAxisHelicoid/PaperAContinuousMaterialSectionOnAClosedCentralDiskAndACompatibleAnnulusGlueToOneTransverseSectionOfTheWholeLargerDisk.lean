import TwoAxisHelicoid.PaperOneRegularPhysicalLiftForcesUniquenessOnTheEntireConnectedParameterSet
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
/-- Glue sections defined on the actual closed annulus and central closed
disk. The result retains the value of each initially marked point in the
disk and every pointwise transversality or projection identity. -/
theorem glue_a_central_material_disk_and_a_closed_annular_section_with_pointwise_control
    {M:Type*}[TopologicalSpace M]{r R:ℝ}(f:ℂ→M)
    (cf:ContinuousOn f {z|‖z‖≤r})(Q:ℂ→M→Prop)(inner:∀z:ℂ,‖z‖≤r→Q z (f z))
    (g:C({z:ℂ|r≤‖z‖ ∧ ‖z‖≤R},M))
    (outer:∀z:{z:ℂ|r≤‖z‖ ∧ ‖z‖≤R},Q z (g z))
    (eq:∀z:{z:ℂ|r≤‖z‖ ∧ ‖z‖≤R},‖(z:ℂ)‖=r→ g z=f z):
    ∃F:ℂ→M,ContinuousOn F {z|‖z‖≤R} ∧ (∀z:ℂ,‖z‖≤r→F z=f z) ∧ ∀z:ℂ,‖z‖≤R→Q z (F z):=by
  classical
  let K:={z:ℂ|r≤‖z‖ ∧ ‖z‖≤R}
  let F:=fun z:ℂ=>if h:z∈K then g ⟨z,h⟩ else f z
  have closedK:IsClosed K:=(isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have inside(z:ℂ)(hz:‖z‖≤r):F z=f z:=by
    dsimp only [F]
    split_ifs with h
    · exact eq ⟨z,h⟩ (le_antisymm hz h.1)
    · rfl
  have ci:ContinuousOn F {z|‖z‖≤r}:=cf.congr fun z hz=>inside z hz
  have co:ContinuousOn F K:=continuousOn_iff_continuous_domRestrict.mpr (g.continuous.congr (fun z=>by change g z=F z;dsimp only [F];rw [dite_eq_left z.property]))
  have both:=ci.union_of_isClosed co (isClosed_le continuous_norm continuous_const) closedK
  refine ⟨F,both.mono ?_,inside,?_⟩
  · intro z hz
    rcases le_total ‖z‖ r with a|b
    · exact Or.inl a
    · exact Or.inr ⟨b,hz⟩
  · intro z hz
    by_cases h:‖z‖≤r
    · rw [inside z h];exact inner z h
    · have ann:z∈K:=⟨(lt_of_not_ge h).le,hz⟩
      dsimp only [F]
      rw [dite_eq_left ann]
      exact outer ⟨z,ann⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.glue_a_central_material_disk_and_a_closed_annular_section_with_pointwise_control
