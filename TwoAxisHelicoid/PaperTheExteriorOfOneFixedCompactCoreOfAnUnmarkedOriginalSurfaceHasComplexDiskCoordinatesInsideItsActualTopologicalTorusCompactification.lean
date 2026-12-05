import TwoAxisHelicoid.PaperFirstMergerBlowdownCarriesTrueNormalizedMarks
import TwoAxisHelicoid.PuncturedChartNeighborhood
import TwoAxisHelicoid.PuncturedCompactJordanSide
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology

/-- These coordinates use only the given topological compactification.
Their image on the complement of one fixed compact core lies in the unit
disk of an open chart on the whole compact torus. -/
theorem one_fixed_compact_original_core_contains_the_complement_of_a_true_topological_end_chart_whose_coordinates_lie_in_a_single_compact_torus_disk
    (s:PaperSurface)(base:s.carrier):
    ∃(K:Set s.carrier)(j:s.carrier→PeriodTorus s.modelTorus)(k:ℂ→PeriodTorus s.modelTorus)
      (d:OpenPartialHomeomorph s.carrier ℂ),IsCompact K ∧ IsOpenEmbedding j ∧ IsOpenEmbedding k ∧
      (∀p∉K,p∈d.source ∧ ‖d p‖<1) ∧ ∀p∈d.source,k (d p)=j p := by
  let N:=PeriodTorus s.modelTorus
  let _ :Nonempty s.carrier:=⟨base⟩
  let j:s.carrier→N:=Subtype.val ∘ s.topologicalType
  have je:IsOpenEmbedding j:=(isOpen_compl_singleton (X:=N) (x:=0)).isOpenEmbedding_subtypeVal.comp s.topologicalType.isOpenEmbedding
  obtain ⟨V,H,vo,_,_,h0⟩:=centered_euclidean_chart_neighborhood (chartAt ℂ (0:N)) (mem_chart_source ℂ (0:N))
  let k:ℂ→N:=Subtype.val ∘ H
  have ke:IsOpenEmbedding k:=vo.isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding
  let e:=ke.toOpenPartialHomeomorph k
  let d:OpenPartialHomeomorph s.carrier ℂ:=(je.toOpenPartialHomeomorph j).trans e.symm
  let T:=k '' ball (0:ℂ) 1
  have top:IsOpen T:=ke.isOpenMap _ isOpen_ball
  have zero:(0:N)∈T:=⟨0,mem_ball_self zero_lt_one,h0⟩
  let K:=j ⁻¹' Tᶜ
  have kc:IsCompact K:=by
    have cm:IsCompact Tᶜ:=top.isClosed_compl.isCompact
    have punct:IsCompact ((Subtype.val:PuncturedPeriodTorus s.modelTorus→N) ⁻¹' Tᶜ):=compact_lift_away_from_point cm (fun h=>h zero)
    exact s.topologicalType.isProperMap.isCompact_preimage punct
  refine ⟨K,j,k,d,kc,je,ke,?_,?_⟩
  · intro p out
    have inp:j p∈T:=of_not_not out
    obtain ⟨z,small,eq⟩:=inp
    have room:j p∈range k:=⟨z,eq⟩
    have member:p∈d.source:=by
      change p∈(je.toOpenPartialHomeomorph j).source ∩ (je.toOpenPartialHomeomorph j) ⁻¹' e.symm.source
      refine ⟨mem_univ _,?_⟩
      change j p∈e.target
      rw [show e.target=range k from ke.toOpenPartialHomeomorph_target k]
      exact room
    refine ⟨member,?_⟩
    change ‖e.symm (j p)‖<1
    rw [←eq,ke.toOpenPartialHomeomorph_left_inv]
    exact mem_ball_zero_iff.mp small
  · intro p hp
    change k (e.symm (j p))=j p
    apply ke.toOpenPartialHomeomorph_right_inv
    rw [←ke.toOpenPartialHomeomorph_target k]
    exact hp.2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_fixed_compact_original_core_contains_the_complement_of_a_true_topological_end_chart_whose_coordinates_lie_in_a_single_compact_torus_disk
