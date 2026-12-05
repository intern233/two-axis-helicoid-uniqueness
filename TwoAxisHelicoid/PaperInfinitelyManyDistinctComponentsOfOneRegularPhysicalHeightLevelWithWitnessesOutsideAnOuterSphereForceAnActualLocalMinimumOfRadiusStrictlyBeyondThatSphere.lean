import TwoAxisHelicoid.PaperPhysicalConjugateGlobalOnLevelComponent
import Mathlib.Topology.Order.IntermediateValue
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology
theorem infinitely_many_distinct_components_of_a_regular_material_level_represented_outside_a_compact_sphere_force_a_local_minimum_of_the_true_radius_strictly_outside_that_sphere
    {L:Type*}[TopologicalSpace L](r:L→ℝ)(cr:Continuous r)(D:ℝ)
    (shell:∀T:ℝ,IsCompact {p:L|D≤r p ∧ r p≤T})
    (op:∀x:L,IsOpen (connectedComponent x))(A:Set L)(inf:A.Infinite)
    (out:∀p∈A,D<r p)(separate:Set.InjOn connectedComponent A):
    ∃q:L,D<r q ∧ IsLocalMin r q:=by
  classical
  let S:={p:L|D≤r p ∧ r p≤D}
  have cv:S⊆⋃p:L,connectedComponent p:=fun p _=>mem_iUnion.mpr ⟨p,mem_connectedComponent⟩
  obtain ⟨F,cover⟩:=(shell D).elim_finite_subcover connectedComponent op cv
  let listed:=connectedComponent '' (F:Set L)
  have finite:listed.Finite:=F.finite_toSet.image _
  have many:(connectedComponent '' A).Infinite:=inf.image separate
  have ns:¬connectedComponent '' A ⊆ listed:=fun sub=>many (finite.subset sub)
  obtain ⟨C,⟨p,pa,pc⟩,outside⟩:=Set.not_subset.mp ns
  subst C
  have avoid(q:L)(hq:q∈connectedComponent p):r q≠D:=by
    intro atD
    obtain ⟨x,hx,hh⟩:=mem_iUnion₂.mp (cover (show q∈S from ⟨atD.ge,atD.le⟩))
    exact outside ⟨x,hx,(connectedComponent_eq hh).trans (connectedComponent_eq hq).symm⟩
  have beyond(q:L)(hq:q∈connectedComponent p):D<r q:=by
    by_contra! small
    obtain ⟨w,hw,eq⟩:=isPreconnected_connectedComponent.intermediate_value hq (mem_connectedComponent (x:=p)) cr.continuousOn (show D∈Icc (r q) (r p) from ⟨small,(out p pa).le⟩)
    exact avoid w hw eq
  let K:={q:L|D≤r q ∧ r q≤r p}∩connectedComponent p
  have ck:IsCompact K:=(shell (r p)).inter_right isClosed_connectedComponent
  have pk:p∈K:=⟨⟨(out p pa).le,le_rfl⟩,mem_connectedComponent⟩
  obtain ⟨q,hq,mn⟩:=ck.exists_isMinOn ⟨p,pk⟩ cr.continuousOn
  refine ⟨q,beyond _ hq.2,?_⟩
  have minc:IsMinOn r (connectedComponent p) q:=by
    intro w hw
    by_cases low:r w≤r p
    · exact mn ⟨⟨(beyond w hw).le,low⟩,hw⟩
    · exact hq.1.2.trans (le_of_not_ge low)
  exact minc.isLocalMin ((op p).mem_nhds hq.2)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.infinitely_many_distinct_components_of_a_regular_material_level_represented_outside_a_compact_sphere_force_a_local_minimum_of_the_true_radius_strictly_outside_that_sphere
