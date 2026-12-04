import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology

/-- The opposite open branch supplies an omitted open disk for the closed
Gauss branch whenever the physical height parameter is injective and open. -/
theorem omission_from_opposite_branch {M : Type*} [TopologicalSpace M] {W : M→ℂ}
    (inj : Function.Injective W) {D E : Set M} (dis : Disjoint D E)
    (nonempty : E.Nonempty) (opr : IsOpen (W '' E)) :
    ∃ (a : ℂ) (d : ℝ),0<d ∧ ∀ x∈D,d≤‖W x-a‖ := by
  obtain ⟨y,hy⟩ := nonempty
  obtain ⟨d,hd,sub⟩ := Metric.mem_nhds_iff.mp (opr.mem_nhds (mem_image_of_mem W hy))
  refine ⟨W y,d,hd,?_⟩
  intro x hx
  by_contra! miss
  have touch : W x∈ball (W y) d := by simpa [mem_ball,dist_eq_norm] using miss
  obtain ⟨v,hv,eq⟩ := sub touch
  exact Set.disjoint_left.mp dis hx (inj eq ▸ hv)

/-- Properness of the parameterized boundary in the *physical* surface,
together with the fact that level-set ends lie strictly inside the two
branches, gives bounded intersection with each level. -/
theorem gauss_boundary_bounded_level_crossings {M : Type*} [TopologicalSpace M]
    {h : M→ℝ} {line : ℝ→M} {I : Set M}
    (edge : ∀ t : ℝ,line t∉I)
    (proper : ∀ K : Set M, IsCompact K → ∃ T : ℝ,∀ t : ℝ,T≤|t| → line t∉K)
    (ends : ∀ c : ℝ, ∃ K : Set M, IsCompact K ∧ ∀ x : M,h x=c → x∉K → x∈I) :
    ∀ c : ℝ, ∃ T : ℝ,∀ t : ℝ,T≤|t| → h (line t)≠c := by
  intro c
  obtain ⟨K,ck,tail⟩ := ends c
  obtain ⟨T,big⟩ := proper K ck
  exact ⟨T,fun t ht eq => edge t (tail _ eq (big t ht))⟩

/-- A continuous real separating function is positive on one branch and
negative on the opposite branch. A connected high horizontal level
meeting both sides meets its zero boundary. -/
theorem boundary_height_attained_on_crossing_level {M : Type*} [TopologicalSpace M]
    {h s : M→ℝ} {line : ℝ→M} {c : ℝ} {A : Set M} (cs : IsPreconnected A)
    (level : ∀ x∈A,h x=c) (cont : ContinuousOn s A)
    (ends : (∃ p∈A,s p≤0) ∧ (∃ q∈A,0≤s q))
    (zero : ∀ x∈A,s x=0 → x∈Set.range line) : ∃ t : ℝ,h (line t)=c := by
  obtain ⟨⟨p,hp,lo⟩,⟨q,hq,hi⟩⟩ := ends
  obtain ⟨x,hx,eq⟩ := cs.intermediate_value hp hq cont ⟨lo,hi⟩
  obtain ⟨t,rfl⟩ := zero x hx eq
  exact ⟨t,level _ hx⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.omission_from_opposite_branch
#print axioms TwoAxisHelicoid.Paper.gauss_boundary_bounded_level_crossings
#print axioms TwoAxisHelicoid.Paper.boundary_height_attained_on_crossing_level
