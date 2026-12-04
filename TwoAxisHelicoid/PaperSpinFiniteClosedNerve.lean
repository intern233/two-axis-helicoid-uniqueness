import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Compactness.Compact

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function
variable {Y V:Type*} [TopologicalSpace Y]

def spinFiniteClosedNerve (K:V→Set Y) : SimpleGraph V where
  Adj i j:=i≠j ∧ (K i ∩ K j).Nonempty
  symm:=⟨fun i j h=>⟨Ne.symm h.1,by simpa only [inter_comm (K j)] using h.2⟩⟩
  loopless:=⟨fun i h=>h.1 rfl⟩

theorem spinFiniteClosedNerve_connected [ConnectedSpace Y] [Finite V] (K:V→Set Y)
    (closed:∀i,IsClosed (K i)) (inh:∀i,(K i).Nonempty) (cover:∀y,∃i,y∈K i) :
    (spinFiniteClosedNerve K).Connected := by
  let G:=spinFiniteClosedNerve K
  have step {i j:V} {y:Y} (mi:y∈K i) (mj:y∈K j):G.Reachable i j:=by
    by_cases ij:i=j
    · exact ij ▸ SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (G:=G) ⟨ij,y,mi,mj⟩
  have non:Nonempty V:=by obtain ⟨y⟩:=(inferInstance:Nonempty Y);obtain ⟨i,_⟩:=cover y;exact ⟨i⟩
  let _:=non
  constructor
  intro i j
  let A:={y:Y | ∃u:V,G.Reachable i u ∧ y∈K u}
  have closed_p (p:V→Prop):IsClosed {y:Y | ∃u:V,p u ∧ y∈K u}:=by
    have eq:{y:Y | ∃u:V,p u ∧ y∈K u}=⋃u:{v:V //p v},K u.1:=by ext y;simp
    rw [eq]
    exact isClosed_iUnion_of_finite (fun u=>closed u.1)
  have ac:IsClosed A:=closed_p _
  have cc:Aᶜ={y:Y | ∃u:V,¬G.Reachable i u ∧ y∈K u}:=by
    ext y
    constructor
    · intro n
      obtain ⟨u,m⟩:=cover y
      exact ⟨u,fun h=>n ⟨u,h,m⟩,m⟩
    · rintro ⟨u,n,mu⟩ ⟨v,h,mv⟩
      exact n (h.trans (step mv mu))
  have ao:IsOpen A:=isClosed_compl_iff.mp (cc ▸ closed_p _)
  obtain ⟨x,mx⟩:=inh i
  have all:A=univ:=(show IsClopen A from ⟨ac,ao⟩).eq_univ ⟨x,i,SimpleGraph.Reachable.refl _,mx⟩
  obtain ⟨z,mz⟩:=inh j
  obtain ⟨u,hu,mu⟩:∃u,G.Reachable i u ∧ z∈K u:=show z∈A from all ▸ mem_univ _
  exact hu.trans (step mu mz)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinFiniteClosedNerve_connected
