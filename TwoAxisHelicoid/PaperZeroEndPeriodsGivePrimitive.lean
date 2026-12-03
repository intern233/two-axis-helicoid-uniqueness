import TwoAxisHelicoid.PaperLocalPrimitivePathConcatenation
import Mathlib.Topology.Connected.LocallyPathConnected
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function
open scoped Topology
noncomputable section
namespace LocalComplexPrimitiveSystem
variable {M ι:Type*} [TopologicalSpace M] (A:LocalComplexPrimitiveSystem M ι)

theorem increment_path_in_one_domain {x y:M} (γ:Path x y) (i:ι) (valid:∀ t,γ t∈A.domain i):
    A.pathIncrement γ.extend 0 1=A.primitive i y-A.primitive i x:=by
  have dev:A.Develops γ (fun t=>A.primitive i (γ t)):=by
    intro j u inside
    exact γ.continuous.continuousAt.tendsto.eventually (A.overlap i j (γ u) ⟨valid u,inside⟩)
  simpa only [γ.target,γ.source] using A.increment_path_of_interval_development γ dev

/-- Vanishing of all true closed path periods gives a global primitive
on every component simultaneously, including disconnected domains. -/
theorem exists_global_primitive_of_zero_loop_periods [LocallyPathConnectedSpace M]
    (zero:∀ (x:M) (p:Path x x),A.pathIncrement p.extend 0 1=0):∃ f:M→ℂ,A.Develops id f:=by
  classical
  let idx:M→Set M:=pathComponent
  let C:Set (Set M):=range idx
  have ne (c:C):∃ p:M,idx p=c.1:=c.2
  let rep:C→M:=fun c=>(ne c).choose
  let tag:M→C:=fun x=>⟨idx x,mem_range_self _⟩
  let base:M→M:=rep ∘ tag
  have joined (x:M):Joined (base x) x:=by
    change x∈idx (rep (tag x))
    rw [(ne (tag x)).choose_spec]
    exact Joined.refl x
  let path (x:M):Path (base x) x:=(joined x).somePath
  let I {u v:M} (p:Path u v):=A.pathIncrement p.extend 0 1
  let f:=fun x=>I (path x)
  have add {u v w:M} (a:Path u v) (b:Path v w):I (a.trans b)=I a+I b:=A.increment_path_trans a b
  have unique {u v:M} (a b:Path u v):I a=I b:=by
    have aa:=zero u (a.trans b.symm)
    have bb:=zero u (b.trans b.symm)
    change I (a.trans b.symm)=0 at aa
    change I (b.trans b.symm)=0 at bb
    rw [add] at aa bb
    linear_combination aa-bb
  refine ⟨f,?_⟩
  intro i x hx
  filter_upwards [pathComponentIn_mem_nhds ((A.open_domain i).mem_nhds hx)] with y joinedIn
  have j:JoinedIn (A.domain i) x y:=joinedIn
  have same:tag y=tag x:=Subtype.ext (pathComponent_congr j.joined)
  have baseEq:base y=base x:=congrArg rep same
  let b:Path (base x) y:=(path y).cast baseEq.symm rfl
  have val:I b=f y:=rfl
  have e:=unique ((path x).trans j.somePath) b
  rw [add,val] at e
  have inc:I j.somePath=A.primitive i y-A.primitive i x:=A.increment_path_in_one_domain j.somePath i j.somePath_mem
  change f x+I j.somePath=f y at e
  change f y-A.primitive i y=f x-A.primitive i x
  linear_combination -e+inc
end LocalComplexPrimitiveSystem
end
end TwoAxisHelicoid.Paper
