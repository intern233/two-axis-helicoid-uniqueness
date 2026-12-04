import TwoAxisHelicoid.PaperSpinSphericalAssemblyTree
import Mathlib.Data.Set.Card

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology
open scoped Manifold ContDiff

/-- The construction order records an actual pair of ports for each attachment.
The set of ports includes both directions of each chosen seam. -/
inductive SpinPortGrowth {V P:Type*} (owner:P→V) (flip:P→P) : Set V→Set P→Prop
  | root (v:V):SpinPortGrowth owner flip {v} ∅
  | attach {K:Set V} {L:Set P} (previous:SpinPortGrowth owner flip K L) (p:P)
      (old:owner p∈K) (fresh:owner (flip p)∉K):
      SpinPortGrowth owner flip (insert (owner (flip p)) K) (insert p (insert (flip p) L))

theorem spin_walk_closed {V:Type*} {G:SimpleGraph V} (K:Set V) (step:∀v∈K,∀w,G.Adj v w→w∈K)
    {v w:V} (p:G.Walk v w) : v∈K→w∈K:=by
  induction p with
  | nil=>exact id
  | @cons a b c h _ ih=>intro ha;exact ih (step a ha b h)

theorem spin_growth_exit {V:Type*} {G:SimpleGraph V} (c:G.Connected) (K:Set V) (nk:K.Nonempty) (nk':K≠univ):
    ∃v∈K,∃w∉K,G.Adj v w:=by
  by_contra! n
  apply nk'
  apply eq_univ_of_forall
  intro y
  obtain ⟨x,mx⟩:=nk
  obtain ⟨path⟩:=c.preconnected x y
  exact spin_walk_closed K (fun v mv w h=>by by_contra mw; exact n v mv w mw h) path mx

theorem SpinPortGrowth.nonempty {V P:Type*} {owner:P→V} {flip:P→P} {K:Set V} {L:Set P} (h:SpinPortGrowth owner flip K L):K.Nonempty:=by
  induction h with
  | root=>exact singleton_nonempty _
  | attach=>exact ⟨_,mem_insert _ _⟩

theorem spin_actual_seam_growth {V P:Type*} [Finite V] (G:SimpleGraph V) (conn:G.Connected) (owner:P→V) (flip:P→P)
    (realized:∀v w,G.Adj v w→∃p:P,owner p=v ∧ owner (flip p)=w):∃used:Set P,SpinPortGrowth owner flip univ used:=by
  classical
  have extend (n:ℕ):∀(K:Set V)(L:Set P),Kᶜ.ncard=n→SpinPortGrowth owner flip K L→∃used:Set P,SpinPortGrowth owner flip univ used:=by
    induction n using Nat.strong_induction_on with
    | h n ih=>
      intro K L cnt tr
      by_cases done':K=univ
      · exact ⟨L,done' ▸ tr⟩
      obtain ⟨v,vk,w,wk,edge⟩:=spin_growth_exit conn K tr.nonempty done'
      obtain ⟨p,rfl,rfl⟩:=realized v w edge
      let K':=insert (owner (flip p)) K
      have less:K'ᶜ⊂Kᶜ:=by
        refine ⟨fun x hx mx=>hx (mem_insert_of_mem _ mx),?_⟩
        intro sub
        exact (sub wk) (mem_insert _ _)
      exact ih K'ᶜ.ncard ((ncard_lt_ncard less).trans_eq cnt) K' _ rfl (tr.attach p vk wk)
  obtain ⟨v⟩:=conn.nonempty
  exact extend _ _ _ rfl (.root v)

namespace SpinSphericalCutAssembly
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [T2Space Y] [ConnectedSpace Y] {V:Type} [Finite V] {J:V→Type} (A:SpinSphericalCutAssembly Y V J)
theorem exists_physical_spanning_seams:∃used:Set (Σv:V,J v),SpinPortGrowth Sigma.fst A.pairing univ used:=by
  apply spin_actual_seam_growth A.graph A.connected
  intro v w edge
  obtain ⟨i,iw⟩:=(A.edge_iff v w).mp edge
  exact ⟨⟨v,i⟩,rfl,iw⟩
end SpinSphericalCutAssembly
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinSphericalCutAssembly.exists_physical_spanning_seams
