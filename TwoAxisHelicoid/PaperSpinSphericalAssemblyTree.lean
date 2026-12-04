import TwoAxisHelicoid.PaperSpinSphericalCutAssembly
import TwoAxisHelicoid.PaperSpinFiniteClosedNerve
import Mathlib.Combinatorics.SimpleGraph.Acyclic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)

namespace SpinHoledSphere
variable {J:Type} (B:SpinHoledSphere J)

theorem circle_nonempty (j:J):(B.circle j).Nonempty:=by
  have cen:(B.cut j:ℂ)∈sphere (0:ℂ) (B.cut j):=by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (B.positive j)]
  exact ⟨_,(B.cut j:ℂ),cen,rfl⟩

theorem core_nonempty:B.core.Nonempty:=by
  by_cases e:IsEmpty J
  · let _:=e;exact ⟨SpinRiemannSphere.infinity,by simp [core]⟩
  · obtain ⟨i⟩:=not_isEmpty_iff.mp e
    exact (B.circle_nonempty i).mono (B.circle_inside i)

end SpinHoledSphere

namespace SpinSphericalCutAssembly
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] {V:Type} {J:V→Type} (A:SpinSphericalCutAssembly Y V J)
abbrev pieces (v:V):Set Y:=spinSphericalPiece (A.block v) (A.chart v)
abbrev port (p:Σv:V,J v):Set Y:=spinSphericalPort (A.block p.1) (A.chart p.1) p.2

theorem pieces_nonempty (v:V):(A.pieces v).Nonempty:=(A.block v).core_nonempty.image _
theorem pieces_compact (v:V):IsCompact (A.pieces v):=(A.block v).core_closed.isCompact.image_of_continuousOn ((A.chart v).symm.toOpenPartialHomeomorph.continuousOn.mono (A.target v))

theorem port_nonempty (p:Σv:V,J v):(A.port p).Nonempty:=((A.block p.1).circle_nonempty p.2).image _
theorem port_in_piece (p:Σv:V,J v):A.port p⊆A.pieces p.1:=image_mono ((A.block p.1).circle_inside p.2)
theorem port_in_both (p:Σv:V,J v):A.port p⊆A.pieces p.1 ∩ A.pieces (A.pairing p).1:=by
  intro y h
  exact ⟨A.port_in_piece p h,A.port_in_piece (A.pairing p) (by change y∈spinSphericalPort _ _ _;rw [←A.circles p];exact h)⟩

def graph:SimpleGraph V:=spinFiniteClosedNerve A.pieces

theorem edge_iff (v w:V):A.graph.Adj v w ↔ ∃i:J v,(A.pairing ⟨v,i⟩).1=w:=by
  constructor
  · rintro ⟨vw,y,yv,yw⟩
    obtain ⟨i,iw,_⟩:=A.overlap v w vw y yv yw
    exact ⟨i,iw⟩
  · rintro ⟨i,rfl⟩
    let p:Σv:V,J v:=⟨v,i⟩
    exact ⟨(A.distinct p).symm,(A.port_nonempty p).mono (A.port_in_both p)⟩

theorem connected [Finite V] [ConnectedSpace Y] [T2Space Y]:A.graph.Connected:=
  spinFiniteClosedNerve_connected A.pieces (fun v=>(A.pieces_compact v).isClosed) A.pieces_nonempty A.cover

theorem exists_spanning_tree [Finite V] [ConnectedSpace Y] [T2Space Y]:
    ∃T:SimpleGraph V,T.IsTree ∧ ∀v w,T.Adj v w → ∃i:J v,(A.pairing ⟨v,i⟩).1=w:=by
  obtain ⟨T,le,tree⟩:=A.connected.exists_isTree_le
  exact ⟨T,tree,fun v w e=>(A.edge_iff v w).mp (le e)⟩

end SpinSphericalCutAssembly
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinSphericalCutAssembly.exists_spanning_tree
