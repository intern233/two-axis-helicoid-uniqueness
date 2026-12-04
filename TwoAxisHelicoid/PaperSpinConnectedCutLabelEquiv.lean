import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Compactness.Compact

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology
variable {Y I J:Type*} [TopologicalSpace Y]

theorem spinConnected_finite_piece (K:Set Y) (kc:IsConnected K) [Finite J]
    (U:J→Set Y) (closed:∀j,IsClosed (U j)) (sep:∀i j,i≠j→Disjoint (U i) (U j)) (cov:K⊆⋃j,U j):
    ∃j,K⊆U j:=by
  obtain ⟨x,hx⟩:=kc.nonempty
  obtain ⟨j,hj⟩:=mem_iUnion.mp (cov hx)
  have jst:PreconnectedSpace K:=Subtype.preconnectedSpace kc.isPreconnected
  let B:=(Subtype.val:K→Y) ⁻¹' U j
  have cl:IsClosed B:=(closed j).preimage continuous_subtype_val
  have other:Bᶜ=⋃i:{i:J // i≠j},(Subtype.val:K→Y) ⁻¹' U i.1:=by
    ext z;constructor
    · intro nz
      obtain ⟨i,hi⟩:=mem_iUnion.mp (cov z.2)
      have ij:i≠j:=by rintro rfl;exact nz hi
      exact mem_iUnion.mpr ⟨⟨i,ij⟩,hi⟩
    · intro h hz
      obtain ⟨i,hi⟩:=mem_iUnion.mp h
      exact disjoint_left.mp (sep i j i.2) hi hz
  have op:IsOpen B:=isClosed_compl_iff.mp (other ▸ isClosed_iUnion_of_finite (fun i=> (closed i.val).preimage continuous_subtype_val))
  have all:B=univ:=(show IsClopen B from ⟨cl,op⟩).eq_univ ⟨⟨x,hx⟩,hj⟩
  exact ⟨j,fun y hy=>show (⟨y,hy⟩:K)∈B from all ▸ mem_univ _⟩

theorem spin_cut_boundary_label_equiv [Finite I] [Finite J] (U:I→Set Y) (V:J→Set Y)
    (uc:∀i,IsClosed (U i)) (vc:∀j,IsClosed (V j)) (un:∀i,IsConnected (U i)) (vn:∀j,IsConnected (V j))
    (us:∀i j,i≠j→Disjoint (U i) (U j)) (vs:∀i j,i≠j→Disjoint (V i) (V j))
    (cover:(⋃i,U i)=⋃j,V j):∃e:I≃J,∀i,U i=V (e i):=by
  choose f inside using (fun i=>spinConnected_finite_piece (U i) (un i) V vc vs (fun y m=>cover ▸ mem_iUnion.mpr ⟨i,m⟩))
  choose g back using (fun j=>spinConnected_finite_piece (V j) (vn j) U uc us (fun y m=>cover.symm ▸ mem_iUnion.mpr ⟨j,m⟩))
  have left (i:I):g (f i)=i:=by
    by_contra ne
    obtain ⟨y,m⟩:=(un i).nonempty
    exact disjoint_left.mp (us _ _ ne) (back _ (inside _ m)) m
  have right (j:J):f (g j)=j:=by
    by_contra ne
    obtain ⟨y,m⟩:=(vn j).nonempty
    exact disjoint_left.mp (vs _ _ ne) (inside _ (back _ m)) m
  exact ⟨⟨f,g,left,right⟩,fun i=>Subset.antisymm (inside i) (fun y hy=>show y∈U i from left i ▸ back (f i) hy)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_cut_boundary_label_equiv
