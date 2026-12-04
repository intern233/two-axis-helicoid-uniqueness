import TwoAxisHelicoid.PaperSpinSphereTreeAndAnnuli
import TwoAxisHelicoid.PaperSpinRealModelSphericalAssembly

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology
open scoped ContDiff Manifold

instance spinFiniteFreeHandles {P:Type} [Finite P] (f:P≃P) (U:Set P):Finite (SpinFreeSeam f U):=by unfold SpinFreeSeam;infer_instance

theorem spin_card_handle_tree {Y V:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] {J:V→Type} [Finite V] [Finite (Σv:V,J v)]
    (A:SpinSphericalCutAssembly Y V J) {U:Set (Σv:V,J v)} (tr:SpinPortGrowth Sigma.fst A.pairing univ U):
    2*Nat.card (SpinFreeSeam A.pairing U)+2*Nat.card V=Nat.card (Σv:V,J v)+2:=by
  classical
  obtain ⟨e,_⟩:=A.handle_indexing tr
  have z:(Uᶜ).ncard=Nat.card (SpinFreeSeam A.pairing U)*2:=by
    change Nat.card ↥(Uᶜ)=_
    rw [Nat.card_congr e,Nat.card_prod]
    simp
  have n:=tr.count A.twice
  rw [ncard_univ] at n
  have t:=ncard_add_ncard_compl U
  omega

def spin_standard_port_equiv (g:ℕ): (Σv:SpinModelVertex g,SpinModelPort g v)≃((Bool×Option (Fin g))×Bool) where
  toFun
    | ⟨.inl b,k⟩=>((b,k),false)
    | ⟨.inr k,b⟩=>((b,k),true)
  invFun
    | ((b,k),false)=>⟨.inl b,k⟩
    | ((b,k),true)=>⟨.inr k,b⟩
  left_inv:=by rintro ⟨(b|k),p⟩ <;> rfl
  right_inv:=by rintro ⟨⟨b,k⟩,v⟩;cases v <;> rfl

instance spinFiniteModelPorts (g:ℕ):Finite (Σv:SpinModelVertex g,SpinModelPort g v):=Finite.of_equiv _ (spin_standard_port_equiv g).symm

theorem spin_model_handle_count (g:ℕ) {U:Set (Σv:SpinModelVertex g,SpinModelPort g v)}
    (tree:SpinPortGrowth Sigma.fst (spinModelBlockCover g).pairing univ U):Nat.card (SpinFreeSeam (spinModelBlockCover g).pairing U)=g:=by
  have n:=spin_card_handle_tree (spinModelBlockCover g) tree
  have v:Nat.card (SpinModelVertex g)=2+(g+1):=by simp [SpinModelVertex,Nat.card_eq_fintype_card]
  have p:Nat.card (Σv:SpinModelVertex g,SpinModelPort g v)=2*(g+1)*2:=by
    rw [Nat.card_congr (spin_standard_port_equiv g)]
    simp [Nat.card_eq_fintype_card]
  rw [v,p] at n
  omega
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_model_handle_count
