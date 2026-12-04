import TwoAxisHelicoid.PaperCubicalBoundaryDegree
import Mathlib.Tactic

set_option autoImplicit false
namespace TwoAxisHelicoid.Paper.Cubical
open Finset

def InCell (p q:Vertex):Prop:=p.1≤q.1 ∧ q.1≤p.1+1 ∧ p.2.1≤q.2.1 ∧ q.2.1≤p.2.1+1 ∧ p.2.2≤q.2.2 ∧ q.2.2≤p.2.2+1
def ConstantInCell (f:Field) (p:Vertex):Prop:=∀q,InCell p q → f q=f p

private theorem volume_zero_if_constant (a b c:Field) (i j k:ℕ)
    (const:ConstantInCell a (i,j,k) ∨ ConstantInCell b (i,j,k) ∨ ConstantInCell c (i,j,k)):
    volume a b c (i,j,k)=0:=by
  have corners (f:Field) (h:ConstantInCell f (i,j,k)) :
      f (i,j,k+1)=f (i,j,k) ∧ f (i,j+1,k)=f (i,j,k) ∧ f (i,j+1,k+1)=f (i,j,k) ∧ f (i+1,j,k)=f (i,j,k) ∧ f (i+1,j,k+1)=f (i,j,k) ∧ f (i+1,j+1,k)=f (i,j,k) ∧ f (i+1,j+1,k+1)=f (i,j,k) :=by
    repeat' apply And.intro
    all_goals apply h
    all_goals simp [InCell]
  rcases const with h|h|h
  all_goals obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩:=corners _ h
  all_goals simp only [volume,face,diff,sx,sy,sz] 
  all_goals simp_all

/-- A fine grid with prescribed opposite-face values has a cell in which
all three labellings vary. The fields need not be binary. -/
theorem exists_three_varying_labels (n:ℕ) (a b c:Field)
    (a0:∀j k,a (0,j,k)=0) (a1:∀j k,a (n,j,k)=1)
    (b0:∀i k,b (i,0,k)=0) (b1:∀i k,b (i,n,k)=1)
    (c0:∀i j,c (i,j,0)=0) (c1:∀i j,c (i,j,n)=1):
    ∃ i<n,∃ j<n,∃ k<n,¬ConstantInCell a (i,j,k) ∧ ¬ConstantInCell b (i,j,k) ∧ ¬ConstantInCell c (i,j,k):=by
  classical
  by_contra missed
  have z (i:ℕ) (hi:i<n) (j:ℕ) (hj:j<n) (k:ℕ) (hk:k<n):volume a b c (i,j,k)=0:=by
    apply volume_zero_if_constant
    by_contra! neg
    exact missed ⟨i,hi,j,hj,k,hk,neg⟩
  have eq:=sum_volume_unit_faces n a b c a0 a1 b0 b1 c0 c1
  have v:(∑ i∈range n,∑ j∈range n,∑ k∈range n,volume a b c (i,j,k))=0:=
    sum_eq_zero (fun i hi=>sum_eq_zero (fun j hj=>sum_eq_zero (fun k hk=>z i (mem_range.mp hi) j (mem_range.mp hj) k (mem_range.mp hk))))
  exact zero_ne_one (v.symm.trans eq)

end TwoAxisHelicoid.Paper.Cubical
#print axioms TwoAxisHelicoid.Paper.Cubical.exists_three_varying_labels

