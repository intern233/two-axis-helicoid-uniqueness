import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace TwoAxisHelicoid.Paper.Cubical
open Finset
abbrev Vertex:=ℕ×ℕ×ℕ
abbrev Field:=Vertex→ℝ
def sx (p:Vertex):Vertex:=(p.1+1,p.2.1,p.2.2)
def sy (p:Vertex):Vertex:=(p.1,p.2.1+1,p.2.2)
def sz (p:Vertex):Vertex:=(p.1,p.2.1,p.2.2+1)
def diff (s:Vertex→Vertex) (f:Field) (p:Vertex):ℝ:=f (s p)-f p
def face (s t:Vertex→Vertex) (f g:Field) (p:Vertex):ℝ:=
  diff s f p*diff t g (s p)-diff t f p*diff s g (t p)
def volume (a b c:Field) (p:Vertex):ℝ:=
  diff sx a p*face sy sz b c (sx p)-diff sy a p*face sx sz b c (sy p)+diff sz a p*face sx sy b c (sz p)

theorem face_divergence (s t:Vertex→Vertex) (comm:∀p,s (t p)=t (s p)) (a b:Field) (p:Vertex):
    face s t a b p=diff s (fun q=>a q*diff t b q) p-diff t (fun q=>a q*diff s b q) p:=by
  simp only [face,diff,comm]
  ring

theorem volume_divergence (a b c:Field) (p:Vertex):volume a b c p=
    diff sx (fun q=>a q*face sy sz b c q) p-
    diff sy (fun q=>a q*face sx sz b c q) p+
    diff sz (fun q=>a q*face sx sy b c q) p:=by
  simp only [volume,face,diff,sx,sy,sz]
  ring

private theorem telescope (n:ℕ) (g:ℕ→ℝ):∑ i ∈ range n,(g (i+1)-g i)=g n-g 0:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [sum_range_succ,ih];ring

private def gridSum (n:ℕ) (f:Field):ℝ:=∑ i∈range n,∑ j∈range n,∑ k∈range n,f (i,j,k)

private theorem sum_x (f:Field) (n:ℕ):gridSum n (diff sx f)=
    ∑ j∈range n,∑ k∈range n,(f (n,j,k)-f (0,j,k)):=by
  unfold gridSum
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  exact sum_congr rfl fun k _=>telescope n (fun i=>f (i,j,k))

private theorem sum_y (f:Field) (n:ℕ):gridSum n (diff sy f)=
    ∑ i∈range n,∑ k∈range n,(f (i,n,k)-f (i,0,k)):=by
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun k _=>telescope n (fun j=>f (i,j,k))

private theorem sum_z (f:Field) (n:ℕ):gridSum n (diff sz f)=
    ∑ i∈range n,∑ j∈range n,(f (i,j,n)-f (i,j,0)):=by
  exact sum_congr rfl fun i _=>sum_congr rfl fun j _=>telescope n (fun k=>f (i,j,k))

/-- The signed cubical boundary count is one for arbitrary real vertex fields
whose designated low and high face values are zero and one. No orientation or
smoothness is imposed on the interior labels. -/
theorem sum_volume_unit_faces (n:ℕ) (a b c:Field)
    (a0:∀j k,a (0,j,k)=0) (a1:∀j k,a (n,j,k)=1)
    (b0:∀i k,b (i,0,k)=0) (b1:∀i k,b (i,n,k)=1)
    (c0:∀i j,c (i,j,0)=0) (c1:∀i j,c (i,j,n)=1):
    (∑ i∈range n,∑ j∈range n,∑ k∈range n,volume a b c (i,j,k))=1:=by
  let A:=fun q=>a q*face sy sz b c q
  let B:=fun q=>a q*face sx sz b c q
  let C:=fun q=>a q*face sx sy b c q
  have div:gridSum n (volume a b c)=gridSum n (diff sx A)-gridSum n (diff sy B)+gridSum n (diff sz C):=by
    simp only [gridSum,volume_divergence,sum_add_distrib,sum_sub_distrib,A,B,C]
  change gridSum n _=1
  rw [div,sum_x,sum_y,sum_z]
  have bN (i k):B (i,n,k)=0:=by simp [B,face,diff,sx,sz,b1]
  have bZ (i k):B (i,0,k)=0:=by simp [B,face,diff,sx,sz,b0]
  have cN (i j):C (i,j,n)=0:=by simp [C,face,diff,sx,sy,c1]
  have cZ (i j):C (i,j,0)=0:=by simp [C,face,diff,sx,sy,c0]
  simp only [bN,bZ,cN,cZ,sub_self,sum_const_zero,sub_zero,add_zero,A,a1,a0,one_mul,zero_mul]
  simp only [face_divergence sy sz (fun _=>rfl),diff,sy,sz]
  have yterm : (∑ j∈range n,∑ k∈range n,
      (b (n,j+1,k)*(c (n,j+1,k+1)-c (n,j+1,k))-b (n,j,k)*(c (n,j,k+1)-c (n,j,k))))=1:=by
    rw [sum_comm]
    calc
      _ = ∑ k∈range n,(b (n,n,k)*(c (n,n,k+1)-c (n,n,k))-b (n,0,k)*(c (n,0,k+1)-c (n,0,k))) :=
        sum_congr rfl fun k _=>telescope n (fun j=>b (n,j,k)*(c (n,j,k+1)-c (n,j,k)))
      _ = 1 := by
        simp only [b1,b0,one_mul,zero_mul,sub_zero]
        rw [telescope n (fun k=>c (n,n,k)),c1,c0,sub_zero]
  have zterm (j:ℕ): (∑ k∈range n,
      (b (n,j,k+1)*(c (n,j+1,k+1)-c (n,j,k+1))-b (n,j,k)*(c (n,j+1,k)-c (n,j,k))))=0:=by
    rw [telescope n (fun k=>b (n,j,k)*(c (n,j+1,k)-c (n,j,k)))]
    simp [c0,c1]
  calc
    _ = (∑ j∈range n,∑ k∈range n,(b (n,j+1,k)*(c (n,j+1,k+1)-c (n,j+1,k))-b (n,j,k)*(c (n,j,k+1)-c (n,j,k)))) -
        ∑ j∈range n,∑ k∈range n,(b (n,j,k+1)*(c (n,j+1,k+1)-c (n,j,k+1))-b (n,j,k)*(c (n,j+1,k)-c (n,j,k))) := by simp only [sum_sub_distrib]
    _ = 1 := by simp only [yterm,zterm,sum_const_zero,sub_zero]

end TwoAxisHelicoid.Paper.Cubical
#print axioms TwoAxisHelicoid.Paper.Cubical.sum_volume_unit_faces

