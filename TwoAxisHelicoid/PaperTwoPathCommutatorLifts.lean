import TwoAxisHelicoid.PaperCommonSheetRank
import TwoAxisHelicoid.PaperFullPathHeightContinuation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Function Set Filter Topology
open scoped Topology unitInterval

/-- If two true based continuations act by translations of a common height
rank, arbitrary sufficiently small seeds give an actual closing square.
All four edges can simultaneously have arbitrarily small height. -/
theorem two_based_paths_have_closing_square {J:Type*} {l:Filter J}
    (S:J→Set ℝ) (P Q:J→C(unitInterval,ℝ)→Prop)
    (endsP:∀ j g,P j g → g 0∈S j ∧ g 1∈S j)
    (endsQ:∀ j g,Q j g → g 0∈S j ∧ g 1∈S j)
    (pLift:∀ ε>0,∃ d:ℝ,0<d ∧ ∀ᶠ j in l,∀ b∈S j,|b|<d →
      ∃ g:C(unitInterval,ℝ),g 0=b ∧ P j g ∧ ∀ t,|g t|<ε)
    (qLift:∀ ε>0,∃ d:ℝ,0<d ∧ ∀ᶠ j in l,∀ b∈S j,|b|<d →
      ∃ g:C(unitInterval,ℝ),g 0=b ∧ Q j g ∧ ∀ t,|g t|<ε)
    {r:ℝ} (rp:0<r)
    (ranked:∀ᶠ j in l,∃ rank:ℝ→ℤ,InjOn rank (S j∩Icc (-r) r) ∧ ∃ d e:ℤ,
      (∀ g:C(unitInterval,ℝ),P j g → (∀ t,|g t|<r) → rank (g 1)=rank (g 0)+d) ∧
      (∀ g:C(unitInterval,ℝ),Q j g → (∀ t,|g t|<r) → rank (g 1)=rank (g 0)+e)) :
    ∀ ε>0,∃ d:ℝ,0<d ∧ ∀ᶠ j in l,∀ b∈S j,|b|<d →
      ∃ u v k h:C(unitInterval,ℝ),u 0=b ∧ v 0=b ∧ k 0=u 1 ∧ h 0=v 1 ∧ k 1=h 1 ∧
        P j u ∧ Q j v ∧ Q j k ∧ P j h ∧ ∀ t,|u t|<ε ∧ |v t|<ε ∧ |k t|<ε ∧ |h t|<ε := by
  intro ε ep
  let small:=min ε r
  have sp:0<small:=lt_min ep rp
  obtain ⟨p,pp,p2⟩:=pLift small sp
  obtain ⟨q,qp,q2⟩:=qLift small sp
  let tight:=min small (min p q)
  have tp:0<tight:=lt_min sp (lt_min pp qp)
  obtain ⟨p',pp',p1⟩:=pLift tight tp
  obtain ⟨q',qp',q1⟩:=qLift tight tp
  refine ⟨min p' q',lt_min pp' qp',?_⟩
  filter_upwards [ranked,p1,q1,p2,q2] with j rank firstP firstQ nextP nextQ
  intro b hb bs
  obtain ⟨R,inj,d,e,dr,de⟩:=rank
  obtain ⟨u,u0,pu,us⟩:=firstP b hb (bs.trans_le (min_le_left _ _))
  obtain ⟨v,v0,qv,vs⟩:=firstQ b hb (bs.trans_le (min_le_right _ _))
  obtain ⟨k,k0,qk,ks⟩:=nextQ (u 1) (endsP _ _ pu).2 ((us 1).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨h,h0,ph,hs⟩:=nextP (v 1) (endsQ _ _ qv).2 ((vs 1).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have tu:tight≤r:=(min_le_left _ _).trans (min_le_right _ _)
  have sr:small≤r:=min_le_right _ _
  have te:tight≤ε:=(min_le_left _ _).trans (min_le_left _ _)
  have se:small≤ε:=min_le_left _ _
  refine ⟨u,v,k,h,u0,v0,k0,h0,?_,pu,qv,qk,ph,fun t=>⟨(us t).trans_le te,(vs t).trans_le te,(ks t).trans_le se,(hs t).trans_le se⟩⟩
  apply inj ⟨(endsQ _ _ qk).2,abs_le.mp ((ks 1).trans_le sr).le⟩
    ⟨(endsP _ _ ph).2,abs_le.mp ((hs 1).trans_le sr).le⟩
  rw [de _ qk (fun t=>(ks t).trans_le sr),dr _ ph (fun t=>(hs t).trans_le sr),k0,h0,
    dr _ pu (fun t=>(us t).trans_le tu),de _ qv (fun t=>(vs t).trans_le tu),u0,v0]
  abel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_based_paths_have_closing_square
