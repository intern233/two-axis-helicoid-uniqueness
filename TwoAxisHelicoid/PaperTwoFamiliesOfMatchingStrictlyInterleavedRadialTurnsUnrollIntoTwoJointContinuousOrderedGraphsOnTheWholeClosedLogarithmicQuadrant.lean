import TwoAxisHelicoid.PaperGlueRadialTimeStrips
import TwoAxisHelicoid.PlaneOrientationRay
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem unrolling_two_coherently_matched_families_of_strictly_interleaved_radial_turns_produces_two_joint_true_graphs_on_the_whole_closed_logarithmic_quadrant
    {L:Set E3}(P:E3→L[ℝ]ℂ)(h:E3→ℝ)(R δ:ℝ)
    (G Q:ℕ→C(Ici (0:ℝ)×unitInterval,E3))
    (all:∀k u t,G k (u,t)∈L ∧ Q k (u,t)∈L ∧
      P (G k (u,t))=(Real.exp u.val*R) • orientationRay (t.val:OrientationCircle) ∧ P (Q k (u,t))=(Real.exp u.val*R) • orientationRay (t.val:OrientationCircle) ∧
      0<h (G (k+1) (u,t)) ∧ h (G (k+1) (u,t))<h (Q k (u,t)) ∧ h (Q k (u,t))<h (G k (u,t)) ∧ h (G k (u,t))<δ*R*Real.exp (u.val/2))
    (seams:(∀k u,G k (u,1)=G (k+1) (u,0) ∧ Q k (u,1)=Q (k+1) (u,0)) ∨
       (∀k u,G k (u,0)=G (k+1) (u,1) ∧ Q k (u,0)=Q (k+1) (u,1))):
    let A:=Ici (0:ℝ)
    ∃s:ℝ,(s=1 ∨ s= -1) ∧ ∃F H:C(A×A,E3),∀u v,
      let next:A:=⟨v.val+1,add_nonneg (show (0:ℝ)≤v.val from v.property) zero_le_one⟩
      F (u,v)∈L ∧ H (u,v)∈L ∧
      P (F (u,v))=(Real.exp u.val*R) • orientationRay ((s*v.val:ℝ):OrientationCircle) ∧
      P (H (u,v))=(Real.exp u.val*R) • orientationRay ((s*v.val:ℝ):OrientationCircle) ∧
      0<h (F (u,next)) ∧ h (F (u,next))<h (H (u,v)) ∧ h (H (u,v))<h (F (u,v)) ∧ h (F (u,v))<δ*R*Real.exp (u.val/2) := by
  intro A
  have orient:∃(e:C(unitInterval,unitInterval))(s:ℝ),(s=1 ∨ s= -1) ∧
      (∀t:unitInterval,((e t).val:OrientationCircle)=((s*t.val:ℝ):OrientationCircle)) ∧
      ∀k u,G k (u,e 1)=G (k+1) (u,e 0) ∧ Q k (u,e 1)=Q (k+1) (u,e 0):=by
    rcases seams with up|down
    · exact ⟨ContinuousMap.id _,1,Or.inl rfl,fun t=>by simp,up⟩
    · let e:C(unitInterval,unitInterval):=⟨unitInterval.symm,unitInterval.continuous_symm⟩
      refine ⟨e,-1,Or.inr rfl,?_,?_⟩
      · intro t
        change ((1-t.val:ℝ):OrientationCircle)=_
        rw [neg_one_mul,AddCircle.coe_sub,AddCircle.coe_period,zero_sub,AddCircle.coe_neg]
      · intro k u
        simpa only [e,ContinuousMap.coe_mk,unitInterval.symm_one,unitInterval.symm_zero] using down k u
  obtain ⟨e,s,sg,phase,seam⟩:=orient
  have glue(Z:ℕ→C(A×unitInterval,E3))(edge:∀k u,Z k (u,e 1)=Z (k+1) (u,e 0)):
      ∃F:C(A×A,E3),∀(k:ℕ)(u:A)(t:unitInterval),F (u,⟨(k:ℝ)+t.val,add_nonneg k.cast_nonneg t.property.1⟩)=Z k (u,e t):=by
    let rows(k:ℕ):C(unitInterval×A,E3):=⟨fun p=>Z k (p.2,e p.1),(Z k).continuous.comp (continuous_snd.prodMk (e.continuous.comp continuous_fst))⟩
    obtain ⟨F,val⟩:=glue_continuous_halfline_strips rows edge
    exact ⟨⟨fun p=>F (p.2,p.1),F.continuous.comp (continuous_snd.prodMk continuous_fst)⟩,fun k u t=>val k t u⟩
  obtain ⟨F,fv⟩:=glue G (fun k u=>(seam k u).1)
  obtain ⟨H,hv⟩:=glue Q (fun k u=>(seam k u).2)
  refine ⟨s,sg,F,H,?_⟩
  intro u v next
  let k:=⌊v.val⌋₊
  let t:unitInterval:=⟨v.val-k,sub_nonneg.mpr (Nat.floor_le v.property),by linarith only [Nat.lt_floor_add_one v.val]⟩
  have vt:(k:ℝ)+t.val=v.val:=by dsimp only [t];ring
  have v0:(⟨(k:ℝ)+t.val,add_nonneg k.cast_nonneg t.property.1⟩:A)=v:=Subtype.ext vt
  have v1:(⟨((k+1:ℕ):ℝ)+t.val,add_nonneg (k+1).cast_nonneg t.property.1⟩:A)=next:=by
    apply Subtype.ext
    change ((k+1:ℕ):ℝ)+t.val=v.val+1
    rw [Nat.cast_succ,←vt];ring
  have atF:=fv k u t
  have atH:=hv k u t
  have atNext:=fv (k+1) u t
  rw [v0] at atF atH
  rw [v1] at atNext
  rw [atF,atH,atNext]
  have wraps(j:ℕ):((j:ℝ):OrientationCircle)=0:=by
    induction j with
    | zero=>simp
    | succ j ih=>rw [Nat.cast_succ,AddCircle.coe_add,AddCircle.coe_period,ih,add_zero]
  have ang:((e t).val:OrientationCircle)=((s*v.val:ℝ):OrientationCircle):=by
    rw [phase,←vt]
    rcases sg with rfl|rfl
    · simp only [one_mul,AddCircle.coe_add,wraps,zero_add]
    · simp only [neg_one_mul,AddCircle.coe_neg,AddCircle.coe_add,wraps,zero_add]
  simpa only [ang] using all k u (e t)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.unrolling_two_coherently_matched_families_of_strictly_interleaved_radial_turns_produces_two_joint_true_graphs_on_the_whole_closed_logarithmic_quadrant
