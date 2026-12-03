import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.ContinuousMap.Basic
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
noncomputable section

/-- Lifting a path of horizontal positions preserves the genuine open
local projection charts, even at a semicircle endpoint. Marks are
recovered continuously from their physical map, an embedding. -/
theorem height_family_local_chart_over_base_change
    {E A B H : Type*} [TopologicalSpace E] [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace H]
    (P : E→B) (h : E→H) (emb : IsEmbedding (fun e => (P e,h e)))
    (base : C(A,B)) (G : Set E) (chart : IsLocalHomeomorphOn P G)
    (S : Set (A×H)) (fiber : ∀ q,q∈S ↔ ∃ e : E,P e=base q.1 ∧ h e=q.2) :
    IsLocalHomeomorphOn (fun q : S => q.val.1)
      {q | ∃ e∈G,P e=base q.val.1 ∧ h e=q.val.2} := by
  classical
  let Mark (q : S) : E := ((fiber q).mp q.2).choose
  have hers (q : S) : P (Mark q)=base q.val.1 ∧ h (Mark q)=q.val.2 := ((fiber q).mp q.2).choose_spec
  have mcont : Continuous Mark := by
    apply emb.continuous_iff.mpr
    have eq : (fun e => (P e,h e)) ∘ Mark=(fun q : S => (base q.val.1,q.val.2)) := by
      funext q;exact Prod.ext (hers q).1 (hers q).2
    rw [eq];exact (base.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)
  have unique (q : S) (p : E) (a : P p=base q.val.1) (b : h p=q.val.2) : Mark q=p :=
    emb.injective (Prod.ext ((hers q).1.trans a.symm) ((hers q).2.trans b.symm))
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  rintro q ⟨z,zgood,px,hx⟩
  obtain ⟨e,zin,ep⟩:=chart z zgood
  let W:=Mark ⁻¹' e.source
  let V:=base ⁻¹' e.target
  have O : IsOpen W:=e.open_source.preimage mcont
  have Ov : IsOpen V:=e.open_target.preimage base.continuous
  have atq : q∈W := by change Mark q∈e.source;rw [unique q z px hx];exact zin
  refine ⟨W,O.mem_nhds atq,?_⟩
  have pin (x : W) : x.val.val.1∈V := by
    have t:=e.map_source x.2
    change base x.val.val.1∈e.target
    rw [←(hers x.val).1,ep]
    exact t
  let back (t : V) : E:=e.symm (base t)
  have bP (t : V) : P (back t)=base t := by rw [ep];exact e.right_inv t.2
  let lift (t : V) : S:=⟨(t,h (back t)),(fiber _).mpr ⟨back t,bP t,rfl⟩⟩
  have liftIn (t : V) : lift t∈W := by
    change Mark (lift t)∈e.source
    rw [unique (lift t) (back t) (bP t) rfl]
    exact e.map_target t.2
  have backcont : Continuous back :=
    (e.continuousOn_symm.comp_continuous (base.continuous.comp continuous_subtype_val) (fun t => t.2))
  have hc : Continuous h := continuous_snd.comp emb.continuous
  let K : W ≃ₜ V := {
    toFun := fun x => ⟨x.val.val.1,pin x⟩
    invFun := fun t => ⟨lift t,liftIn t⟩
    left_inv := by
      intro x
      apply Subtype.ext;apply Subtype.ext
      apply Prod.ext
      · rfl
      change h (e.symm (base x.val.val.1))=x.val.val.2
      rw [←(hers x.val).1,ep,e.left_inv x.2]
      exact (hers x.val).2
    right_inv := fun _ => rfl
    continuous_toFun := ((continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk pin
    continuous_invFun := ((continuous_subtype_val.prodMk (hc.comp backcont)).subtype_mk
      (fun t => (lift t).2)).subtype_mk liftIn }
  exact Ov.isOpenEmbedding_subtypeVal.comp K.isOpenEmbedding
end
end TwoAxisHelicoid.Paper
