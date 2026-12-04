import TwoAxisHelicoid.PaperSpinQuarticExteriorArcs
import TwoAxisHelicoid.PaperSpinSaddleClosedPieces

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Topology Complex Filter Manifold Function
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)

theorem spinQuarticLobe_sign (b:Bool) {t:ℝ} (ht:t^2<1) :
    decide (0<(spinQuarticLobe b t).im)=b :=
  spinMorseArm_read_sign b (Real.sqrt_pos.mpr (by linarith))

theorem spinQuarticLobes_disjoint {u:ℝ} (up:0<u) (small:u^2<1/4) :
    Disjoint (spinQuarticLobe false '' Icc (-spinQuarticLobeLimit u) (spinQuarticLobeLimit u))
      (spinQuarticLobe true '' Icc (-spinQuarticLobeLimit u) (spinQuarticLobeLimit u)) := by
  have inside {q:ℝ} (hq:q∈Icc (-spinQuarticLobeLimit u) (spinQuarticLobeLimit u)):q^2<1:=by
    have ineq:|q|^2≤(spinQuarticLobeLimit u)^2:=(sq_le_sq₀ (abs_nonneg _) (spinQuarticLobeLimit_pos u).le).mpr (abs_le.mpr hq)
    rw [sq_abs,spinQuarticLobeLimit_sq] at ineq
    exact ineq.trans_lt (spinQuarticLobeDenom_bounds up small).2
  apply disjoint_left.mpr
  rintro y ⟨t,ht,rfl⟩ ⟨v,hv,eq⟩
  have h:=congrArg (fun z:ℂ=>decide (0<z.im)) eq
  rw [spinQuarticLobe_sign true (inside hv),spinQuarticLobe_sign false (inside ht)] at h
  exact Bool.noConfusion h

theorem spinQuartic_saddle_exterior {a:ℝ} (ap:0<a) (small:(3*a)^2<1/4) :
    Nonempty (SpinSaddleExteriorCoordinates spinPlanarMorseHeight 0 a spinPlanarSaddleChart true Empty) := by
  let A:=spinSaddlePhysicalArm spinPlanarSaddleChart a 1 true
  choose P ranges using (fun n=>spinQuarticLobe_exteriorArcs (e:=1) n ap small)
  let ev:SpinMorseExteriorParameters Empty→ℂ:=Sum.elim (fun x=>nomatch x.1) (fun x=>(P x.1).path x.2)
  have cont:Continuous ev:=by
    apply Continuous.sumElim
    · exact continuous_sigma_iff.mpr (fun x=>nomatch x)
    · apply continuous_prod_of_discrete_left.mpr
      intro n
      exact continuous_iff_continuousAt.mpr (fun t=>((P n).regular t.1 t.2).smooth.continuousAt.comp continuous_subtype_val.continuousAt)
  have apart:=spinQuarticLobes_disjoint (show 0<3*a by positivity) small
  have dis:Disjoint ((P true).path '' Icc 0 1) ((P false).path '' Icc 0 1):=by
    rw [ranges,ranges];exact apart
  have inj:Injective ev:=by
    rintro (⟨i,t⟩|⟨b,t⟩) (⟨j,u⟩|⟨e,u⟩) eq
    · exact nomatch i
    · exact nomatch i
    · exact nomatch j
    · change (P b).path t=(P e).path u at eq
      by_cases h:b=e
      · subst e
        exact congrArg (fun v:Icc (0:ℝ) 1=>Sum.inr (b,v)) (Subtype.ext ((P b).injective t.2 u.2 eq))
      · cases b <;> cases e
        · exact False.elim (h rfl)
        · exact False.elim (disjoint_left.mp dis ⟨u.1,u.2,rfl⟩ (eq ▸ (show (P false).path t∈_ from ⟨t.1,t.2,rfl⟩)))
        · exact False.elim (disjoint_left.mp dis ⟨t.1,t.2,rfl⟩ (eq.symm ▸ (show (P false).path u∈_ from ⟨u.1,u.2,rfl⟩)))
        · exact False.elim (h rfl)
  have vr:range ev=(spinPlanarMorseHeight ⁻¹' {0}) \ spinSaddleCutSquare spinPlanarSaddleChart a:=by
    rw [spinQuarticLobe_exterior ap small]
    ext z
    constructor
    · rintro ⟨(⟨i,t⟩|⟨b,t⟩),rfl⟩
      · exact nomatch i
      · apply mem_iUnion.mpr
        exact ⟨!b,ranges b ▸ (show (P b).path t∈(P b).path '' Icc 0 1 from ⟨t.1,t.2,rfl⟩)⟩
    · intro hz
      obtain ⟨b,hb⟩:=mem_iUnion.mp hz
      have hP:z∈(P (!b)).path '' Icc 0 1:=by simpa only [ranges,Bool.not_not] using hb
      obtain ⟨t,ht,rfl⟩:=hP
      exact ⟨Sum.inr (!b,⟨t,ht⟩),rfl⟩
  let E:= (cont.isClosedEmbedding inj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr vr)
  exact ⟨1,(fun i=>nomatch i),P,E,(fun i=>nomatch i),(fun _ _=>rfl)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinQuartic_saddle_exterior
