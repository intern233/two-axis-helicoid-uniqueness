import TwoAxisHelicoid.PaperEverySufficientlyLowReturnOverARegularClosedCentralFacePathOnAnyOneGenuinePrimaryGapLeafHasAThirdCrossingOfThatVerySameLeafStrictlyBetweenTheTwoEndpoints
noncomputable section
namespace TwoAxisHelicoid.Paper
open Function Set
/-- Initial strict interleaving forbids opposite handedness, and two-way height order transport then forces pointwise strict interleaving during every entire turn. -/
theorem two_coherent_descending_turn_families_with_one_initially_interleaved_seed_and_two_way_strict_order_transport_have_the_same_orientation_and_interleave_through_every_whole_turn
    {M:Type*}(H:M→ℝ)(z u:ℕ→M)(γ χ:ℕ→unitInterval→M)
    (ud:StrictAnti (H ∘ u))(lo:H (z 1)<H (u 0))(hi:H (u 0)<H (z 0))
    (zg:(∀i,γ i 0=z i ∧ γ i 1=z (i+1)) ∨ (∀i,γ i 1=z i ∧ γ i 0=z (i+1)))
    (ug:(∀i,χ i 0=u i ∧ χ i 1=u (i+1)) ∨ (∀i,χ i 1=u i ∧ χ i 0=u (i+1)))
    (transp:∀i j s t,H (γ i s)<H (χ j s) ↔ H (γ i t)<H (χ j t))
    (transp':∀i j s t,H (χ j s)<H (γ i s) ↔ H (χ j t)<H (γ i t)):
    ((∀i,γ i 0=z i ∧ γ i 1=z (i+1) ∧ χ i 0=u i ∧ χ i 1=u (i+1)) ∨
     (∀i,γ i 1=z i ∧ γ i 0=z (i+1) ∧ χ i 1=u i ∧ χ i 0=u (i+1))) ∧
    ∀k t,H (γ (k+1) t)<H (χ k t) ∧ H (χ k t)<H (γ k t):=by
  have prove(s t:unitInterval)(gs:∀i,γ i s=z i ∧ γ i t=z (i+1))
      (hs:(∀i,χ i s=u i ∧ χ i t=u (i+1)) ∨ (∀i,χ i t=u i ∧ χ i s=u (i+1))):
      (∀i,γ i s=z i ∧ γ i t=z (i+1) ∧ χ i s=u i ∧ χ i t=u (i+1)) ∧
        ∀k v,H (γ (k+1) v)<H (χ k v) ∧ H (χ k v)<H (γ k v):=by
    have forward:∀i,χ i s=u i ∧ χ i t=u (i+1):=by
      rcases hs with f|b
      · exact f
      · have lt:H (χ 0 s)<H (γ 0 s):=by rw [(b 0).2,(gs 0).1];exact (ud (show 0<0+1 by decide)).trans hi
        have bad:=(transp' 0 0 s t).mp lt
        rw [(b 0).1,(gs 0).2] at bad
        exact False.elim (lo.not_gt bad)
    have base(k:ℕ):H (z (k+1))<H (u k) ∧ H (u k)<H (z k):=by
      induction k with
      | zero=>exact ⟨lo,hi⟩
      | succ k ih=>
        have a:H (γ (k+1) s)<H (χ k s):=by rw [(gs _).1,(forward _).1];exact ih.1
        have b:H (χ k s)<H (γ k s):=by rw [(gs _).1,(forward _).1];exact ih.2
        have ap:=(transp (k+1) k s t).mp a
        have bp:=(transp' k k s t).mp b
        rw [(gs _).2,(forward _).2] at ap bp
        exact ⟨ap,bp⟩
    refine ⟨fun i=>⟨(gs i).1,(gs i).2,forward i⟩,?_⟩
    intro k v
    refine ⟨(transp (k+1) k s v).mp ?_,(transp' k k s v).mp ?_⟩ <;>rw [(gs _).1,(forward _).1]
    · exact (base k).1
    · exact (base k).2
  rcases zg with f|b
  · obtain ⟨a,h⟩:=prove 0 1 f ug
    exact ⟨Or.inl a,h⟩
  · obtain ⟨a,h⟩:=prove 1 0 b ug.symm
    exact ⟨Or.inr a,h⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_coherent_descending_turn_families_with_one_initially_interleaved_seed_and_two_way_strict_order_transport_have_the_same_orientation_and_interleave_through_every_whole_turn

