import TwoAxisHelicoid.PaperSpinFiniteDeletedDomains
import TwoAxisHelicoid.PaperSpinSurfacePointMotions
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped Topology ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- Any two labelled configurations of distinct points in a connected open
surface region are matched in their given order by a single compactly
supported ambient smooth diffeomorphism. -/
theorem spin_finite_points_match {ι:Type*} (U:Set Y) (op:IsOpen U) (pre:IsPreconnected U)
    (P Q:ι→Y) (A:Finset ι) (injP:Set.InjOn P (A:Set ι)) (injQ:Set.InjOn Q (A:Set ι))
    (inP:∀ i∈A,P i∈U) (inQ:∀ i∈A,Q i∈U):
    ∃ (H:Y ≃ₘ^∞⟮Rp,Rp⟯ Y) (K:Set Y),IsCompact K ∧ K⊆U ∧
      (∀i∈A,H (P i)=Q i) ∧ ∀z∉K,H z=z := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨Diffeomorph.refl Rp Y ∞,∅,isCompact_empty,empty_subset _,by simp,fun _ _=>rfl⟩
  | @insert a S fresh ih =>
    have sub:(S:Set ι)⊆(↑(insert a S:Finset ι):Set ι):=fun _ hi=>Finset.mem_insert_of_mem hi
    obtain ⟨H,K,kc,ku,matchS,offH⟩:=ih (injP.mono sub) (injQ.mono sub)
      (fun i hi=>inP i (sub hi)) (fun i hi=>inQ i (sub hi))
    let D:=S.image Q
    let W:=U \ (D:Set Y)
    have wo:IsOpen W:=op.sdiff D.finite_toSet.isClosed
    have wc:IsPreconnected W:=spin_connected_domain_delete_finite U op pre D
    have am:a∈insert a S:=Finset.mem_insert_self a S
    have hp:H (P a)∈U:=by
      by_contra outside
      have h:H (P a)∉K:=fun h=>outside (ku h)
      have eq:H (P a)=P a:=H.injective (offH _ h)
      exact outside (eq.symm ▸ inP a am)
    have wP:H (P a)∈W:=by
      refine ⟨hp,?_⟩
      rintro mem
      obtain ⟨j,hj,eq⟩:=Finset.mem_image.mp mem
      have same:P j=P a:=H.injective ((matchS j hj).trans eq)
      exact fresh ((injP (sub hj) am same) ▸ hj)
    have wQ:Q a∈W:=by
      refine ⟨inQ a am,?_⟩
      intro mem
      obtain ⟨j,hj,eq⟩:=Finset.mem_image.mp mem
      exact fresh ((injQ (sub hj) am eq) ▸ hj)
    obtain ⟨J,T,tc,tw,move,offJ⟩:=spin_connected_domain_moves_points W wo wc wP wQ
    refine ⟨H.trans J,K∪T,kc.union tc,union_subset ku (fun _ h=>(tw h).1),?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with eq|h
      · subst i;exact move
      · have qT:Q i∉T:=fun z=>(tw z).2 (Finset.mem_image_of_mem Q h)
        exact (congrArg J (matchS i h)).trans (offJ _ qT)
    · intro z off
      exact (congrArg J (offH z (fun h=>off (Or.inl h)))).trans (offJ z (fun h=>off (Or.inr h)))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_finite_points_match
