import TwoAxisHelicoid.PaperSpecifiedAsymptoteGraph
import TwoAxisHelicoid.PaperGivenAsymptoteAxes

/-! Proposition4.5 with its full original-line and supplied-asymptote
quantifiers. Existence of such an asymptote from raw topology alone is the
separate Construction-Theorem2.9(4), not an assumption hidden here. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace
set_option maxHeartbeats 1600000

/-- A ruling in a Euclidean presentation of the actual given helicoid;
representation independence is established in PaperHelicoidRulings. -/
def IsHelicoidRuling (H ℓ : Set E3) : Prop :=
  ∃ (U : E3 ≃ᵢ E3) (p h : ℝ),p≠0 ∧ H=U '' helicoidSurface p ∧ ℓ=U '' helicoidRuling p h

theorem paper_proposition_4_5 {M H ℓ₁ ℓ₂ : Set E3} {v₁ v₂ : E3}
    (surface : IsEmbeddedMinimalPuncturedTorus M)
    (h₁ : IsLineWithDirection ℓ₁ v₁) (h₂ : IsLineWithDirection ℓ₂ v₂)
    (orth : ⟪v₁,v₂⟫=0) (sub₁ : ℓ₁⊆M) (sub₂ : ℓ₂⊆M)
    (helicoid : IsHelicoid H) (asymptote : DistTendsToZero M H) :
    HasC1GraphEnd M H ∧
      ((IsHelicoidWithAxis H ℓ₁ ∧ IsHelicoidRuling H ℓ₂) ∨
       (IsHelicoidWithAxis H ℓ₂ ∧ IsHelicoidRuling H ℓ₁)) ∧ InClassC M := by
  obtain ⟨s,rfl⟩ := surface
  have graph := paper_given_asymptote_has_c1_graph s helicoid asymptote
    ⟨ℓ₁,ℓ₂,v₁,v₂,h₁,h₂,orth,sub₁,sub₂⟩
  obtain ⟨Z,U,p,hp,rfl,_⟩ := helicoid
  refine ⟨graph,?_⟩
  rcases paper_given_asymptote_axes s h₁ h₂ orth sub₁ sub₂ U hp asymptote with
    ⟨ax,h,ru⟩ | ⟨ax,h,ru⟩
  · have axis : IsHelicoidWithAxis (U '' helicoidSurface p) ℓ₁ := ⟨U,p,hp,rfl,ax⟩
    exact ⟨Or.inl ⟨axis,U,p,h,hp,rfl,ru⟩,
      ⟨⟨s,rfl⟩,U '' helicoidSurface p,ℓ₁,ℓ₂,v₁,v₂,axis,graph,sub₁,h₁,h₂,sub₂,
        by rw [real_inner_comm];exact orth⟩⟩
  · have axis : IsHelicoidWithAxis (U '' helicoidSurface p) ℓ₂ := ⟨U,p,hp,rfl,ax⟩
    exact ⟨Or.inr ⟨axis,U,p,h,hp,rfl,ru⟩,
      ⟨⟨s,rfl⟩,U '' helicoidSurface p,ℓ₂,ℓ₁,v₂,v₁,axis,graph,sub₂,h₂,h₁,sub₁,orth⟩⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_proposition_4_5
