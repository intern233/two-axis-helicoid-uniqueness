import TwoAxisHelicoid.PaperAsymptoticLineRuling
import TwoAxisHelicoid.PaperTwoLinesMeet

/-! The two ORIGINAL lines in Proposition4.5 are the axis and a ruling
of the SAME supplied weak positional asymptote. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace
set_option maxHeartbeats 1600000

theorem paper_orthogonal_lines_meet (s : PaperSurface)
    {ℓ₁ ℓ₂ : Set E3} {v₁ v₂ : E3}
    (h₁ : IsLineWithDirection ℓ₁ v₁) (h₂ : IsLineWithDirection ℓ₂ v₂)
    (orth : ⟪v₁,v₂⟫=0) (sub₁ : ℓ₁⊆s.image) (sub₂ : ℓ₂⊆s.image) :
    (ℓ₁∩ℓ₂).Nonempty := by
  obtain ⟨hv,A,rfl⟩ := h₁
  obtain ⟨hw,B,rfl⟩ := h₂
  have coords (a v : E3) (sub : (range fun r : ℝ => a+r • v)⊆s.image) (r : ℝ) :
      WithLp.ofLp a+r • WithLp.ofLp v∈range s.position := by
    obtain ⟨q,hq⟩ := sub ⟨r,rfl⟩
    refine ⟨q,?_⟩
    exact congrArg WithLp.ofLp hq
  obtain ⟨r,t,eq⟩ := s.orthogonal_lines_meet (WithLp.ofLp A) (WithLp.ofLp B)
    (WithLp.ofLp v₁) (WithLp.ofLp v₂) (ofLp_ne_zero hv) (ofLp_ne_zero hw)
    (by rwa [← inner_eq_dot]) (coords A v₁ sub₁) (coords B v₂ sub₂)
  refine ⟨A+r • v₁,⟨r,rfl⟩,⟨t,?_⟩⟩
  have e:=congrArg coordinateToEuclidean eq
  simpa only [map_add,map_smul,coord_ofLp] using e.symm

theorem paper_given_asymptote_axes (s : PaperSurface)
    {ℓ₁ ℓ₂ : Set E3} {v₁ v₂ : E3}
    (h₁ : IsLineWithDirection ℓ₁ v₁) (h₂ : IsLineWithDirection ℓ₂ v₂)
    (orth : ⟪v₁,v₂⟫=0) (sub₁ : ℓ₁⊆s.image) (sub₂ : ℓ₂⊆s.image)
    (U : E3 ≃ᵢ E3) {p : ℝ} (hp : p≠0)
    (asymptote : DistTendsToZero s.image (U '' helicoidSurface p)) :
    (ℓ₁=U '' x3Axis ∧ ∃ h,ℓ₂=U '' helicoidRuling p h) ∨
      (ℓ₂=U '' x3Axis ∧ ∃ h,ℓ₁=U '' helicoidRuling p h) := by
  have asym (ℓ : Set E3) (sub : ℓ⊆s.image) :
      DistTendsToZero (U.symm '' ℓ) (helicoidSurface p) := by
    have hd : DistTendsToZero ℓ (U '' helicoidSurface p) := fun ε hε => by
      obtain ⟨R,hR⟩ := asymptote ε hε
      exact ⟨R,fun x hx hn => hR x (sub hx) hn⟩
    have h:=dist_isometry_image' U.symm hd
    simpa only [image_image,U.symm_apply_apply,image_id'] using h
  have meets : ((U.symm '' ℓ₁)∩(U.symm '' ℓ₂)).Nonempty := by
    obtain ⟨x,hx,hxx⟩ := paper_orthogonal_lines_meet s h₁ h₂ orth sub₁ sub₂
    exact ⟨U.symm x,mem_image_of_mem U.symm hx,mem_image_of_mem U.symm hxx⟩
  have o : ⟪U.symm.toRealAffineIsometryEquiv.linearIsometryEquiv v₁,
      U.symm.toRealAffineIsometryEquiv.linearIsometryEquiv v₂⟫=0 := by
    rw [LinearIsometryEquiv.inner_map_map];exact orth
  have back (A B : Set E3) (eq : U.symm '' A=B) : A=U '' B := by
    have h:=congrArg (fun C : Set E3 => U '' C) eq
    simpa only [image_image,U.apply_symm_apply,image_id'] using h
  rcases paper_lemma_3_8_part2 hp (line_isometry U.symm h₁) (line_isometry U.symm h₂)
    (asym ℓ₁ sub₁) (asym ℓ₂ sub₂) meets o with ⟨ax,h,ru⟩ | ⟨ax,h,ru⟩
  · exact Or.inl ⟨back _ _ ax,h,back _ _ ru⟩
  · exact Or.inr ⟨back _ _ ax,h,back _ _ ru⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_given_asymptote_axes
