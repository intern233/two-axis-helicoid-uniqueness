import TwoAxisHelicoid.PaperMultiplierTurningLift
import TwoAxisHelicoid.TorusSignCharacter

/-! The multiplier character is recovered from actual μ-positive lifts,
using the genuine fundamental group of the torus. In particular different
characters cannot define isomorphic square-to-cotangent line bundles. This
classifies the constructed multiplier models; it does not presume that every
spin structure has already been reduced to such a model. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1000000

variable (L : PeriodPair) (χ ψ : L.lattice →+ ZMod 2)

/-- Plane lifts are constructed for every actual torus loop; no lift or
endpoint displacement is assumed in this criterion. -/
theorem closedPositiveDirectionLift_iff_fundamental_character
    (z : ℂ) (γ : Path (periodTorusProjection L z) (periodTorusProjection L z))
    (w : C(unitInterval,Circle)) (hw : w 1=w 0) :
    HasClosedPositiveDirectionLift L χ γ w ↔
      (circleLoopWinding w hw : ZMod 2)=(torusSignCharacter L χ z (.of (.mk γ))).toAdd := by
  obtain ⟨f,ν,hf,h0,h1⟩ := periodTorus_loop_plane_lift L z γ
  rw [torusSignCharacter_of_lift L χ z γ f hf h0 ν h1]
  exact closedPositiveDirectionLift_iff_winding L χ z γ f hf h0 ν h1 w hw

/-- The literal relative-turning-plus-one value is determined by the
actual tangent direction's winding and the actual torus fundamental class. -/
theorem positiveDirection_relativeWinding_fundamental_character
    (z : ℂ) (γ : Path (periodTorusProjection L z) (periodTorusProjection L z))
    (T w : C(unitInterval,Circle)) (hT : T 1=T 0) (hw : w 1=w 0)
    (hp : HasClosedPositiveDirectionLift L χ γ w) :
    (circleLoopWinding (circleLoopQuotient T w) (circleLoopQuotient_closed T w hT hw) : ZMod 2)+1=
      (circleLoopWinding T hT : ZMod 2)+(torusSignCharacter L χ z (.of (.mk γ))).toAdd+1 := by
  obtain ⟨f,ν,hf,h0,h1⟩ := periodTorus_loop_plane_lift L z γ
  rw [torusSignCharacter_of_lift L χ z γ f hf h0 ν h1]
  exact positiveDirection_relativeWinding_add_one L χ z γ f hf h0 ν h1 T w hT hw hp

section Isomorphism
variable (F : (analyticMultiplierBundleCore L χ).TotalSpace ≃ₜ
    (analyticMultiplierBundleCore L ψ).TotalSpace)
    (hμ : ∀ v, multiplierSpinCotangentMap L ψ (F v)=multiplierSpinCotangentMap L χ v)
include F hμ

theorem multiplierSquareHomeomorph_base (v : (analyticMultiplierBundleCore L χ).TotalSpace) :
    (F v).1=v.1 := congrArg (fun q : TorusCotangentTotal L => q.1) (hμ v)

theorem multiplierSquareHomeomorph_coefficient (v : (analyticMultiplierBundleCore L χ).TotalSpace) :
    (show ℂ from (F v).2)^2=(show ℂ from v.2)^2 := by
  have h := congrArg (fun q : TorusCotangentTotal L => (show ℂ →L[ℂ] ℂ from q.2) 1) (hμ v)
  change (show ℂ from (F v).2)^2*1=(show ℂ from v.2)^2*1 at h
  simpa only [mul_one] using h

def multiplierSquareHomeomorph_positive (v : MultiplierPositiveUnit L χ) : MultiplierPositiveUnit L ψ :=
  ⟨F v.1,(multiplierPositiveAtUnit_iff L ψ _).mpr (by
    obtain ⟨r,hr,he⟩ := (multiplierPositiveAtUnit_iff L χ v.1).mp v.2
    exact ⟨r,hr,(multiplierSquareHomeomorph_coefficient L χ ψ F hμ v.1).trans he⟩)⟩

theorem multiplierSquareHomeomorph_positive_continuous :
    Continuous (multiplierSquareHomeomorph_positive L χ ψ F hμ) :=
  (F.continuous.comp continuous_subtype_val).subtype_mk _

theorem multiplierSquareHomeomorph_positive_lift (γ : unitInterval → PeriodTorus L)
    (h : HasClosedPositiveUnitLift L χ γ) : HasClosedPositiveUnitLift L ψ γ := by
  obtain ⟨g,hg,hclosed⟩ := h
  let t : C(unitInterval,MultiplierPositiveUnit L ψ) :=
    ⟨multiplierSquareHomeomorph_positive L χ ψ F hμ ∘ g,
      (multiplierSquareHomeomorph_positive_continuous L χ ψ F hμ).comp g.continuous⟩
  refine ⟨t,?_,congrArg (multiplierSquareHomeomorph_positive L χ ψ F hμ) hclosed⟩
  funext s
  exact (multiplierSquareHomeomorph_base L χ ψ F hμ (g s).1).trans (congrFun hg s)

theorem multiplierSquareHomeomorph_positive_lift_iff (γ : unitInterval → PeriodTorus L) :
    HasClosedPositiveUnitLift L χ γ ↔ HasClosedPositiveUnitLift L ψ γ := by
  have hμinv (v : (analyticMultiplierBundleCore L ψ).TotalSpace) :
      multiplierSpinCotangentMap L χ (F.symm v)=multiplierSpinCotangentMap L ψ v := by
    have h := hμ (F.symm v)
    rw [Homeomorph.apply_symm_apply] at h
    exact h.symm
  exact ⟨multiplierSquareHomeomorph_positive_lift L χ ψ F hμ γ,
    multiplierSquareHomeomorph_positive_lift L ψ χ F.symm hμinv γ⟩

/-- Even a μ-preserving total-space homeomorphism forces equality of
characters. Hence a fortiori an isomorphism of complex line spin structures
cannot identify different characters. No classification theorem is assumed. -/
theorem multiplierSquareHomeomorph_character_eq : χ=ψ := by
  ext ν
  let f : C(unitInterval,ℂ) := ⟨fun s => (s.1 : ℂ)*ν.1,
    (Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const⟩
  have h0 : f 0=0 := by simp [f]
  have h1 : f 1=0+ν.1 := by simp [f]
  have hp1 : periodTorusProjection L (f 1)=periodTorusProjection L 0 := by
    rw [h1]
    exact periodTorusProjection_add_lattice L 0 ν.1 ν.2
  let γ : Path (periodTorusProjection L 0) (periodTorusProjection L 0) :=
    ⟨⟨periodTorusProjection L ∘ f,QuotientAddGroup.continuous_mk.comp f.continuous⟩,
      by change periodTorusProjection L (f 0)=_; rw [h0],hp1⟩
  have he : χ ν=0 ↔ ψ ν=0 :=
    (closedPositiveUnitLift_iff_character L χ 0 γ f rfl h0 ν h1).symm.trans
      ((multiplierSquareHomeomorph_positive_lift_iff L χ ψ F hμ γ).trans
        (closedPositiveUnitLift_iff_character L ψ 0 γ f rfl h0 ν h1))
  rcases zmod_two_cases (χ ν) with hc | hc <;>
    rcases zmod_two_cases (ψ ν) with hp | hp <;> simp_all

end Isomorphism

/-- Classification of the constructed multiplier square maps by their
actual lattice characters. The reverse map is the actual identity homeomorphism. -/
theorem multiplier_square_homeomorphism_iff_character :
    (∃ F : (analyticMultiplierBundleCore L χ).TotalSpace ≃ₜ (analyticMultiplierBundleCore L ψ).TotalSpace,
      ∀ v, multiplierSpinCotangentMap L ψ (F v)=multiplierSpinCotangentMap L χ v) ↔ χ=ψ := by
  constructor
  · rintro ⟨F,hF⟩
    exact multiplierSquareHomeomorph_character_eq L χ ψ F hF
  · rintro rfl
    exact ⟨Homeomorph.refl _,fun _ => rfl⟩


def latticeCharacterFromPair (a : ZMod 2 × ZMod 2) : L.lattice →+ ZMod 2 where
  toFun ν := ((L.latticeEquivProd ν).1 : ZMod 2)*a.1+((L.latticeEquivProd ν).2 : ZMod 2)*a.2
  map_zero' := by simp
  map_add' ν η := by
    simp only [map_add,Prod.fst_add,Prod.snd_add,Int.cast_add]
    ring

/-- The two generator values parametrize all actual lattice characters. -/
def latticeCharacterPairEquiv : (L.lattice →+ ZMod 2) ≃ ZMod 2 × ZMod 2 where
  toFun χ := (χ (periodGeneratorPeriod L 0),χ (periodGeneratorPeriod L 1))
  invFun := latticeCharacterFromPair L
  right_inv a := by simp [latticeCharacterFromPair,periodGeneratorPeriod]
  left_inv χ := by
    ext ν
    have hv : ν=(L.latticeEquivProd ν).1 • periodGeneratorPeriod L 0+
        (L.latticeEquivProd ν).2 • periodGeneratorPeriod L 1 := by
      apply L.latticeEquivProd.injective
      simp [periodGeneratorPeriod]
    have hh := congrArg χ hv
    rw [map_add,map_zsmul,map_zsmul] at hh
    exact (by simpa only [latticeCharacterFromPair,AddMonoidHom.coe_mk,ZeroHom.coe_mk,zsmul_eq_mul] using hh.symm)

def multiplierSpinModelSetoid : Setoid (L.lattice →+ ZMod 2) where
  r χ ψ := ∃ F : (analyticMultiplierBundleCore L χ).TotalSpace ≃ₜ (analyticMultiplierBundleCore L ψ).TotalSpace,
    ∀ v, multiplierSpinCotangentMap L ψ (F v)=multiplierSpinCotangentMap L χ v
  iseqv := ⟨
    fun χ => (multiplier_square_homeomorphism_iff_character L χ χ).mpr rfl,
    fun {χ ψ} h => (multiplier_square_homeomorphism_iff_character L ψ χ).mpr
      ((multiplier_square_homeomorphism_iff_character L χ ψ).mp h).symm,
    fun {χ ψ η} h k => (multiplier_square_homeomorphism_iff_character L χ η).mpr
      (((multiplier_square_homeomorphism_iff_character L χ ψ).mp h).trans
        ((multiplier_square_homeomorphism_iff_character L ψ η).mp k))⟩

def multiplierSpinModelClassEquiv : Quotient (multiplierSpinModelSetoid L) ≃ (L.lattice →+ ZMod 2) where
  toFun := Quotient.lift id (fun χ ψ h => (multiplier_square_homeomorphism_iff_character L χ ψ).mp h)
  invFun := Quotient.mk _
  left_inv q := Quotient.inductionOn q (fun _ => rfl)
  right_inv _ := rfl

/-- There are exactly four isomorphism classes among the actual constructed
multiplier square-to-cotangent bundles. The equivalence relation is defined by
actual μ-preserving homeomorphisms, rather than equality of formal labels. -/
theorem multiplierSpinModelClass_card : Nat.card (Quotient (multiplierSpinModelSetoid L))=4 := by
  rw [Nat.card_congr ((multiplierSpinModelClassEquiv L).trans (latticeCharacterPairEquiv L))]
  norm_num [Nat.card_prod]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.closedPositiveDirectionLift_iff_fundamental_character
#print axioms TwoAxisHelicoid.Paper.positiveDirection_relativeWinding_fundamental_character
#print axioms TwoAxisHelicoid.Paper.multiplier_square_homeomorphism_iff_character

#print axioms TwoAxisHelicoid.Paper.multiplierSpinModelClass_card
