import TwoAxisHelicoid.PaperSelfCrossingComponentParameters
import TwoAxisHelicoid.PaperSelfCrossingExteriorParameters

/-! Count the multiple points of the actual two closed loops, using their complete
parameters and retaining both sides of every cut. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set
open scoped Topology

private theorem multipleImage_param {X X' Y : Type*} (A : X → Y) (B : X' → Y)
    (e : X ≃ X') (comm : ∀ x,A x=B (e x)) :
    spinCurveMultipleImage A=spinCurveMultipleImage B := by
  ext p
  constructor
  · rintro ⟨s,t,ne,hs,ht⟩
    exact ⟨e s,e t,fun h=>ne (e.injective h),(comm s).symm.trans hs,(comm t).symm.trans ht⟩
  · rintro ⟨s,t,ne,hs,ht⟩
    obtain ⟨a,rfl⟩ := e.surjective s
    obtain ⟨b,rfl⟩ := e.surjective t
    exact ⟨a,b,fun h=>ne (congrArg e h),(comm a).trans hs,(comm b).trans ht⟩

theorem actual_self_smoothing_multiple_image {Y : Type} [TopologicalSpace Y]
    (u w₁ w₂ : C(OrientationCircle,Y)) (k₁ k₂ : ℝ → Y) {δ s : ℝ}
    (hp : 0<δ) (small₁ : 8*δ < 1-s) (small₂ : 8*δ < s)
    (v₁ : ∀ t∈Icc (0:ℝ) 1,w₁ (t : OrientationCircle)=
        selfCrossingComponentTimeline (fun q=>u (spinShiftedParameter s q)) k₁ δ (1-s) (selfCrossingCurveDuration δ (1-s)*t))
    (v₂ : ∀ t∈Icc (0:ℝ) 1,w₂ (t : OrientationCircle)=
        selfCrossingComponentTimeline (fun q=>u (spinCircleParameter q)) k₂ δ s (selfCrossingCurveDuration δ s*t)) :
    spinCurveMultipleImage (Sum.elim (⇑w₁) (⇑w₂)) =
      spinCurveMultipleImage (spinResolvedMap u
        (spinCutExterior spinCircleParameter (spinShiftedParameter s) δ) k₁ k₂) := by
  let J₁ := Icc (2*δ) (1-s-2*δ)
  let J₂ := Icc (2*δ) (s-2*δ)
  let K := Ioo (-1:ℝ) 2
  obtain ⟨e₁,h₁,k₁'⟩ := selfCrossingComponent_parameter_equivalence w₁ _ _ hp small₁ v₁
  obtain ⟨e₂,h₂,k₂'⟩ := selfCrossingComponent_parameter_equivalence w₂ _ _ hp small₂ v₂
  obtain ⟨b,b₁,b₂⟩ := selfCrossing_exterior_parameter_equivalence hp small₁ small₂
  let packed := Equiv.sumCongr e₁ e₂
  let split := (Equiv.sumSumSumComm J₁ K J₂ K).trans (Equiv.sumCongr b (Equiv.refl _))
  let A := Sum.elim (⇑w₁) (⇑w₂)
  let B := spinResolvedMap u (spinCutExterior spinCircleParameter (spinShiftedParameter s) δ) k₁ k₂
  apply multipleImage_param A B (packed.symm.trans split)
  intro v
  obtain ⟨z,rfl⟩ := packed.surjective v
  rw [Equiv.trans_apply,Equiv.symm_apply_apply]
  rcases z with (t|t)|(t|t)
  · change w₁ (e₁ (Sum.inl t)) = u (b (Sum.inl t)).val
    rw [h₁,b₁]
  · exact k₁' t
  · change w₂ (e₂ (Sum.inl t)) = u (b (Sum.inr t)).val
    rw [h₂,b₂]
  · exact k₂' t

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_self_smoothing_multiple_image
