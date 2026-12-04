import TwoAxisHelicoid.PaperSmoothingSpectatorParameters
import TwoAxisHelicoid.PaperActualSelfSmoothingMultiplicity
import TwoAxisHelicoid.PaperJoinedCrossingCorrectedSpin

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Bundle
open scoped Topology ContDiff Manifold
theorem actual_split_preserves_fiber_parameters {Y : Type} [TopologicalSpace Y]
    (u w₁ w₂ : C(OrientationCircle,Y)) (k₁ k₂ : ℝ → Y) {δ s : ℝ}
    (hp : 0<δ) (small₁ : 8*δ < 1-s) (small₂ : 8*δ < s)
    (v₁ : ∀ t∈Icc (0:ℝ) 1,w₁ (t : OrientationCircle)=
        selfCrossingComponentTimeline (fun q=>u (spinShiftedParameter s q)) k₁ δ (1-s) (selfCrossingCurveDuration δ (1-s)*t))
    (v₂ : ∀ t∈Icc (0:ℝ) 1,w₂ (t : OrientationCircle)=
        selfCrossingComponentTimeline (fun q=>u (spinCircleParameter q)) k₂ δ s (selfCrossingCurveDuration δ s*t)) :
    SpinFiberParam (Sum.elim (⇑w₁) (⇑w₂)) (spinResolvedMap u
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
  refine ⟨packed.symm.trans split,?_⟩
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

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem actual_join_preserves_fiber_parameters (u v w : C(OrientationCircle,Y)) {W : Set Y}
    (R : SurfaceCrossingResolution (circleRealParameter u) (circleRealParameter v) W) (small : R.scale<1/8)
    (values : ∀ t∈Icc (0:ℝ) 1,w (t : OrientationCircle)=crossingJoinedTimeline R (crossingTotalDuration R.scale*t)) :
    SpinFiberParam (⇑w) (spinResolvedMap (spinPairCircleMap u v)
      (spinCutExterior spinLeftCircleTime spinRightCircleTime R.scale) R.first R.second) := by
  let J := Icc (2*R.scale) (1-2*R.scale)
  let K := Ioo (-1:ℝ) 2
  obtain ⟨e,e₁,e₂,e₃,e₄⟩ := joinedCircle_parameter_equivalence u v w R small values
  obtain ⟨b,b₁,b₂⟩ := joined_exterior_parameter_equivalence R.scale_pos small
  let split := (Equiv.sumSumSumComm J K J K).trans (Equiv.sumCongr b (Equiv.refl _))
  let D := spinResolvedMap (spinPairCircleMap u v) (spinCutExterior spinLeftCircleTime spinRightCircleTime R.scale)
    R.first R.second
  let φ := e.symm.trans split
  have comm (x : OrientationCircle) : w x=D (φ x) := by
    obtain ⟨z,rfl⟩ := e.surjective x
    change w (e z)=D (split (e.symm (e z)))
    rw [Equiv.symm_apply_apply]
    rcases z with (t|t)|(t|t)
    · change w (e (Sum.inl (Sum.inl t)))=spinPairCircleMap u v (b (Sum.inl t)).val
      rw [e₁,b₁]
      rfl
    · exact e₂ t
    · change w (e (Sum.inr (Sum.inl t)))=spinPairCircleMap u v (b (Sum.inr t)).val
      rw [e₃,b₂]
      rfl
    · exact e₄ t
  exact ⟨φ,comm⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_split_preserves_fiber_parameters
#print axioms TwoAxisHelicoid.Paper.actual_join_preserves_fiber_parameters
