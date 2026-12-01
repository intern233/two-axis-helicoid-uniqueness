import TwoAxisHelicoid.OrientationCircleInvolution
import TwoAxisHelicoid.TorusOrientationCircleLift
import TwoAxisHelicoid.ProperLineCompactification

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function

/-- The actual parametrized compactification of a proper essential line
has an actual nonzero period in the universal covering plane. -/
theorem compactified_essential_line_orientation_period
    {M : Type*} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
    (L : PeriodPair) (T : OnePoint M ≃ₜ PeriodTorus L)
    (γ : ℝ → M) (closed : IsClosedEmbedding γ)
    (noLift : ¬∃ F : OnePoint ℝ → ℂ, Continuous F ∧
      ∀ z, periodTorusProjection L (F z)=T (OnePoint.map γ z)) :
    ∃ (u : C(OrientationCircle,PeriodTorus L)) (ξ : ℝ → ℂ),
      (∀ q, u q=T (OnePoint.map γ (onePointRealOrientationCircle.symm q))) ∧
      IsClosedEmbedding ξ ∧
      (∀ t, periodTorusProjection L (ξ t)=u (t : OrientationCircle)) ∧
      ∃ ω : ℂ, ω∈L.lattice ∧ ω≠0 ∧ ∀ t, ξ (t+1)=ξ t+ω := by
  let H := onePointRealOrientationCircle
  let J := T ∘ OnePoint.map γ
  have embeddedJ : IsEmbedding J := T.isEmbedding.comp (closed_embedding_onePoint_map closed)
  let u : C(OrientationCircle,PeriodTorus L) :=
    ⟨J ∘ H.symm,embeddedJ.continuous.comp H.symm.continuous⟩
  have noLift' : ¬∃ F : C(OrientationCircle,ℂ), periodTorusProjection L ∘ F=u := by
    rintro ⟨F,lift⟩
    apply noLift
    refine ⟨F ∘ H,F.continuous.comp H.continuous,?_⟩
    intro z
    have equal := congrFun lift (H z)
    simpa only [u,ContinuousMap.coe_mk,Function.comp_apply,H.symm_apply_apply,J] using equal
  obtain ⟨ξ,proper,projection,ω,member,nonzero,period⟩ :=
    essential_orientation_circle_has_nonzero_period L u (embeddedJ.comp H.symm.isEmbedding) noLift'
  exact ⟨u,ξ,fun _ => rfl,proper,projection,ω,member,nonzero,period⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.compactified_essential_line_orientation_period
