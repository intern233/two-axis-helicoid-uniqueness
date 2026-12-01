import TwoAxisHelicoid.PaperAxisEssential
import TwoAxisHelicoid.TorusEssentialCircleProperLift

/-! The actual complete axis, in the actual torus compactification, has
a proper embedded plane lift with a nonzero lattice period. This period
is topological; it is not an asymptotic helicoid pitch or a chosen end axis. -/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Function Real

theorem paper_axis_has_proper_periodic_plane_lift (s : PaperSurface)
    (axis : ∀ t : ℝ, (![t,0,0] : Fin 3 → ℝ)∈range s.position) :
    ∃ γ : ℝ → s.carrier, IsClosedEmbedding γ ∧
      (∀ t, s.position (γ t)=![t,0,0]) ∧
      ∃ F : ℝ → ℂ, IsClosedEmbedding F ∧
        (∀ t, periodTorusProjection s.modelTorus (F t)=
          s.topologicalCompactification (OnePoint.map γ
            (onePointRealComplexCircle.symm (Circle.exp t)))) ∧
        ∃ ω : ℂ, ω∈s.modelTorus.lattice ∧ ω≠0 ∧
          (∀ t, F (t+2*π)=F t+ω) ∧
          ∃ B : ℝ, ∀ t, ‖F t-(t/(2*π)) • ω‖≤B := by
  let : LocallyCompactSpace s.carrier := ChartedSpace.locallyCompactSpace ℂ _
  obtain ⟨γ,closed,line,_,noLift⟩ := paper_axis_essential_compactification s axis
  let H : Circle ≃ₜ OnePoint ℝ := onePointRealComplexCircle.symm
  let J := s.topologicalCompactification ∘ OnePoint.map γ
  have embeddedJ : IsEmbedding J :=
    s.topologicalCompactification.isEmbedding.comp (closed_embedding_onePoint_map closed)
  let u : C(Circle,PeriodTorus s.modelTorus) := ⟨J ∘ H,embeddedJ.continuous.comp H.continuous⟩
  have noLift' : ¬∃ G : C(Circle,ℂ), periodTorusProjection s.modelTorus ∘ G=u := by
    rintro ⟨G,projection⟩
    apply noLift
    refine ⟨G ∘ H.symm,G.continuous.comp H.symm.continuous,?_⟩
    intro z
    have equal := congrFun projection (H.symm z)
    change periodTorusProjection s.modelTorus (G (H.symm z))=J (H (H.symm z)) at equal
    simpa only [H.apply_symm_apply,J,Function.comp_apply] using equal
  obtain ⟨F,embedded,projection,ω,lattice,nonzero,period,B,bound⟩ :=
    essential_embedded_torus_circle_has_proper_line_lift s.modelTorus u
      (embeddedJ.comp H.isEmbedding) noLift'
  exact ⟨γ,closed,line,F,embedded,projection,ω,lattice,nonzero,period,B,bound⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_axis_has_proper_periodic_plane_lift
