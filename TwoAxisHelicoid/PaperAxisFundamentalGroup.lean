import TwoAxisHelicoid.PaperAxisEssential
import TwoAxisHelicoid.CoveringEssentialMap
import TwoAxisHelicoid.OnePointRealPathTopology

/-! The compactified actual complete axis carries a nontrivial class of the
actual fundamental group of the actual topological torus. This is not a
substitute definition of homology and uses no analytic end hypothesis. -/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Function

theorem paper_axis_nontrivial_fundamental_group (s : PaperSurface)
    (axis : ∀ t : ℝ, (![t,0,0] : Fin 3 → ℝ)∈range s.position) :
    ∃ γ : ℝ → s.carrier, IsClosedEmbedding γ ∧
      (∀ t, s.position (γ t)=![t,0,0]) ∧
      ∃ u : C(OnePoint ℝ,PeriodTorus s.modelTorus),
        (∀ z, u z=s.topologicalCompactification (OnePoint.map γ z)) ∧
        (∀ q, ¬ContinuousMap.Homotopic u (.const (OnePoint ℝ) q)) ∧
        ∃ c : FundamentalGroup (OnePoint ℝ) OnePoint.infty,
          FundamentalGroup.map u OnePoint.infty c≠1 := by
  let : LocallyCompactSpace s.carrier := ChartedSpace.locallyCompactSpace ℂ _
  let : PathConnectedSpace (OnePoint ℝ) := onePointReal_pathConnectedSpace
  let : LocallyPathConnectedSpace (OnePoint ℝ) := onePointReal_locallyPathConnectedSpace
  obtain ⟨γ,closed,line,_,noLift⟩ := paper_axis_essential_compactification s axis
  let u : C(OnePoint ℝ,PeriodTorus s.modelTorus) :=
    ⟨s.topologicalCompactification ∘ OnePoint.map γ,
      s.topologicalCompactification.continuous.comp (closed_embedding_onePoint_map closed).continuous⟩
  have noLift' : ¬∃ F : C(OnePoint ℝ,ℂ), periodTorusProjection s.modelTorus ∘ F=u := by
    rintro ⟨F,lift⟩
    exact noLift ⟨F,F.continuous,fun z => congrFun lift z⟩
  refine ⟨γ,closed,line,u,fun _ => rfl,?_,?_⟩
  · intro q null
    obtain ⟨e,rfl⟩ := QuotientAddGroup.mk_surjective q
    exact noLift' (nullhomotopic_map_has_cover_lift
      (periodTorusProjection_isCoveringMap s.modelTorus) u e null)
  · obtain ⟨e,he⟩ := (Quotient.mk_surjective :
      Function.Surjective (periodTorusProjection s.modelTorus)) (u OnePoint.infty)
    exact no_cover_lift_nontrivial_fundamental_group_image
      (periodTorusProjection_isCoveringMap s.modelTorus) u OnePoint.infty e he noLift'

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_axis_nontrivial_fundamental_group
