import TwoAxisHelicoid.OriginalSurfaceSchwarz
import TwoAxisHelicoid.AntiholomorphicPunctureGerm

/-! An actual antiholomorphic involution extends antiholomorphically to
the actual one-point complex compactification; removability is proved. -/
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Filter Topology
open scoped Topology ContDiff Manifold ComplexConjugate
set_option maxHeartbeats 1800000

theorem compactified_antiholomorphic_involution {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ,ℂ) ω Y]
    (E : PuncturedComplexEnd Y)
    (hE : E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω Y)
    (f : Y ≃ₜ Y) (inv : Function.Involutive f) (anti : AntiholomorphicInSurfaceCharts f) :
    letI:=compactifiedEndAtlas E
    AntiholomorphicInSurfaceCharts f.onePointCongr := by
  have preferred (x : Y) := IsManifold.subset_maximalAtlas (I:=𝓘(ℂ,ℂ)) (n:=ω) (chart_mem_atlas ℂ x)
  obtain ⟨k,ak,k0,_,data⟩ := antiholomorphic_involution_at_puncture E f inv
    (fun x hx hfx => anti E.coord E.coord hE hE x hx hfx)
  let _:=compactifiedEndAtlas E
  let _:=compactifiedEndAtlas_isManifold E hE
  let F:=f.onePointCongr
  have localAnti (x : OnePoint Y) :
      AnalyticAt ℂ ((chartAt ℂ (F x)) ∘ F ∘ (chartAt ℂ x).symm ∘ conj)
        (conj (chartAt ℂ x x)) := by
    cases x using OnePoint.rec with
    | coe x =>
      exact anti (chartAt ℂ x) (chartAt ℂ (f x)) (preferred x) (preferred (f x)) x
        (mem_chart_source ℂ x) (mem_chart_source ℂ (f x))
    | infty =>
      change AnalyticAt ℂ (E.filledChart ∘ F ∘ E.filledChart.symm ∘ conj) (conj 0)
      rw [map_zero]
      apply ak.congr
      have eq : k=ᶠ[𝓝[≠] (0:ℂ)] (E.filledChart ∘ F ∘ E.filledChart.symm ∘ conj) := by
        filter_upwards [data,self_mem_nhdsWithin] with z hz hn
        have zn : z≠0 := hn
        have cz : conj z≠0 := fun h => zn (by simpa only [map_zero,starRingEnd_self_apply] using congrArg conj h)
        change k z=(F (E.filledInverse (conj z))).elim 0 E.coord
        rw [PuncturedComplexEnd.filledInverse,ite_eq_right cz]
        change k z=E.coord (f (E.coord.symm (conj z)))
        rw [← hz.2,E.coord.right_inv hz.1]
      have rest : ∀ᶠ z in 𝓝 (0:ℂ),z≠0 → k z=(E.filledChart ∘ F ∘ E.filledChart.symm ∘ conj) z := by
        change ∀ᶠ z in 𝓝[≠] (0:ℂ),k z=(E.filledChart ∘ F ∘ E.filledChart.symm ∘ conj) z at eq
        simpa only [eventually_nhdsWithin_iff,mem_compl_iff,mem_singleton_iff] using eq
      filter_upwards [rest] with z hz
      by_cases h : z=0
      · subst z
        change k 0=(F (E.filledInverse (conj 0))).elim 0 E.coord
        rw [map_zero,show E.filledInverse 0=OnePoint.infty from by simp [PuncturedComplexEnd.filledInverse]]
        exact k0
      · exact hz h
  intro a b ha hb x hx hfx
  exact antiholomorphic_germ_change_charts F.continuous ha hb
    (IsManifold.subset_maximalAtlas (chart_mem_atlas ℂ x))
    (IsManifold.subset_maximalAtlas (chart_mem_atlas ℂ (F x))) hx hfx
    (mem_chart_source ℂ x) (mem_chart_source ℂ (F x)) (localAnti x)

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.compactified_antiholomorphic_involution
