import TwoAxisHelicoid.PaperVerticalAxisGaussLog

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric Function
open scoped Topology ComplexConjugate Manifold ContDiff

/-- The physical axis supplies an actual reciprocal-conjugate symmetry on a
cofinal puncture, including in the supplied conformal atlas. -/
theorem vertical_axis_reciprocal_gauss_witness {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    [PreconnectedSpace M] [NoncompactSpace M] (X : M → Fin 3 → ℝ) (closed : IsClosedEmbedding X)
    (charts : ∀ e∈atlas ℂ M, HarmonicImmersionChart X e)
    (axis : ∀ r : ℝ, (![0,0,r] : Fin 3 → ℝ)∈range X) (E : PuncturedComplexEnd M)
    (hE : E.coord ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (hne : ∀ᶠ z in 𝓝[≠] (0:ℂ), immersionComplexCoefficient (X ∘ E.coord.symm) z 2 ≠ 0) :
    let Y := X ∘ E.coord.symm
    ∃ v : ℂ → ℂ, Tendsto v (𝓝[≠] (0:ℂ)) (𝓝[≠] 0) ∧
      (∀ᶠ z in 𝓝[≠] (0:ℂ), ComplexNull (immersionComplexCoefficient Y z) ∧ AnalyticAt ℂ (immersionGaussMap Y) z) ∧
      (∀ᶠ z in 𝓝[≠] (0:ℂ), immersionGaussMap Y (v z)*conj (immersionGaussMap Y (conj z))=1) := by
  let Y := X ∘ E.coord.symm
  obtain ⟨f,anti,inv,move⟩ := vertical_schwarz_on_original_surface closed charts axis
  obtain ⟨v,analytic,fixes,unit,hit⟩ := antiholomorphic_involution_at_puncture E f inv (anti _ _ hE hE)
  have tv : Tendsto v (𝓝[≠] (0:ℂ)) (𝓝[≠] 0) := by
    simpa only [fixes] using analytic.differentiableAt.hasDerivAt.tendsto_nhdsNE unit
  have space : Y ∘ v =ᶠ[𝓝[≠] (0:ℂ)] halfTurnZ ∘ Y ∘ conj := hit.mono (fun z data =>
    (congrArg X data.2).trans (move (E.coord.symm (conj z))))

  have reg : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℝ Y z ∧ ComplexNull (immersionComplexCoefficient Y z) ∧
      immersionComplexCoefficient Y z 2≠0 ∧ AnalyticAt ℂ (immersionGaussMap Y) z ∧ immersionGaussMap Y z≠0 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) E.radius_pos),hne] with z ne small hn
    have r := harmonic_immersion_chart_maximal charts hE z (E.mem_target_of_ball_ne small ne)
    have null := immersionComplexCoefficient_null r.2.1
    have co (j : Fin 3) : AnalyticAt ℂ (fun w => immersionComplexCoefficient Y w j) z :=
      scalarComplexCoefficient_analyticAt (r.1 j)
    exact ⟨(analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (r.1 j)).differentiableAt,
      null,hn,nullGauss_analyticAt_of_height co null hn,nullGauss_ne_zero_of_height null hn⟩
  refine ⟨v,tv,reg.mono (fun _ h => ⟨h.2.1,h.2.2.2.1⟩),?_⟩
  filter_upwards [conjugation_tendsto_punctured_origin.eventually reg,tv.eventually reg,
      analytic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      (analytic.deriv.continuousAt.eventually_ne unit).filter_mono nhdsWithin_le_nhds,
      punctured_germ_eventually_local space] with z a b c d eq
  exact vertical_half_turn_gauss_germ a.1 b.1 c.differentiableAt d a.2.1 a.2.2.1 eq

end TwoAxisHelicoid.Paper
