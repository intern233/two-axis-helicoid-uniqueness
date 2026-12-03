import TwoAxisHelicoid.PaperReflectionGaussLog
import TwoAxisHelicoid.PaperActualGaussHalfplanePole
import TwoAxisHelicoid.OriginalSurfaceSchwarz
import TwoAxisHelicoid.SpatialAxisGermDifferentials

namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology InnerProductSpace
open scoped Topology ComplexConjugate ContDiff Manifold

/-- In the parameter of an antiholomorphic vertical half turn the Gauss
map is the reciprocal conjugate of the original Gauss map. -/
theorem vertical_half_turn_gauss_germ {Y : ℂ → Fin 3 → ℝ} {v : ℂ → ℂ} {z : ℂ}
    (dy : DifferentiableAt ℝ Y (conj z)) (dyv : DifferentiableAt ℝ Y (v z))
    (dv : DifferentiableAt ℂ v z) (unit : deriv v z≠0)
    (null : ComplexNull (immersionComplexCoefficient Y (conj z)))
    (height : immersionComplexCoefficient Y (conj z) 2≠0)
    (space : (Y ∘ v)=ᶠ[𝓝 z] halfTurnZ ∘ Y ∘ conj) :
    immersionGaussMap Y (v z)*conj (immersionGaussMap Y (conj z))=1 := by
  let p := immersionComplexCoefficient Y (conj z)
  let q := immersionComplexCoefficient (Y ∘ v) z
  let s : Fin 3 → ℝ := ![-1,-1,1]
  have rows (j : Fin 3) : q j=(s j:ℂ)*conj (p j) := by
    have pull := (scalarComplexCoefficient_hasFDerivAt (differentiableAt_pi.mp dy j)).comp z Complex.conjCLE.toContinuousLinearMap.hasFDerivAt
    rw [realCoefficientDerivative_conjugation] at pull
    have d := real_primitive_scalar_mul_derivative pull (s j)
    have eq : (fun w => Y (v w) j) =ᶠ[𝓝 z] fun w => s j*Y (conj w) j := by
      filter_upwards [space] with w data
      have r := congrFun data j
      fin_cases j <;> simpa [s,Function.comp_def,halfTurnZ] using r
    exact realCoefficientDerivative_injective ((scalarComplexCoefficient_hasFDerivAt
      (differentiableAt_pi.mp (dyv.comp z (dv.restrictScalars ℝ)) j)).unique (d.congr_of_eventuallyEq eq))
  have val : q= ![-conj (p 0),-conj (p 1),conj (p 2)] := by
    funext j
    fin_cases j
    · simpa [s] using rows 0
    · simpa [s] using rows 1
    · simpa [s] using rows 2
  have minus : nullHorizontalMinus q= -conj (nullHorizontalPlus p) := by
    rw [val]
    simp [nullHorizontalMinus,nullHorizontalPlus]
    ring
  have gauss : nullGauss q= -conj (p 2/nullHorizontalPlus p) := by
    change q 2/nullHorizontalMinus q=_
    rw [minus,show q 2=conj (p 2) from congrFun val 2,map_div₀,div_neg]
  rw [←immersionGaussMap_comp_holomorphic dyv dv.hasDerivAt unit]
  change nullGauss q*conj (nullGauss p)=1
  rw [gauss,neg_mul,←map_mul,null_gauss_opposite_product null height,map_neg,map_one,neg_neg]

/-- On a genuine puncture a contained vertical axis forces a holomorphic
logarithm of the actual Gauss map as soon as the height has no end critical
points. No pole order of either differential is an input. -/
theorem vertical_axis_gauss_log_of_regular_height {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    [PreconnectedSpace M] [NoncompactSpace M] (X : M → Fin 3 → ℝ) (closed : IsClosedEmbedding X)
    (charts : ∀ e∈atlas ℂ M, HarmonicImmersionChart X e)
    (axis : ∀ r : ℝ, (![0,0,r] : Fin 3 → ℝ)∈range X) (E : PuncturedComplexEnd M)
    (hE : E.coord ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (hne : ∀ᶠ z in 𝓝[≠] (0:ℂ), immersionComplexCoefficient (X ∘ E.coord.symm) z 2 ≠ 0) :
    ∃ F : ℂ → ℂ, ∀ᶠ z in 𝓝[≠] (0:ℂ), AnalyticAt ℂ F z ∧
      immersionGaussMap (X ∘ E.coord.symm) z = exp (F z) := by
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
  obtain ⟨F,log⟩ := holomorphic_log_of_reciprocal_reflection (reg.mono fun _ r => r.2.2.2) analytic fixes unit (by
    filter_upwards [conjugation_tendsto_punctured_origin.eventually reg,tv.eventually reg,
      analytic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      (analytic.deriv.continuousAt.eventually_ne unit).filter_mono nhdsWithin_le_nhds,
      punctured_germ_eventually_local space] with z a b c d eq
    exact vertical_half_turn_gauss_germ a.1 b.1 c.differentiableAt d a.2.1 a.2.2.1 eq)
  exact ⟨F,log⟩

end TwoAxisHelicoid.Paper
