import TwoAxisHelicoid.OriginalPoleEndTorusReduction

/-! The measured pole orders in ANY specified holomorphic torus marking.
No uniformization or normal form is chosen by this result. -/
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Topology InnerProductSpace
open scoped Topology OnePoint Manifold ContDiff
set_option maxHeartbeats 1800000

 theorem GeometricDoublePoleEnd.given_marked_orders {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    {X : M → Fin 3 → ℝ} (A : GeometricDoublePoleEnd X)
    (charts : ∀ d∈atlas ℂ M,HarmonicImmersionChart X d) :
    letI:=compactifiedEndAtlas A.endChart
    ∀ {L : PeriodPair} (J : OnePoint M ≃ₜ PeriodTorus L),J OnePoint.infty=0 →
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J → ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J.symm →
    let Y:=fun z : ℂ=>(J.symm (periodTorusProjection L z)).elim 0 X
    MeromorphicAt (fun z=>immersionComplexCoefficient Y z 2) 0 ∧
    meromorphicOrderAt (fun z=>immersionComplexCoefficient Y z 2) 0=-2 ∧
    MeromorphicAt (immersionGaussLogDerivative Y) 0 ∧
    meromorphicOrderAt (immersionGaussLogDerivative Y) 0=-2 := by
  let E:=A.endChart
  let _:=compactifiedEndAtlas E
  let _:=compactifiedEndAtlas_isManifold E A.holomorphic
  intro L J zero hol inv Y
  let Z : OnePoint M → Fin 3 → ℝ:=fun q=>q.elim 0 X
  let V:=X ∘ E.coord.symm
  let W:=Z ∘ E.filledChart.symm
  have hv:=harmonic_immersion_chart_maximal charts A.holomorphic
  have regular : ∀ᶠ w in 𝓝[≠] (0:ℂ),(∀ j,HarmonicAt (fun v=>V v j) w) ∧ ConformalCoordinateDerivatives V w := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0:ℂ) E.radius_pos),self_mem_nhdsWithin] with w hw hn
    exact ⟨(hv w (E.mem_target_of_ball_ne hw hn)).1,(hv w (E.mem_target_of_ball_ne hw hn)).2.1⟩
  have hr:=height_pole_implies_regular_gauss_germ regular A.height (by rw [A.heightOrder];decide)
  have same : W =ᶠ[𝓝[≠] (0:ℂ)] V := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    change w≠0 at hw
    change (E.filledInverse w).elim 0 X=_
    simp [PuncturedComplexEnd.filledInverse,hw,V]
  obtain ⟨coeff,log⟩ := spatial_equal_germ_end_coefficients same
  have height:=coeff.fun_comp (fun F=>F 2)
  have hm:=A.height.congr height.symm
  have ho:=(meromorphicOrderAt_congr height).trans A.heightOrder
  have gm:=A.gauss.congr log.symm
  have go:=(meromorphicOrderAt_congr log).trans A.gaussOrder
  have rr : ∀ᶠ w in 𝓝[≠] (0:ℂ),DifferentiableAt ℝ W w ∧ DifferentiableAt ℂ (immersionGaussMap W) w := by
    filter_upwards [hr,punctured_germ_eventually_local same,punctured_germ_eventually_local (coeff.fun_comp nullGauss)] with w hw he hg
    exact ⟨hw.1.congr_of_eventuallyEq he,hw.2.congr_of_eventuallyEq hg⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := uniformized_torus_actual_end_orders J OnePoint.infty zero hol inv E.filledChart
    (IsManifold.subset_maximalAtlas (show E.filledChart∈atlas ℂ (OnePoint M) from Or.inr rfl))
    OnePoint.infty_notMem_image_coe rfl Z rr hm gm
  exact ⟨h₁,h₂.trans ho,h₃,h₄.trans go⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.GeometricDoublePoleEnd.given_marked_orders
