import TwoAxisHelicoid.GeometricWeightedHeightExterior
import TwoAxisHelicoid.EmbeddedHeightWindingZero

namespace TwoAxisHelicoid
open Complex Set Filter Metric Bornology Topology
open scoped Topology Manifold ContDiff

/-- On the original embedded surface a measured height end has zero
integer winding, for every finite genus. Properness supplies spatial
escape, and harmonic immersion charts supply local regularity of the
actual position map throughout the exterior. -/
theorem WindingExteriorCoordinate.winding_eq_zero {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    {X : M → Fin 3 → ℝ} (D : WindingExteriorCoordinate X) (closed : IsClosedEmbedding X)
    (charts : ∀ e∈atlas ℂ M, HarmonicImmersionChart X e) : D.winding=0 := by
  let Y := X ∘ D.chart.symm
  have targets : D.chart.target∈cobounded ℂ := by
    rw [D.target]
    exact tendsto_norm_cobounded_atTop.eventually_gt_atTop D.radius
  have real (w : ℂ) (hw : w∈D.chart.target) : Y w 2=0+w.re := by
    change X (D.chart.symm w) 2=0+w.re
    rw [D.height _ (D.chart.map_target hw),D.chart.right_inv hw,zero_add]
  have inject : InjOn Y {w : ℂ | D.radius<‖w‖} := by
    rw [←D.target]
    exact fun _ hx _ hy eq => D.chart.symm.injOn hx hy (closed.injective eq)
  have esc : Tendsto X (cocompact M) (cobounded (Fin 3 → ℝ)) := by
    rw [Metric.cobounded_eq_cocompact]
    exact (isProperMap_iff_tendsto_cocompact.mp closed.isProperMap).2
  have harmonic := harmonic_immersion_chart_maximal charts D.holomorphic
  have patch : ∀ᶠ w in cobounded ℂ, ContDiffAt ℝ 2 Y w ∧ Function.Injective (fderiv ℝ Y w) ∧
      ComplexNull (immersionComplexCoefficient Y w) ∧ immersionComplexCoefficient Y w 2≠0 := by
    filter_upwards [targets] with w hw
    have a := harmonic w hw
    have sm : AnalyticAt ℝ Y w := analyticAt_pi_iff.mpr (fun j => _root_.HarmonicAt.analyticAt (a.1 j))
    have localEq : (fun z => Y z 2)=ᶠ[𝓝 w] fun z : ℂ => 0+z.re := by
      filter_upwards [D.chart.open_target.mem_nhds hw] with z hz
      exact real z hz
    have coef : immersionComplexCoefficient Y w 2=1 := by
      change scalarComplexCoefficient (fun z => Y z 2) w=1
      have eq : scalarComplexCoefficient (fun z => Y z 2) w=scalarComplexCoefficient (fun z : ℂ => 0+z.re) w := by
        unfold scalarComplexCoefficient
        rw [localEq.fderiv_eq]
      exact eq.trans (scalarComplexCoefficient_of_real_part (hasDerivAt_id w) 0)
    exact ⟨sm.contDiffAt,a.2.2,immersionComplexCoefficient_null a.2.1,coef.trans_ne one_ne_zero⟩
  exact embedded_height_winding_zero inject (tendsto_norm_cobounded_atTop.comp (esc.comp D.end_limit))
    (by filter_upwards [targets] with z hz; exact real z hz) patch D.winding D.exponent_ne D.analytic D.unit_ne D.measured

/-- The two pole orders on the same compactifying chart suffice for
the embedded helicoidal end conclusion. No positional asymptotic,
symmetry, signed finite Gauss count, or auxiliary cylindrical section
appears among the geometric inputs. -/
theorem geometric_double_poles_give_height_end {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    [NoncompactSpace M] (X : M → Fin 3 → ℝ) (closed : IsClosedEmbedding X)
    (charts : ∀ e∈atlas ℂ M, HarmonicImmersionChart X e) (A : GeometricDoublePoleEnd X) :
    (let _ := compactifiedEndAtlas A.endChart
     IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some : M → OnePoint M)) ∧
    ∃ D : GeometricExteriorCoordinate X, D.correction 0=0 ∧
      ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),
        immersionGaussLogDerivative (X ∘ A.endChart.coord.symm) z-
          I*(D.pitch:ℂ)*immersionComplexCoefficient (X ∘ A.endChart.coord.symm) z 2=Q z := by
  obtain ⟨D,finish⟩ := measured_double_poles_have_winding_exterior X closed charts A
  exact ⟨⟨compactifiedEndAtlas_isManifold A.endChart A.holomorphic,
    compactifiedEnd_inclusion_contMDiff A.endChart⟩,finish (D.winding_eq_zero closed charts)⟩

end TwoAxisHelicoid
