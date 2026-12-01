import TwoAxisHelicoid.OrientedHarmonicNormal
import TwoAxisHelicoid.PuncturedTorusRealOrientation
import TwoAxisHelicoid.EuclideanUnitChartNormal

namespace TwoAxisHelicoid
open Complex Matrix Set Filter Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

private theorem normal_cartesian_inner (a b : Fin 3 → ℝ) :
    ⟪coordinateToEuclidean a, coordinateToEuclidean b⟫ = a ⬝ᵥ b := by
  rw [coordinateToEuclidean_apply, coordinateToEuclidean_apply,
    EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]

/-- A minimal immersion of a topological punctured torus has an actual
continuous unit normal in its original real charts. No axes, end
coordinates, curvature bound or external orientability theorem is an
input. This also applies to translated and rescaled blow-up immersions. -/
theorem punctured_minimal_immersion_continuous_unit_normal {M : Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {L : PeriodPair} (topology : M ≃ₜ PuncturedPeriodTorus L)
    {Y : M → Fin 3 → ℝ} (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (immersion : ∀ q, Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) Y q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) :
    ∃ N : M → SurfaceEuclideanSpace, Continuous N ∧ (∀ q, ‖N q‖ = 1) ∧
      ∀ q v, ⟪coordinateToEuclidean
        (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0 := by
  let d := fun q : M => chartAt ℂ q
  have old := smooth_surface_regular_manifold_chart smooth immersion
  have oldSource (q : M) : q ∈ (d q).source := mem_chart_source ℂ q
  obtain ⟨V, _, S, manifold, charts⟩ :=
    punctured_torus_minimal_induced_oriented_atlas topology smooth immersion minimal
  let _ := S
  let _ := manifold
  obtain ⟨n, formula, unit, continuous⟩ := oriented_harmonic_atlas_unit_normal charts
  let N := coordinateToEuclidean ∘ n
  have normalUnit (q : M) : ‖N q‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    change ‖coordinateToEuclidean (n q)‖ ^ 2 = 1 ^ 2
    rw [← real_inner_self_eq_norm_sq, normal_cartesian_inner, unit, one_pow]
  have orth (q : M) (v : ℂ) :
      ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (S.chartAt q).symm) ((S.chartAt q) q) v), N q⟫ = 0 := by
    let e := S.chartAt q
    let z := e q
    have inside : z ∈ e.target := e.map_source (S.mem_chart_source q)
    have he := S.chart_mem_atlas q
    obtain ⟨hh, conformal, injective⟩ := (charts e he).2 z inside
    have analytic := analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (hh j)
    have data := harmonicChartNormal_data analytic conformal injective
    have value : n q = harmonicChartNormal (Y ∘ e.symm) z := by
      simpa only [z, e.left_inv (S.mem_chart_source q)] using formula e he z inside
    change ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ e.symm) z v), coordinateToEuclidean (n q)⟫ = 0
    rw [normal_cartesian_inner, value, dotProduct_comm,
      real_linear_complex_expansion (fderiv ℝ (Y ∘ e.symm) z) v]
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have one := data.2.2.2.2.2.2.1
    have imaginary := data.2.2.2.2.2.2.2
    change harmonicChartNormal (Y ∘ e.symm) z ⬝ᵥ fderiv ℝ (Y ∘ e.symm) z 1 = 0 at one
    change harmonicChartNormal (Y ∘ e.symm) z ⬝ᵥ fderiv ℝ (Y ∘ e.symm) z I = 0 at imaginary
    rw [one, imaginary, mul_zero, mul_zero, add_zero]
  refine ⟨N, coordinateToEuclidean.continuous.comp continuous, normalUnit, ?_⟩
  intro q v
  have planes := chartEuclideanTangent_eq (old q)
    (charts (S.chartAt q) (S.chart_mem_atlas q)).1.1 (oldSource q) (S.mem_chart_source q)
  have tangent : coordinateToEuclidean (fderiv ℝ (Y ∘ (d q).symm) ((d q) q) v) ∈
      chartEuclideanTangent Y (S.chartAt q) ((S.chartAt q) q) := by
    rw [← planes]
    exact ⟨v, rfl⟩
  obtain ⟨w, equal⟩ := tangent
  change ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (d q).symm) ((d q) q) v), N q⟫ = 0
  rw [← equal]
  exact orth q w

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.punctured_minimal_immersion_continuous_unit_normal
