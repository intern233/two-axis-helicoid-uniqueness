import TwoAxisHelicoid.CompactMinimalBallHull
import TwoAxisHelicoid.RegularMinimalSlabBarrier

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology ContDiff

/-- A regular C² minimal parametrization has no interior maximum of
physical distance. The harmonic coordinates are derived from minimality. -/
theorem regular_minimal_no_local_distance_max {X : ℂ → Fin 3 → ℝ} {z : ℂ}
    (smooth : ContDiffAt ℝ 2 X z) (regular : Function.Injective (fderiv ℝ X z))
    (minimal : ∀ᶠ w in 𝓝 z, coordinateMeanCurvature X w=0)
    (c : SurfaceEuclideanSpace) :
    ¬IsLocalMax (fun w => dist (coordinateToEuclidean (X w)) c) z := by
  intro maximum
  obtain ⟨k,source,_,_,metric,harmonic,_⟩ :=
    regular_minimal_chart_actual_complex_data smooth regular minimal
  let Y := X ∘ k.symm
  obtain ⟨a,positive,factor⟩ := metric.self_of_nhds
  have injective := (conformal_immersion_of_metric_factor _ positive factor).2.2
  have dh := (harmonic.1.differentiableAt (by norm_num)).hasFDerivAt
  have physical : Function.Injective (fderiv ℝ (coordinateToEuclidean ∘ Y) (k z)) := by
    rw [(coordinateToEuclidean.hasFDerivAt.comp _ dh).fderiv]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.injective.comp injective
  apply harmonic_immersion_no_local_distance_max (harmonic.comp_CLM coordinateToEuclidean) physical c
  change ∀ᶠ w in 𝓝 (k z), dist (coordinateToEuclidean (X (k.symm w))) c≤
    dist (coordinateToEuclidean (X (k.symm (k z)))) c
  rw [k.left_inv source]
  exact (k.tendsto_symm source).eventually maximum

/-- The same physical distance maximum principle on the actual smooth
minimal manifold, with no assumed isothermal atlas. -/
theorem minimal_manifold_no_local_distance_max {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (p : M) (c : SurfaceEuclideanSpace) :
    ¬IsLocalMax (fun q => dist (coordinateToEuclidean (Y q)) c) p := by
  intro maximum
  let e := chartAt ℂ p
  have source : p∈e.source := mem_chart_source ℂ p
  have target : e p∈e.target := e.map_source source
  have data := regular p (e p) target
  have zero : ∀ᶠ w in 𝓝 (e p), coordinateMeanCurvature (Y ∘ e.symm) w=0 := by
    filter_upwards [e.open_target.mem_nhds target] with w hw
    exact minimal_surface_chart_meanCurvature_zero regular minimal (regular p) hw
  apply regular_minimal_no_local_distance_max (data.1.of_le (by norm_num)) data.2 zero c
  change ∀ᶠ w in 𝓝 (e p), dist (coordinateToEuclidean (Y (e.symm w))) c≤
    dist (coordinateToEuclidean (Y (e.symm (e p)))) c
  rw [e.left_inv source]
  exact (e.tendsto_symm source).eventually maximum

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.minimal_manifold_no_local_distance_max
