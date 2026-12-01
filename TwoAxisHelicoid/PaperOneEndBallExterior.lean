import TwoAxisHelicoid.PaperOneEndTopology
import TwoAxisHelicoid.OneEndedBallExterior
import TwoAxisHelicoid.RegularMinimalIsothermal

/-!
# Lemma 4.3 for every one-ended properly embedded minimal surface

The local maximum principle is derived in actual isothermal coordinates,
without assuming the surface has punctured-torus topology or a global normal.
The radius may even be a critical value. There is no curvature bound or
asymptotic hypothesis in this result.
-/

namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000

/-- A regular minimal immersion in arbitrary real manifold charts cannot
attain a local maximum of its ambient distance to a fixed point. -/
theorem minimal_immersion_no_local_distance_max {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {X : M → Fin 3 → ℝ}
    (sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ X)
    (di : ∀ q, Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) X q))
    (minimal : ∀ q, coordinateMeanCurvature (X ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (p : M) (c : EuclideanSpace ℝ (Fin 3)) :
    ¬ IsLocalMax (fun q => dist (coordinateToEuclidean (X q)) c) p := by
  intro maximum
  let e := chartAt ℂ p
  have hp : p ∈ e.source := mem_chart_source ℂ p
  have hz : e p ∈ e.target := e.map_source hp
  have reg := smooth_surface_regular_manifold_chart sm di
  have hm : ∀ᶠ w in 𝓝 (e p), coordinateMeanCurvature (X ∘ e.symm) w = 0 := by
    filter_upwards [e.open_target.mem_nhds hz] with w hw
    exact minimal_surface_chart_meanCurvature_zero reg minimal (reg p) hw
  obtain ⟨k, hk, _, _, metric, harmonic, _⟩ := regular_minimal_chart_actual_complex_data
    (((reg p) _ hz).1.of_le (by norm_num)) ((reg p) _ hz).2 hm
  obtain ⟨a, ha, hmetric⟩ := metric.self_of_nhds
  have hi := (conformal_immersion_of_metric_factor _ ha hmetric).2.2
  let Y := (X ∘ e.symm) ∘ k.symm
  have hh : HarmonicAt (coordinateToEuclidean ∘ Y) (k (e p)) :=
    harmonic.comp_CLM coordinateToEuclidean
  have hd : Function.Injective (fderiv ℝ (coordinateToEuclidean ∘ Y) (k (e p))) := by
    rw [(coordinateToEuclidean.hasFDerivAt.comp _
      (harmonic.1.differentiableAt two_ne_zero).hasFDerivAt).fderiv]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.injective.comp hi
  have lim : Tendsto (e.symm ∘ k.symm) (𝓝 (k (e p))) (𝓝 p) :=
    (e.tendsto_symm hp).comp (k.tendsto_symm hk)
  apply harmonic_immersion_no_local_distance_max hh hd c
  filter_upwards [lim.eventually maximum] with w hw
  simpa only [Function.comp_apply, Y, k.left_inv hk, e.left_inv hp] using hw

/-- The maximum principle on arbitrary compact regions of a regular minimal
surface; no regularity of the boundary is required. -/
theorem compact_minimal_surface_ball_hull {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {X : M → Fin 3 → ℝ}
    (sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ X)
    (di : ∀ q, Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) X q))
    (minimal : ∀ q, coordinateMeanCurvature (X ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {K : Set M} (kc : IsCompact K) {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (boundary : ∀ q ∈ frontier K, dist (coordinateToEuclidean (X q)) c ≤ r) :
    ∀ q ∈ K, dist (coordinateToEuclidean (X q)) c ≤ r := by
  intro q hq
  have continuous : Continuous (coordinateToEuclidean ∘ X) :=
    coordinateToEuclidean.continuous.comp sm.continuous
  obtain ⟨p, hp, maximum⟩ := kc.exists_isMaxOn ⟨q, hq⟩
    (continuous.dist continuous_const).continuousOn
  by_cases edge : p ∈ frontier K
  · exact (maximum hq).trans (boundary p edge)
  · have inside : p ∈ interior K := by
      by_contra h
      exact edge ⟨subset_closure hp, h⟩
    apply (minimal_immersion_no_local_distance_max sm di minimal p c).elim
    filter_upwards [mem_interior_iff_mem_nhds.mp inside] with x hx
    exact maximum hx

/-- Lemma 4.3 with its full genus-free scope.  Properness alone suffices;
embeddedness is not needed for the stronger parametrized conclusion. -/
theorem paper_lemma_4_3 {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {X : M → Fin 3 → ℝ}
    (sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ X)
    (di : ∀ q, Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) X q))
    (minimal : ∀ q, coordinateMeanCurvature (X ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (proper : IsProperMap (coordinateToEuclidean ∘ X)) (one : HasExactlyOneEnd M)
    (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    IsConnected {q : M | r < dist (coordinateToEuclidean (X q)) c} := by
  have kc : IsCompact {q : M | dist (coordinateToEuclidean (X q)) c ≤ r} :=
    proper.isCompact_preimage (isCompact_closedBall c r)
  obtain ⟨T, ht, _, away⟩ := one.connected_compact_tails _ kc
  obtain ⟨q, hq⟩ := ht.nonempty
  refine ⟨⟨q, ?_⟩, ?_⟩
  · change r < dist (coordinateToEuclidean (X q)) c
    exact lt_of_not_ge (fun h => disjoint_left.mp away hq h)
  apply one_ended_superlevel_preconnected one.preconnected_compact_tails
    (proper.continuous.dist continuous_const) r kc
  exact fun K hK edge => compact_minimal_surface_ball_hull sm di minimal hK edge

end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.paper_lemma_4_3
