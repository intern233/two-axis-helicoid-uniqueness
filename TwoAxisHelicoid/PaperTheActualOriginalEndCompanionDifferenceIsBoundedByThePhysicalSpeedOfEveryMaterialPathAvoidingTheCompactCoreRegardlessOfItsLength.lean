import TwoAxisHelicoid.PaperOriginalEndConjugateCenteredChords
import TwoAxisHelicoid.PaperLocalCenteredSpeedBoundsOnContinuousPathsControlTheirEndpoints
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric
open scoped ContDiff Manifold Topology NNReal
/-- The actual vector conjugate costs at most the physical speed of any material path which itself avoids the compact core. Its endpoint ball may meet that core. -/
theorem the_actual_original_companion_chord_is_bounded_by_the_scaled_physical_speed_of_every_material_path_lying_outside_its_compact_core (s:PaperSurface) (K:Set s.carrier)
    (Y:s.carrier → Fin 3 → ℝ)
    (companion:∀ (p:ℂ→s.carrier) (u:ℂ),p u∉K → DifferentiableAt ℝ (s.position ∘ p) u →
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖ ≤
          ‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    (a:ℝ) {p q:s.carrier}(γ:Path p q){L:ℝ≥0}
    (lip:LipschitzWith L ((fun r=>a • coordinateToEuclidean (s.position r)) ∘ γ))
    (stay:∀t:unitInterval,γ t∉K):
    dist (a • coordinateToEuclidean (Y q)) (a • coordinateToEuclidean (Y p)) ≤ (L:ℝ):=by
  let W:=fun r=>a • coordinateToEuclidean (Y r)
  have sharp(C:ℝ)(hc:1<C):dist (W q) (W p) ≤ C*(L:ℝ):=by
    have bound(t:unitInterval):∀ᶠ u in 𝓝 t,dist (W (γ u)) (W (γ t)) ≤ (C*(L:ℝ))*dist u t:=by
      have near:=original_end_conjugate_centered_chords s K Y companion (stay t) hc a
      filter_upwards [γ.continuous.continuousAt.tendsto.eventually near] with u chord
      exact chord.trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (lip.dist_le_mul u t) (by linarith))
    simpa only [comp_apply,Path.target,Path.source] using
      unit_interval_centered_speed_bounds_control_endpoints (W ∘ γ) bound
  change dist (W q) (W p)≤(L:ℝ)
  by_contra! bad
  let ε:ℝ:=(dist (W q) (W p)-(L:ℝ))/(2*((L:ℝ)+1))
  have pos:0<ε:=div_pos (by linarith) (by positivity)
  have eq:ε*(2*((L:ℝ)+1))=dist (W q) (W p)-(L:ℝ):=div_mul_cancel₀ _ (by positivity)
  have h:=sharp (1+ε) (by linarith)
  nlinarith only [eq,h,bad,pos]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_original_companion_chord_is_bounded_by_the_scaled_physical_speed_of_every_material_path_lying_outside_its_compact_core
