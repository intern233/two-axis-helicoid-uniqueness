import TwoAxisHelicoid.PaperOriginalEndConjugateCenteredChords
import TwoAxisHelicoid.PaperLocalCenteredSpeedBoundsOnContinuousPathsControlTheirEndpoints
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric
open scoped ContDiff Manifold Topology NNReal
/-- An arbitrary continuous material path of controlled physical speed controls the
true vector conjugate by precisely the same radius, provided its ball avoids the core. -/
theorem actual_short_physical_path_controls_original_end_companion (s:PaperSurface) (K:Set s.carrier)
    (Y:s.carrier → Fin 3 → ℝ)
    (companion:∀ (p:ℂ→s.carrier) (u:ℂ),p u∉K → DifferentiableAt ℝ (s.position ∘ p) u →
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖ ≤
          ‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    (a:ℝ) {p q:s.carrier} {ρ:ℝ}
    (h:HasShortPhysicalPath (fun r=>a • coordinateToEuclidean (s.position r)) p q ρ)
    (off:∀r:s.carrier,dist (a • coordinateToEuclidean (s.position r))
      (a • coordinateToEuclidean (s.position p))≤ρ → r∉K):
    dist (a • coordinateToEuclidean (Y q)) (a • coordinateToEuclidean (Y p)) ≤ ρ:=by
  let X:=fun r=>a • coordinateToEuclidean (s.position r)
  let W:=fun r=>a • coordinateToEuclidean (Y r)
  obtain ⟨γ,L,cap,lip⟩:=h
  change LipschitzWith L (X ∘ γ) at lip
  have stay(t:unitInterval):γ t∉K:=by
    apply off
    have small:dist t (0:unitInterval) ≤ 1:=by
      change dist (t:ℝ) 0 ≤ 1
      rw [Real.dist_eq,sub_zero,abs_of_nonneg t.property.1]; exact t.property.2
    simpa only [comp_apply,Path.source,mul_one] using
      (lip.dist_le_mul t 0).trans ((mul_le_mul_of_nonneg_left small L.coe_nonneg).trans (by simpa only [mul_one] using cap))
  have sharp(C:ℝ)(hc:1<C):dist (W q) (W p) ≤ C*(L:ℝ):=by
    have bound(t:unitInterval):∀ᶠ u in 𝓝 t,dist (W (γ u)) (W (γ t)) ≤ (C*(L:ℝ))*dist u t:=by
      have near:=original_end_conjugate_centered_chords s K Y companion (stay t) hc a
      filter_upwards [γ.continuous.continuousAt.tendsto.eventually near] with u chord
      exact chord.trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (lip.dist_le_mul u t) (by linarith))
    simpa only [comp_apply,Path.target,Path.source] using
      unit_interval_centered_speed_bounds_control_endpoints (W ∘ γ) bound
  change dist (W q) (W p)≤ρ
  by_contra! bad
  let ε:ℝ:=(dist (W q) (W p)-ρ)/(2*((L:ℝ)+1))
  have pos:0<ε:=div_pos (by linarith) (by positivity)
  have eq:ε*(2*((L:ℝ)+1))=dist (W q) (W p)-ρ:=div_mul_cancel₀ _ (by positivity)
  have h:=sharp (1+ε) (by linarith)
  nlinarith only [eq,h,cap,bad,pos]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_short_physical_path_controls_original_end_companion
