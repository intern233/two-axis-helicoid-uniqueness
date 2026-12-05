import TwoAxisHelicoid.PaperEveryActualShortPhysicalPathControlsItsTrueEndConjugate
import TwoAxisHelicoid.PaperRawCompactSpatialHeightGap
noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix Set Filter Topology Function Metric
open scoped Topology ContDiff Manifold
/-- Throughout any smaller ball about a nonzero physical point, the same vector companion
controls every genuine material path simultaneously on every sufficiently late surface. -/
theorem scaled_original_end_companion_short_path_control_near_nonzero_point
    (s:PaperSurface) {K:Set s.carrier} (core:IsCompact K) (Y:s.carrier → Fin 3 → ℝ)
    (companion:∀ (p:ℂ→s.carrier) (u:ℂ),p u∉K → DifferentiableAt ℝ (s.position ∘ p) u →
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖ ≤
          ‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    {ι:Type*} {l:Filter ι} {a:ι→ℝ} (shrinks:Tendsto a l (𝓝 0)) (z:E3) {r:ℝ}
    (away:2*r<‖z‖):
    ∀ᶠ i in l,∀ (p q:s.carrier) (ρ:ℝ),dist (a i • coordinateToEuclidean (s.position p)) z ≤ r →
      ρ ≤ r → HasShortPhysicalPath (fun u=>a i • coordinateToEuclidean (s.position u)) p q ρ →
        dist (a i • coordinateToEuclidean (Y q)) (a i • coordinateToEuclidean (Y p)) ≤ ρ:=by
  have zero:(0:E3)∉closedBall z (2*r):=by
    intro hz
    have d:=mem_closedBall.mp hz
    rw [dist_zero_left] at d
    linarith
  filter_upwards [raw_compact_region_away_origin_avoids_original_core shrinks (isCompact_closedBall z (2*r)) zero core] with i disjoint
  intro p q ρ near cap path
  apply actual_short_physical_path_controls_original_end_companion s K Y companion (a i) path
  intro u short
  apply disjoint u
  apply mem_closedBall.mpr
  exact (dist_triangle _ (a i • coordinateToEuclidean (s.position p)) z).trans
    (by linarith only [near,short,cap])

/-- One physical vector conjugate works at all locations and all shrinking scales of
the original punctured torus, simultaneously for all endpoints and all short paths. -/
theorem PaperSurface.exists_physical_end_companion_with_all_short_path_bounds (s:PaperSurface):
    ∃ (K:Set s.carrier) (Y R:s.carrier→Fin 3→ℝ),IsCompact K ∧
      (∀ (p:ℂ→s.carrier)(u:ℂ),p u∉K → DifferentiableAt ℝ (s.position ∘ p) u →
        DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,
          fderiv ℝ (Y ∘ p) u v = -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
          ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖ =
            ‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖) ∧
      ∀ (a:ℕ→ℝ),Tendsto a atTop (𝓝 0) → ∀ (z:E3) (r:ℝ),2*r<‖z‖ →
        ∀ᶠ i in atTop,∀ (p q:s.carrier) (ρ:ℝ),dist (a i • coordinateToEuclidean (s.position p)) z ≤ r →
          ρ ≤ r → HasShortPhysicalPath (fun u=>a i • coordinateToEuclidean (s.position u)) p q ρ →
          dist (a i • coordinateToEuclidean (Y q)) (a i • coordinateToEuclidean (Y p)) ≤ ρ:=by
  obtain ⟨K,Y,R,compact,_,_,_,law⟩:=s.raw_end_physical_conjugate_and_spatial_normal
  refine ⟨K,Y,R,compact,law,?_⟩
  intro a sh z r away
  apply scaled_original_end_companion_short_path_control_near_nonzero_point s compact Y _ sh z away
  intro p u off dx
  obtain ⟨dy,h⟩:=law p u off dx
  exact ⟨dy,fun v=>(h v).2.le⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.scaled_original_end_companion_short_path_control_near_nonzero_point
#print axioms TwoAxisHelicoid.Paper.PaperSurface.exists_physical_end_companion_with_all_short_path_bounds
