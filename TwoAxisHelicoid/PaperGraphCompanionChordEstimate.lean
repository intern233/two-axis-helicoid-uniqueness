import TwoAxisHelicoid.PaperSingleSheetSupportChordProjection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Topology Metric
open scoped Manifold ContDiff

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} {N : M → E3} {p : M} {B D : ℝ}
    (G : UniformTangentGraph Y N p B D) (unit : ‖N p‖ = 1)

theorem actual_tangent_coordinates_contract {u v : ℂ} (hu : u ∈ ball 0 D) (hv : v ∈ ball 0 D) :
    dist u v ≤ dist (G.complexPosition unit u) (G.complexPosition unit v) := by
  let K := normalReferencePlane (N p)
  let π := K.orthogonalProjectionOnto
  let e := normalReferencePlaneCoordinates unit
  let X := G.complexPosition unit
  let c := coordinateToEuclidean (Y p)
  have eq (z : ℂ) (zD : z ∈ ball 0 D) : π (X z - c) = e z :=
    G.projection (e z) ((normalReferencePlaneCoordinates_ball unit).mpr zD)
  have chords : π (X u - X v) = e (u-v) := by
    calc
      _ = π ((X u - c) - (X v - c)) := by congr 1; abel
      _ = _ := by rw [map_sub,eq u hu,eq v hv,map_sub]
  have b := K.norm_orthogonalProjectionOnto_apply_le (X u-X v)
  rw [show K.orthogonalProjectionOnto (X u-X v) = e (u-v) from chords,e.norm_map] at b
  simpa only [dist_eq_norm] using b

/-- If a second map has the same differential speeds on the portion of
an embedded tangent graph near x, its physical spatial chords there are
bounded by twice those on the original graph. -/
theorem actual_tangent_companion_chord {F : ℂ → E3} {x : E3} {r : ℝ}
    {u v : ℂ} (hu : u ∈ ball 0 D) (hv : v ∈ ball 0 D)
    (ru : dist (G.complexPosition unit u) x < r) (rv : dist (G.complexPosition unit v) x < r)
    (law : ∀ z ∈ ball 0 D, dist (G.complexPosition unit z) x < 5*r →
      DifferentiableAt ℝ F z ∧ ∀ b : ℂ, ‖fderiv ℝ F z b‖ ≤ 2*‖b‖) :
    dist (F u) (F v) ≤ 2 * dist (G.complexPosition unit u) (G.complexPosition unit v) := by
  let X := G.complexPosition unit
  have inverse := actual_tangent_coordinates_contract G unit hu hv
  have close : dist u v < 2*r := by
    have tri := dist_triangle (X u) x (X v)
    rw [dist_comm x (X v)] at tri
    linarith
  let J := segment ℝ u v
  have zd : J ⊆ ball 0 D := (convex_ball (0:ℂ) D).segment_subset hu hv
  have near : J ⊆ ball u (2*r) := (convex_ball u (2*r)).segment_subset
    (mem_ball_self (lt_of_le_of_lt dist_nonneg close)) (by simpa only [mem_ball,dist_comm v u] using close)
  have data (z : ℂ) (j : z ∈ J) : DifferentiableAt ℝ F z ∧ ∀ b : ℂ, ‖fderiv ℝ F z b‖ ≤ 2*‖b‖ := by
    apply law z (zd j)
    have var : dist (X z) (X u) ≤ 2 * dist z u := by
      simpa only [dist_eq_norm] using G.complexPosition_variation unit hu (zd j)
    have tri := dist_triangle (X z) (X u) x
    have localD : dist z u < 2*r := near j
    linarith
  have H := (convex_segment u v).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z hz => (data z hz).1) (fun z hz => ContinuousLinearMap.opNorm_le_bound _
      (by norm_num : (0:ℝ) ≤ 2) (data z hz).2) (right_mem_segment ℝ u v) (left_mem_segment ℝ u v)
  rw [← dist_eq_norm,← dist_eq_norm] at H
  exact H.trans (mul_le_mul_of_nonneg_left inverse (by norm_num))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_tangent_companion_chord

