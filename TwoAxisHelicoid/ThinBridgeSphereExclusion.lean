import TwoAxisHelicoid.TwoSphereBridgeRay

namespace TwoAxisHelicoid
open Complex Set Metric Topology
open scoped Topology RealInnerProductSpace

/-- Every center on the constructed transverse ray avoids the three
physical pieces of the bridge boundary: the left half-space, the
axial strip containing the thin connecting tube, and the small ball
at the second center. The distance lower bound is calculated here. -/
theorem bridge_ray_boundary_distance {P Q : Fin 3 → ℝ} {r B t : ℝ}
    (positive : 0<r) (gap : 16*r<B) (nonnegative : 0≤t)
    (thin : |P 2|≤r/200)
    (first : ‖coordinateToEuclidean P‖=B)
    (second : ‖coordinateToEuclidean (P-horizontalBridgeCenter B)‖=2*B)
    (boundary : Q 0≤4*r ∨ |Q 1|≤4*r ∨
      ‖coordinateToEuclidean (Q-horizontalBridgeCenter B)‖≤5*B/4) :
    r≤dist (coordinateToEuclidean Q) (coordinateToEuclidean (transverseBridgeRay P t)) := by
  obtain ⟨axial,lateral⟩ := two_sphere_bridge_coordinates positive gap thin first second
  rcases boundary with left | strip | ball
  · have coordinate := bridge_coordinate_dist_le Q (transverseBridgeRay P t) 0
    change |Q 0-P 0|≤_ at coordinate
    have sign := neg_le_abs (Q 0-P 0)
    rw [axial] at coordinate sign
    linarith
  · have coordinate := bridge_coordinate_dist_le (transverseBridgeRay P t) Q 1
    rw [dist_comm] at coordinate
    have triangle := abs_add_le ((transverseBridgeRay P t) 1-Q 1) (Q 1)
    rw [sub_add_cancel] at triangle
    have grows := transverseBridgeRay_abs_transverse P nonnegative
    linarith
  · have bp : 0<B := by linarith
    have far := transverseBridgeRay_second_distance bp nonnegative second
    have triangle := dist_triangle (coordinateToEuclidean (transverseBridgeRay P t))
      (coordinateToEuclidean Q) (coordinateToEuclidean (horizontalBridgeCenter B))
    have firstDistance : dist (coordinateToEuclidean (transverseBridgeRay P t))
        (coordinateToEuclidean (horizontalBridgeCenter B))=
        ‖coordinateToEuclidean (transverseBridgeRay P t-horizontalBridgeCenter B)‖ := by
      rw [dist_eq_norm,←map_sub]
    have secondDistance : dist (coordinateToEuclidean Q)
        (coordinateToEuclidean (horizontalBridgeCenter B))=
        ‖coordinateToEuclidean (Q-horizontalBridgeCenter B)‖ := by
      rw [dist_eq_norm,←map_sub]
    rw [dist_comm (coordinateToEuclidean (transverseBridgeRay P t)) (coordinateToEuclidean Q),
      firstDistance,secondDistance] at triangle
    linarith

/-- A compact actual minimal patch whose boundary is confined to
the thin bridge geometry cannot contain the crossing of the two
specified physical spheres. The proof constructs the entire
unbounded region of comparison centers and invokes the independently
proved thin-slab reach argument; no curvature or graph bound is an
input. -/
theorem compact_minimal_thin_bridge_spheres_disjoint {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {K : Set M} (compactK : IsCompact K) {r B : ℝ}
    (positive : 0<r) (gap : 16*r<B)
    (thin : ∀ q∈K, |Y q 2|≤r/200)
    (edge : ∀ q∈frontier K, Y q 0≤4*r ∨ |Y q 1|≤4*r ∨
      ‖coordinateToEuclidean (Y q-horizontalBridgeCenter B)‖≤5*B/4) :
    ∀ p∈K, ¬(‖coordinateToEuclidean (Y p)‖=B ∧
      ‖coordinateToEuclidean (Y p-horizontalBridgeCenter B)‖=2*B) := by
  intro p pK spheres
  let P := Y p
  let V := coordinateToEuclidean (![0,0,1] : Fin 3 → ℝ)
  let E := (coordinateToEuclidean ∘ transverseBridgeRay P) '' Ici (0:ℝ)
  have bp : 0<B := by linarith
  have lateral := (two_sphere_bridge_coordinates positive gap (thin p pK)
    spheres.1 spheres.2).2
  have nonzero : P 1≠0 := by
    intro zero
    change 3*B/4 < |P 1| at lateral
    rw [zero,abs_zero] at lateral
    linarith
  obtain ⟨connected,unbounded⟩ := transverseBridgeRay_connected_unbounded nonzero
  have boundary : ∀ c∈E, ∀ q∈frontier K, r≤dist (coordinateToEuclidean (Y q)) c := by
    rintro c ⟨t,ht,rfl⟩ q hq
    exact bridge_ray_boundary_distance positive gap ht (thin p pK) spheres.1 spheres.2 (edge q hq)
  have slab : ∀ c∈E, ∀ q∈K, |⟪V,coordinateToEuclidean (Y q)-c⟫|≤r/100 := by
    rintro c ⟨t,ht,rfl⟩ q hq
    change |⟪V,coordinateToEuclidean (Y q)-coordinateToEuclidean (transverseBridgeRay P t)⟫|≤r/100
    rw [←map_sub,real_inner_comm,cartesian_vertical_physical_inner]
    change |Y q 2-P 2|≤r/100
    have triangle := abs_sub (Y q 2) (P 2)
    have first := thin q hq
    have second := thin p pK
    change |P 2|≤r/200 at second
    linarith
  have point : coordinateToEuclidean P∈E := by
    refine ⟨(0:ℝ),(by simp),?_⟩
    simp only [Function.comp_apply,transverseBridgeRay_zero]
  have far := compact_slab_avoids_unbounded_region continuousY regular minimal compactK
    positive cartesian_vertical_physical_unit connected unbounded boundary slab
      (coordinateToEuclidean P) point p pK
  change r/4≤dist (coordinateToEuclidean P) (coordinateToEuclidean P) at far
  rw [dist_self] at far
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.compact_minimal_thin_bridge_spheres_disjoint
