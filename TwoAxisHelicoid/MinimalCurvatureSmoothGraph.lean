import TwoAxisHelicoid.RegularPlaneSectionSmooth

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology ContDiff RealInnerProductSpace

/-- A bound for the actual curvature of an embedded minimal surface
produces a smooth graph over a uniform disk in its tangent plane. The
graph is constructed from the surface, and the differential bound is
independent of the conditioning of the input coordinate charts. -/
theorem minimal_curvature_ball_smooth_graph {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {N : M → SurfaceEuclideanSpace} (continuous : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (p : M) {R B r : ℝ} (Bp : 0 ≤ B) (rp : 0 < r)
    (room : 4*r ≤ R) (angle : 4*B*r ≤ 1/4)
    (curvature : ∀ q, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y p)) ≤ R →
      surfaceCurvatureScale Y q ≤ B) :
    let X := coordinateToEuclidean ∘ Y
    ∃ f : normalReferencePlane (N p) → M, f 0 = p ∧ ContinuousOn f (ball 0 r) ∧
      InjOn f (ball 0 r) ∧
      ∀ u ∈ ball 0 r,
        ContDiffAt ℝ ∞ (X ∘ f) u ∧
        dist (X (f u)) (X p) ≤ 4*‖u‖ ∧
        ‖N (f u) - N p‖ ≤ 4*B*‖u‖ ∧
        (normalReferencePlane (N p)).orthogonalProjectionOnto (X (f u) - X p) = u ∧
        X (f u) = X p + (u : SurfaceEuclideanSpace) +
          ⟪X (f u) - X p, N p⟫ • N p ∧
        ∃ D : normalReferencePlane (N p) →L[ℝ] SurfaceEuclideanSpace,
          HasFDerivAt (X ∘ f) D u ∧ ∀ v, ‖D v‖ ≤ 2*‖v‖ := by
  intro X
  obtain ⟨g, center, cg, bounds, injective⟩ := minimal_curvature_ball_projection_section
    embedded regular minimal continuous unit perpendicular p Bp rp room angle curvature
  let K := normalReferencePlane (N p)
  let f : K → M := fun u => g u
  have ambient {u : K} (hu : u ∈ ball 0 r) : (u : SurfaceEuclideanSpace) ∈ ball 0 r := by
    simpa only [mem_ball, dist_zero_right, Submodule.norm_coe] using hu
  have cf (u : K) (hu : u ∈ ball 0 r) : ContinuousAt f u :=
    (cg.continuousAt (isOpen_ball.mem_nhds (ambient hu))).comp continuous_subtype_val.continuousAt
  have tangent (u : K) : ⟪(u : SurfaceEuclideanSpace), N p⟫ = 0 :=
    (normalReferencePlane_mem (N p) u).mp u.property
  have right (u : K) (hu : u ∈ ball 0 r) :
      K.orthogonalProjectionOnto (X (f u) - X p) = u := by
    apply Subtype.ext
    rw [normalReferencePlane_projection (unit p)]
    exact (bounds u (ambient hu)).2.2 (tangent u)
  refine ⟨f, center, fun u hu => (cf u hu).continuousWithinAt, ?_, ?_⟩
  · intro u hu v hv equal
    apply Subtype.ext
    exact injective ⟨ambient hu, tangent u⟩ ⟨ambient hv, tangent v⟩ equal
  · intro u hu
    have close : ‖N (f u) - N p‖ ≤ 1/4 :=
      (bounds u (ambient hu)).2.1.trans ((mul_le_mul_of_nonneg_left
        (le_of_lt (by simpa only [mem_ball, dist_zero_right] using ambient hu))
        (by positivity : 0 ≤ 4*B)).trans angle)
    obtain ⟨smooth, differential⟩ := regular_surface_plane_section_smooth
      (regular (f u)) (unit p) close (cf u hu) (mem_chart_source ℂ (f u))
      (perpendicular (f u)) (by
        filter_upwards [isOpen_ball.mem_nhds hu] with v hv
        exact right v hv)
    refine ⟨smooth, (bounds u (ambient hu)).1, (bounds u (ambient hu)).2.1,
      right u hu, ?_, differential⟩
    have h := (bounds u (ambient hu)).2.2 (tangent u)
    rw [fixedNormalProjection_apply, projectedTangentVelocity] at h
    have equality := sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp h)
    simpa only [add_comm, add_left_comm, add_assoc] using equality

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.minimal_curvature_ball_smooth_graph
