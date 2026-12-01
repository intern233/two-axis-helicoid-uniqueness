import TwoAxisHelicoid.ThinSlabConformalDisk
import TwoAxisHelicoid.CM2Thm04Scaling

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff Manifold

/-- Translation by `- Y y` leaves `surfaceCurvatureScale` unchanged. -/
theorem surfaceCurvatureScale_sub {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (y q : M) :
    surfaceCurvatureScale (fun m => Y m - Y y) q = surfaceCurvatureScale Y q := by
  have hfun : (fun m => Y m - Y y) = (fun m => (1 : ℝ) • (Y m - Y y)) := by
    funext m; simp
  have hq : (chartAt ℂ q) q ∈ (chartAt ℂ q).target :=
    (chartAt ℂ q).map_source (mem_chart_source ℂ q)
  have h := minimal_chart_curvature_scale_positive_dilation (regular q) hq (minimal q)
    zero_lt_one (Y y)
  simpa [surfaceCurvatureScale, hfun] using h

/-- Every actual embedded minimal disk bounded by a centered sphere supplies the
conformal-disk input package. The constant `2` is only the trivial ball bound;
no thinness, asymptote, curvature bound or metric is postulated here. -/
theorem centered_minimal_ball_disk_package {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ}
    (embedding : IsClosedEmbedding Y)
    (regular : ∀ p, RegularImmersionChart Y (chartAt ℂ p))
    (minimal : ∀ p, coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) = 0)
    (y : M) {U : Set M} {R_sm : ℝ}
    (hR_pos : 0 < R_sm) (hU_open : IsOpen U)
    (hU_maps : MapsTo (coordinateToEuclidean ∘ Y) U (ball (coordinateToEuclidean (Y y)) R_sm))
    (hU_fr : ∀ q ∈ frontier U, coordinateToEuclidean (Y q) ∈ sphere (coordinateToEuclidean (Y y)) R_sm)
    (hU_trans : ∀ q : M, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) = R_sm →
      ∃ a : M, q ∈ (chartAt ℂ a).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
          coordinateToEuclidean (Y y) - coordinateToEuclidean (Y q)⟫ ≠ 0)
    (hU_disk : ∃ D : closedBall (0 : ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D z).1 ∈ U) :
    ThinSlabVerticalDisk M (fun q => Y q - Y y) U (R_sm / 2) 2 := by
  have hfun : (fun q => Y q - Y y) = (fun q => (1 : ℝ) • (Y q - Y y)) := by funext q; simp
  have h2R : 2 * (R_sm / 2) = R_sm := by ring
  have hXsub : ∀ q : M, coordinateToEuclidean (Y q - Y y) =
      coordinateToEuclidean (Y q) - coordinateToEuclidean (Y y) := fun q => map_sub _ _ _
  refine
    { r_pos := half_pos hR_pos
      β₀_pos := by norm_num
      closedEmbedding := (Homeomorph.subRight (Y y)).isClosedEmbedding.comp embedding
      regular := fun p => by
        rw [hfun]; exact regular_chart_positive_dilation (regular p) zero_lt_one (Y y)
      minimal := fun p => by
        have hcomp : (fun q => Y q - Y y) ∘ (chartAt ℂ p).symm =
            fun w => (1 : ℝ) • ((Y ∘ (chartAt ℂ p).symm) w - Y y) := by funext w; simp
        rw [hcomp]
        exact coordinate_minimal_dilation_translation one_ne_zero (Y y) (minimal p)
      openV := hU_open
      mapsTo := fun q hq => by
        rw [mem_ball_zero_iff, h2R]
        change ‖coordinateToEuclidean (Y q - Y y)‖ < R_sm
        rw [hXsub q, ← dist_eq_norm]
        exact mem_ball.mp (hU_maps hq)
      frontierOnSphere := fun q hq => by
        rw [mem_sphere_zero_iff_norm, h2R]
        change ‖coordinateToEuclidean (Y q - Y y)‖ = R_sm
        rw [hXsub q, ← dist_eq_norm]
        exact mem_sphere.mp (hU_fr q hq)
      transverse := fun q hq => by
        have hdist : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) = R_sm :=
          mem_sphere.mp (hU_fr q hq)
        obtain ⟨a, hqa, v, hv⟩ := hU_trans q hdist
        refine ⟨a, hqa, v, ?_⟩
        have hfd : fderiv ℝ ((fun m => Y m - Y y) ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) =
            fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) := by
          have hdiff : DifferentiableAt ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) :=
            ((regular a _ ((chartAt ℂ a).map_source hqa)).1.differentiableAt (by simp))
          exact (hdiff.hasFDerivAt.sub_const (Y y)).fderiv
        rw [hfd]
        change ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
          -coordinateToEuclidean (Y q - Y y)⟫ ≠ 0
        rw [hXsub q, neg_sub]
        exact hv
      closedDisk := hU_disk
      slab := fun q hq => by
        rw [h2R]
        have hdist : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ≤ R_sm := by
          by_cases hqU : q ∈ U
          · exact (mem_ball.mp (hU_maps hqU)).le
          · exact (mem_sphere.mp (hU_fr q ⟨hq, by rw [hU_open.interior_eq]; exact hqU⟩)).le
        have hle : |(Y q - Y y) 2| ≤ ‖coordinateToEuclidean (Y q - Y y)‖ := by
          have h1 := PiLp.norm_apply_le (coordinateToEuclidean (Y q - Y y)) (2 : Fin 3)
          simpa [Real.norm_eq_abs] using h1
        rw [hXsub q, ← dist_eq_norm] at hle
        linarith only [hle, hdist, hR_pos] }


end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.surfaceCurvatureScale_sub
#print axioms TwoAxisHelicoid.centered_minimal_ball_disk_package
