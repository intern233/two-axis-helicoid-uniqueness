import TwoAxisHelicoid.MinimalNormalRadialLifts
import TwoAxisHelicoid.MinimalNormalCurveEstimate

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology ContDiff RealInnerProductSpace

noncomputable def fixedNormalProjection (n : SurfaceEuclideanSpace) :
    SurfaceEuclideanSpace →L[ℝ] SurfaceEuclideanSpace :=
  ContinuousLinearMap.id ℝ _ - (ContinuousLinearMap.toSpanSingleton ℝ n).comp (innerSL ℝ n)

theorem fixedNormalProjection_apply (n u : SurfaceEuclideanSpace) :
    fixedNormalProjection n u = projectedTangentVelocity u n := by
  simp only [fixedNormalProjection, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    innerSL_apply_apply, projectedTangentVelocity, real_inner_comm n u]

/-- A physical curvature bound gives a continuous, injective section
over a definite disk of the tangent plane. The section consists of points
on the actual surface. Neither a graphical patch nor its projection
inverse is assumed in the hypotheses. -/
theorem minimal_curvature_ball_projection_section {M : Type*} [TopologicalSpace M]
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
    ∃ f : SurfaceEuclideanSpace → M, f 0 = p ∧ ContinuousOn f (ball 0 r) ∧
      (∀ u ∈ ball 0 r, dist (X (f u)) (X p) ≤ 4*‖u‖ ∧
        ‖N (f u) - N p‖ ≤ 4*B*‖u‖ ∧
        (⟪u,N p⟫ = 0 → fixedNormalProjection (N p) (X (f u) - X p) = u)) ∧
      InjOn f (ball 0 r ∩ {u | ⟪u,N p⟫ = 0}) := by
  intro X
  obtain ⟨γ, start, derivative, travel, endpoint⟩ := minimal_normal_radial_lifts
    embedded regular minimal continuous unit perpendicular p rp
  let f := fun u => γ u 1
  let P := fixedNormalProjection (N p)
  have interval {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t ∈ Ioo (-1 : ℝ) 2 :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have speed (u : SurfaceEuclideanSpace) (t : ℝ) :
      ‖normalPlaneLift (N p) (N (γ u t)) u‖ ≤ 4*‖u‖ :=
    ((normalPlaneLift (N p) (N (γ u t))).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (normalPlaneLift_norm_le (unit p) (unit _)) (norm_nonneg u))
  have normal (u : SurfaceEuclideanSpace) (hu : u ∈ ball 0 r)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖N (γ u t) - N p‖ ≤ 4*B*‖u‖*t := by
    have small : ‖u‖ < r := by simpa only [mem_ball, dist_zero_right] using hu
    have bound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : surfaceCurvatureScale Y (γ u s) ≤ B := by
      apply curvature
      exact (travel u s hs).trans ((mul_le_mul
        (mul_le_mul_of_nonneg_left small.le (by norm_num : (0 : ℝ) ≤ 4))
        hs.2 hs.1 (by positivity : 0 ≤ 4*r)).trans (by simpa only [mul_one] using room))
    have changeNormal := minimal_normal_curve_variation embedded.isEmbedding regular minimal
      continuous unit perpendicular Bp (fun s hs => derivative u s (interval hs))
      bound (fun s _ => speed u s) t ht
    calc
      _ ≤ B * (4*‖u‖) * t := by simpa only [Function.comp_apply, start] using changeNormal
      _ = _ := by ring
  have near (u : SurfaceEuclideanSpace) (hu : u ∈ ball 0 r)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |⟪N p,N (γ u t)⟫ - 1| ≤ 1/4 := by
    apply unit_normal_close_implies_lift_cutoff (unit p)
    have small : ‖u‖ ≤ r := le_of_lt (by simpa only [mem_ball, dist_zero_right] using hu)
    exact (normal u hu t ht).trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ 4*B))
      ht.2 ht.1 (by positivity : 0 ≤ 4*B*r)).trans (by simpa only [mul_one] using angle))
  have right (u : SurfaceEuclideanSpace) (hu : u ∈ ball 0 r) (tangent : ⟪u,N p⟫ = 0) :
      P (X (f u) - X p) = u := by
    have projected (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivAt (P ∘ X ∘ γ u) u t := by
      have hd := P.hasFDerivAt.comp_hasDerivAt t (derivative u t (interval ht))
      have value : P (normalPlaneLift (N p) (N (γ u t)) u) = u := by
        rw [fixedNormalProjection_apply]
        exact normalPlaneLift_projects_to_reference (unit p) tangent (near u hu t ht)
      rw [value] at hd
      exact hd
    let h := fun t : ℝ => P (X (γ u t)) - t • u
    have zero (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt h 0 t := by
      simpa only [h, Function.comp_def, id_eq, one_smul, sub_self] using
        (projected t ht).fun_sub ((hasDerivAt_id t).smul_const u)
    have constant := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t ht => (zero t ht).hasDerivWithinAt) (C := 0) (fun _ _ => by simp)
      1 (right_mem_Icc.mpr zero_le_one)
    simp only [h, start, one_smul, zero_smul, sub_zero, zero_mul,
      norm_le_zero_iff, sub_eq_zero] at constant
    rw [map_sub]
    change P (X (γ u 1)) - P (X p) = u
    exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp constant).trans (add_comm _ _))
  have center : f 0 = p := by
    have zero := travel 0 1 (right_mem_Icc.mpr zero_le_one)
    have same : X (f 0) = X p := dist_le_zero.mp (by simpa only [norm_zero, mul_zero, zero_mul] using zero)
    exact embedded.injective (surfaceCartesianEquiv.symm.injective same)
  refine ⟨f, center, endpoint, ?_, ?_⟩
  · intro u hu
    exact ⟨by simpa only [mul_one] using travel u 1 (right_mem_Icc.mpr zero_le_one),
      by simpa only [mul_one] using normal u hu 1 (right_mem_Icc.mpr zero_le_one), right u hu⟩
  · intro u hu v hv equal
    have left := right u hu.1 hu.2
    have right' := right v hv.1 hv.2
    rw [equal] at left
    exact left.symm.trans right'

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.minimal_curvature_ball_projection_section
