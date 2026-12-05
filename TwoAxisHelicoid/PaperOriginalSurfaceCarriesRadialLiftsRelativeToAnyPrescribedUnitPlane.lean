import TwoAxisHelicoid.EmbeddedNormalPlaneLift
import TwoAxisHelicoid.EmbeddedOperatorRadialLifts

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology ContDiff RealInnerProductSpace

/-- Integrate the bounded inverse-projection field on the original surface
with an independently prescribed unit reference normal. The endpoint varies
continuously with the prescribed planar displacement. -/
theorem original_surface_radial_lifts_for_any_prescribed_unit_reference_normal {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {N : M → SurfaceEuclideanSpace} (continuous : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (m₀ : SurfaceEuclideanSpace) (hm₀ : ‖m₀‖=1)
    (p : M) {r : ℝ} (rp : 0 < r) :
    let X := coordinateToEuclidean ∘ Y
    ∃ γ : SurfaceEuclideanSpace → ℝ → M,
      (∀ u, γ u 0 = p) ∧
      (∀ u t, t ∈ Ioo (-1 : ℝ) 2 → HasDerivAt (X ∘ γ u)
        (normalPlaneLift m₀ (N (γ u t)) u) t) ∧
      (∀ u t, t ∈ Icc (0 : ℝ) 1 → dist (X (γ u t)) (X p) ≤ 4 * ‖u‖ * t) ∧
      ContinuousOn (fun u => γ u 1) (ball 0 r) := by
  intro X
  classical
  obtain ⟨A, smooth, bound, agrees⟩ := embedded_normal_plane_lift_extension
    embedded regular minimal continuous unit perpendicular hm₀
  have charts (x : Fin 3 → ℝ) (hx : x ∈ range Y) :
      ∃ (Z : ℂ → Fin 3 → ℝ) (z : ℂ), Z z = x ∧ ContDiffAt ℝ 2 Z z ∧
        Function.Injective (fderiv ℝ Z z) ∧ ∀ᶠ w in 𝓝 z, Z w ∈ range Y ∧
          ∀ u : SurfaceEuclideanSpace, ∃ v : ℂ, fderiv ℝ Z w v = A (Z w) u := by
    obtain ⟨q,rfl⟩ := hx
    let e := chartAt ℂ q
    have inside : e q ∈ e.target := e.map_source (mem_chart_source ℂ q)
    refine ⟨Y ∘ e.symm, e q, congrArg Y (e.left_inv (mem_chart_source ℂ q)),
      (regular q _ inside).1.of_le (by norm_num), (regular q _ inside).2, ?_⟩
    filter_upwards [e.open_target.mem_nhds inside] with w hw
    refine ⟨mem_range_self _, ?_⟩
    intro u
    obtain ⟨v, tangent⟩ := normal_plane_lift_tangent_in_chart regular continuous unit
      perpendicular m₀ u (regular q) (e.map_target hw)
    refine ⟨v, ?_⟩
    rw [e.right_inv hw] at tangent
    simpa only [Function.comp_apply, agrees, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe] using tangent
  obtain ⟨η, start, orbit, _, endpoint⟩ := embedded_operator_radial_lifts
    embedded.isClosed_range smooth (by positivity) bound charts (mem_range_self p) rp
  let inverse := Function.extend Y id (fun _ => p)
  have inv (q : M) : inverse (Y q) = q := embedded.injective.extend_apply _ _ q
  let γ := fun u t => inverse (η u t)
  have back (u : SurfaceEuclideanSpace) (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 2) : Y (γ u t) = η u t := by
    obtain ⟨q, value⟩ := (orbit u t ht).1
    change Y (inverse (η u t)) = η u t
    rw [← value, inv]
  have at0 (u : SurfaceEuclideanSpace) : γ u 0 = p := by
    simp only [γ, start, inv]
  have derivative (u : SurfaceEuclideanSpace) (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 2) :
      HasDerivAt (X ∘ γ u) (normalPlaneLift m₀ (N (γ u t)) u) t := by
    have raw := coordinateToEuclidean.hasFDerivAt.comp_hasDerivAt t (orbit u t ht).2
    have velocity : coordinateToEuclidean (A (η u t) u) = normalPlaneLift m₀ (N (γ u t)) u := by
      rw [← back u t ht, agrees, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        surfaceEuclidean_toCartesian]
    rw [velocity] at raw
    apply raw.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact congrArg coordinateToEuclidean (back u s hs)
  have interval {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t ∈ Ioo (-1 : ℝ) 2 :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨γ, at0, derivative, ?_, ?_⟩
  · intro u t ht
    have speed (s : ℝ) (_ : s ∈ Ico (0 : ℝ) 1) :
        ‖normalPlaneLift m₀ (N (γ u s)) u‖ ≤ 4 * ‖u‖ :=
      ((normalPlaneLift m₀ (N (γ u s))).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (normalPlaneLift_norm_le hm₀ (unit _)) (norm_nonneg u))
    simpa only [Function.comp_apply, at0, ← dist_eq_norm, sub_zero] using
      norm_image_sub_le_of_norm_deriv_le_segment'
        (fun s hs => (derivative u s (interval hs)).hasDerivWithinAt) speed t ht
  · apply embedded.isEmbedding.isInducing.continuousOn_iff.mpr
    have equality : Y ∘ (fun u => γ u 1) = fun u => η u 1 :=
      funext (fun u => back u 1 (by norm_num))
    rw [equality]
    exact endpoint

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.original_surface_radial_lifts_for_any_prescribed_unit_reference_normal
