import TwoAxisHelicoid.PaperLogGraphMetric
import TwoAxisHelicoid.SmoothImmersionLeftInverse
import TwoAxisHelicoid.ConformalPlaneColumns

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex Matrix
open scoped Topology ContDiff

/-- The transition from an actual bounded-slope log graph to a regular
conformal surface chart is automatically smooth and has uniformly
bounded real distortion. The coordinates themselves, the derivative of
the transition, and its distortion are measured on the actual surface. -/
theorem log_graph_conformal_chart_distortion {Y : ℂ → Fin 3 → ℝ} {G : ℂ → ℂ} {u : ℂ → ℝ} {z : ℂ}
    (sy : ContDiffAt ℝ ∞ Y (G z)) (iy : Injective (fderiv ℝ Y (G z)))
    (cy : ConformalCoordinateDerivatives Y (G z)) (cg : ContinuousAt G z)
    (su : ContDiffAt ℝ ∞ u z) (same : Y ∘ G =ᶠ[𝓝 z] logarithmicGraph u)
    (slope : ‖fderiv ℝ u z‖≤‖exp z‖) :
    ContDiffAt ℝ ∞ G z ∧ ‖fderiv ℝ G z‖^2≤4*|(fderiv ℝ G z).det| := by
  have sg := contDiffAt_of_comp_immersion sy iy cg ((logarithmicGraph_contDiffAt su).congr_of_eventuallyEq same)
  have dy := sy.differentiableAt (by simp)
  have dg := sg.differentiableAt (by simp)
  let D := fderiv ℝ Y (G z)
  let L := fderiv ℝ G z
  let m := D 1 ⬝ᵥ D 1
  let c := ‖exp z‖^2
  have mp : 0<m := spatial_dot_self_pos (fun eq => one_ne_zero (iy (eq.trans D.map_zero.symm)))
  have cp : 0≤c := sq_nonneg _
  have columns := (conformalCoordinateDerivatives_iff_dot dy).mp cy
  have comp : D.comp L=fderiv ℝ (logarithmicGraph u) z := (fderiv_comp z dy dg).symm.trans same.fderiv_eq
  have metric (v : ℂ) : m*‖L v‖^2=c*‖v‖^2+(fderiv ℝ u z v)^2 := by
    have form := spatial_conformal_pairing D columns.1 columns.2 (L v) (L v)
    have val : D (L v)=fderiv ℝ (logarithmicGraph u) z v := congrArg (fun T:ℂ →L[ℝ] (Fin 3 → ℝ) => T v) comp
    calc
      _ = D (L v) ⬝ᵥ D (L v) := by simpa only [m,Complex.sq_norm,Complex.normSq_apply] using form.symm
      _ = _ := by rw [val]; exact log_graph_tangent_metric (su.differentiableAt (by simp)) v
  have bound (v:ℂ) : (fderiv ℝ u z v)^2≤c*‖v‖^2 := by
    have b := ((fderiv ℝ u z).le_opNorm v).trans (mul_le_mul_of_nonneg_right slope (norm_nonneg v))
    simpa only [Real.norm_eq_abs,sq_abs,mul_pow,c] using
      (sq_le_sq₀ (norm_nonneg (fderiv ℝ u z v)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr b
  refine ⟨sg,opnorm_square_of_directional_bound L (by positivity) (fun v => ?_)⟩
  apply directional_distortion_of_conformal_bounds L (m:=m) (c:=c) mp _ v
  intro w
  have nn := mul_nonneg cp (sq_nonneg ‖w‖)
  constructor <;> linarith [metric w,bound w,sq_nonneg (fderiv ℝ u z w)]

end TwoAxisHelicoid.Paper
