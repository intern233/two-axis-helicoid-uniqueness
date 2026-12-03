import TwoAxisHelicoid.PaperUnregularizedRadialTiltLaplacian
import TwoAxisHelicoid.PaperRadialWeightLaplacianBound

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Topology Metric InnerProductSpace Laplacian Matrix
open scoped Topology ContDiff RealInnerProductSpace

/-- The exact Euclidean Laplacian of log radius is twice the metric density times the squared normal component divided by fourth power of radius. -/
theorem physical_log_radius_laplacian_normal_tilt {X:ℂ→E3} {z:ℂ} (harm:HarmonicAt X z)
    (iso:⟪fderiv ℝ X z 1,fderiv ℝ X z I⟫=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖)
    (inj:Injective (fderiv ℝ X z)) (away:X z≠0) :
    let Y:=surfaceCartesianEquiv ∘ X
    (Δ (fun w=>Real.log ‖X w‖)) z =
      2*‖fderiv ℝ X z 1‖^2*(harmonicChartNormal Y z ⬝ᵥ Y z)^2/‖X z‖^4 := by
  let Y:=surfaceCartesianEquiv ∘ X
  let S:=fun w=>Y w ⬝ᵥ Y w
  obtain ⟨hy,conf⟩:=euclidean_coordinate_data_of_harmonic_conformal harm iso
  have ya:AnalyticAt ℝ Y z:=analyticAt_pi_iff.mpr fun j=>_root_.HarmonicAt.analyticAt (hy j)
  have sa:AnalyticAt ℝ S z:=(spatialDotBilinear.analyticAt_bilinear (Y z,Y z)).comp₂ ya ya
  have same:S=fun w=>‖X w‖^2:=by
    funext w
    rw [←real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    rfl
  have dY:fderiv ℝ Y z=surfaceCartesianEquiv.toContinuousLinearMap.comp (fderiv ℝ X z):=by
    change fderiv ℝ (surfaceCartesianEquiv.toContinuousLinearMap ∘ X) z=_
    exact (surfaceCartesianEquiv.toContinuousLinearMap.hasFDerivAt.comp z (harm.1.differentiableAt two_ne_zero).hasFDerivAt).fderiv
  have term (v:ℂ):planePartial v Y z ⬝ᵥ planePartial v Y z=‖fderiv ℝ X z v‖^2:=by
    rw [←real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    simp only [planePartial,dY,ContinuousLinearMap.comp_apply]
    rfl
  have pos:0<S z:=by rw [same];exact sq_pos_of_pos (norm_pos_iff.mpr away)
  have eq:(fun w=>Real.log ‖X w‖)=(1/2:ℝ) • (fun w=>Real.log (S w)):=by
    funext w
    change Real.log ‖X w‖=(1/2:ℝ)*Real.log (S w)
    rw [same,Real.log_pow]
    push_cast
    ring
  have yi:Injective (fderiv ℝ Y z):=by
    rw [dY]
    exact surfaceCartesianEquiv.injective.comp inj
  have exactLap:=logarithmic_radius_laplacian_actual_normal_tilt hy conf yi pos
  change (Δ (fun w=>Real.log (S w))) z=4*(planePartial 1 Y z ⬝ᵥ planePartial 1 Y z)*(harmonicChartNormal Y z ⬝ᵥ Y z)^2/(S z)^2 at exactLap
  rw [term] at exactLap
  rw [eq,laplacian_smul (1/2:ℝ) ((sa.contDiffAt (n:=2)).log pos.ne'),smul_eq_mul,exactLap,congrFun same z]
  ring

end TwoAxisHelicoid.Paper
