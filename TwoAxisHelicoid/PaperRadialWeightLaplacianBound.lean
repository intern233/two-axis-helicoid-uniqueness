import TwoAxisHelicoid.PaperHalfspaceDiskCurvature
import TwoAxisHelicoid.HarmonicChartWeingartenFrame

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Topology Metric InnerProductSpace Laplacian Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Radius squared has Laplacian four times the physical squared speed on a conformal harmonic parameter. Thus the Laplacian of the log radius is bounded above by twice the squared speed divided by squared radius. -/
theorem actual_radius_squared_and_log_laplacian_bound {X:ℂ→E3} {z:ℂ} (harm:HarmonicAt X z)
    (iso:⟪fderiv ℝ X z 1,fderiv ℝ X z I⟫=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖)
    (away:X z≠0) :
    (Δ (fun w=>‖X w‖^2)) z=4*‖fderiv ℝ X z 1‖^2 ∧
    (Δ (fun w=>Real.log ‖X w‖)) z≤2*‖fderiv ℝ X z 1‖^2/‖X z‖^2 := by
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
  have lap:(Δ S) z=4*‖fderiv ℝ X z 1‖^2:=by
    change (Δ (fun w=>Y w ⬝ᵥ Y w)) z=_
    rw [spatial_laplacian_dot ya ya,harmonic_coordinate_laplacian_zero hy,zero_dotProduct,dotProduct_zero,term,term,←iso.2]
    ring
  have pos:0<S z:=by rw [same];exact sq_pos_of_pos (norm_pos_iff.mpr away)
  have eq:(fun w=>Real.log ‖X w‖)=(1/2:ℝ) • (fun w=>Real.log (S w)):=by
    funext w
    change Real.log ‖X w‖=(1/2:ℝ)*Real.log (S w)
    rw [same,Real.log_pow]
    push_cast
    ring
  refine ⟨same ▸ lap,?_⟩
  have l:=DifferentialGeometry.Analysis.laplacian_log (sa.contDiffAt (n:=2)) pos.ne'
  have up:(Δ (fun w=>Real.log (S w))) z≤4*‖fderiv ℝ X z 1‖^2/S z:=by
    rw [l,lap]
    exact sub_le_self _ (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
  rw [eq,laplacian_smul (1/2:ℝ) ((sa.contDiffAt (n:=2)).log pos.ne'),smul_eq_mul]
  rw [←show S z=‖X z‖^2 from congrFun same z]
  calc
    _≤(1/2:ℝ)*(4*‖fderiv ℝ X z 1‖^2/S z):=mul_le_mul_of_nonneg_left up (by norm_num)
    _=_:=by ring

end TwoAxisHelicoid.Paper
