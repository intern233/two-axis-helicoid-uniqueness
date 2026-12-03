import TwoAxisHelicoid.PaperRadialLogTiltIdentity
import TwoAxisHelicoid.PaperHalfspaceDiskCurvature

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Matrix Topology Laplacian InnerProductSpace
open scoped Topology ContDiff

/-- Exact Laplacian of log squared radius away from the chosen origin. It detects the squared normal component of the actual position. The scalar density is invariant when the coordinate normal is reversed. -/
theorem logarithmic_radius_laplacian_actual_normal_tilt {Y:ℂ→Fin 3→ℝ} {z:ℂ}
    (harm:∀ j,HarmonicAt (fun w=>Y w j) z) (conf:ConformalCoordinateDerivatives Y z)
    (inj:Injective (fderiv ℝ Y z)) (pos:0<Y z ⬝ᵥ Y z):
    (Δ (fun w=>Real.log (Y w ⬝ᵥ Y w))) z =
      4*(planePartial 1 Y z ⬝ᵥ planePartial 1 Y z)*(harmonicChartNormal Y z ⬝ᵥ Y z)^2/(Y z ⬝ᵥ Y z)^2 := by
  let S:=fun w=>Y w ⬝ᵥ Y w
  have ya:AnalyticAt ℝ Y z:=analyticAt_pi_iff.mpr fun j=>_root_.HarmonicAt.analyticAt (harm j)
  have sa:AnalyticAt ℝ S z:=(spatialDotBilinear.analyticAt_bilinear (Y z,Y z)).comp₂ ya ya
  have d (v:ℂ):fderiv ℝ S z v=2*(planePartial v Y z ⬝ᵥ Y z):=by
    change planePartial v (fun w=>Y w ⬝ᵥ Y w) z=_
    rw [planePartial_dot ya.differentiableAt ya.differentiableAt,dotProduct_comm (Y z)]
    ring
  obtain ⟨_,gp,eq,ortho,_,nn,na,nb⟩:=harmonicChartNormal_data ya conf inj
  have parse:=conformal_tangent_parseval (W:=Y z) gp rfl eq.symm ortho nn na nb
  have lap:(Δ S) z=4*(planePartial 1 Y z ⬝ᵥ planePartial 1 Y z):=by
    change (Δ (fun w=>Y w ⬝ᵥ Y w)) z=_
    rw [spatial_laplacian_dot ya ya,harmonic_coordinate_laplacian_zero harm,zero_dotProduct,dotProduct_zero,←eq]
    ring
  have id:=DifferentialGeometry.Analysis.laplacian_log (sa.contDiffAt (n:=2)) (show S z≠0 from pos.ne')
  rw [lap,d,d] at id
  change (Δ (fun w=>Real.log (S w))) z=_
  rw [id]
  dsimp only [S]
  field_simp [pos.ne']
  nlinarith only [parse]

end TwoAxisHelicoid.Paper
