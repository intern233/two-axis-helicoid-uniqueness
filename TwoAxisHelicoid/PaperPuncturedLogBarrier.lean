import TwoAxisHelicoid.PaperUnregularizedRadialTiltLaplacian
import TwoAxisHelicoid.LocalMinimumLaplacian

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Matrix Filter Topology Laplacian InnerProductSpace
open scoped Topology ContDiff

/-- A harmonic height, corrected by the logarithmic barrier with an additional strictly
subharmonic squared-radius term, cannot have an interior minimum on a regular minimal plaque. -/
theorem punctured_log_barrier_no_local_min {Y:ℂ→Fin 3→ℝ} {H:ℂ→ℝ} {z:ℂ}
    (harm:∀ j,HarmonicAt (fun w=>Y w j) z) (conf:ConformalCoordinateDerivatives Y z)
    (im:Injective (fderiv ℝ Y z)) (pos:0<Y z ⬝ᵥ Y z) (hh:HarmonicAt H z)
    {ε:ℝ} (eps:0<ε) :
    ¬IsLocalMin (fun w=>H w-ε*(Real.log (Y w ⬝ᵥ Y w)+(Y w ⬝ᵥ Y w))) z := by
  let S:=fun w=>Y w ⬝ᵥ Y w
  let L:=fun w=>Real.log (S w)
  have ya:AnalyticAt ℝ Y z:=analyticAt_pi_iff.mpr fun j=>_root_.HarmonicAt.analyticAt (harm j)
  have sa:AnalyticAt ℝ S z:=(spatialDotBilinear.analyticAt_bilinear (Y z,Y z)).comp₂ ya ya
  have la:AnalyticAt ℝ L z:=(analyticAt_log (show 0<S z from pos)).comp sa
  have ha:=_root_.HarmonicAt.analyticAt hh
  obtain ⟨_,gp,eq,_,_,_,_,_⟩:=harmonicChartNormal_data ya conf im
  have ls:0<(Δ S) z:=by
    change 0 < (Δ (fun w=>Y w ⬝ᵥ Y w)) z
    rw [spatial_laplacian_dot ya ya,harmonic_coordinate_laplacian_zero harm,zero_dotProduct,dotProduct_zero,←eq]
    linarith
  have ll:0≤(Δ L) z:=by
    change 0≤(Δ (fun w=>Real.log (Y w ⬝ᵥ Y w))) z
    rw [logarithmic_radius_laplacian_actual_normal_tilt harm conf im pos]
    positivity
  let Q:=L+S
  have qa:AnalyticAt ℝ Q z:=la.add sa
  have lq:0<(Δ Q) z:=by
    change 0<(Δ (L+S)) z
    rw [la.contDiffAt.laplacian_add sa.contDiffAt]
    linarith
  have ea:AnalyticAt ℝ (ε • Q) z:=analyticAt_const.mul qa
  intro hm
  have neg:=analytic_plane_laplacian_nonnegative_at_minimum (ha.sub ea) hm
  rw [ha.contDiffAt.laplacian_sub ea.contDiffAt,laplacian_smul ε qa.contDiffAt,hh.2.self_of_nhds] at neg
  change 0≤0-ε*(Δ Q) z at neg
  linarith [mul_pos eps lq]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.punctured_log_barrier_no_local_min

