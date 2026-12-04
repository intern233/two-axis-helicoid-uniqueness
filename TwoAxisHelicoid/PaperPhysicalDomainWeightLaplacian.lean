import TwoAxisHelicoid.PaperSubharmonicPhysicalDiskCurvature
import TwoAxisHelicoid.HarmonicChartWeingartenFrame

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Topology Metric InnerProductSpace Laplacian Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- The first fundamental form in a physical minimal chart supplies a strictly
subharmonic global weight, including at points mapped to the spatial origin. -/
theorem harmonic_conformal_radius_squared_laplacian {X:ℂ→E3} {z:ℂ} (harm:HarmonicAt X z)
    (iso:⟪fderiv ℝ X z 1,fderiv ℝ X z I⟫=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖):
    (Δ (fun w=>‖X w‖^2)) z=4*‖fderiv ℝ X z 1‖^2 := by
  let Y:=surfaceCartesianEquiv ∘ X
  let S:=fun w=>Y w ⬝ᵥ Y w
  obtain ⟨hy,conf⟩:=euclidean_coordinate_data_of_harmonic_conformal harm iso
  have ya:AnalyticAt ℝ Y z:=analyticAt_pi_iff.mpr fun j=>_root_.HarmonicAt.analyticAt (hy j)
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
  simpa only [same] using lap

/-- Uniform control of the normalized Laplacian of the logarithm of a defining
function makes b|X|²−log ρ subharmonic in every physical chart. -/
theorem physical_domain_weight_subharmonic {X:ℂ→E3} {ρ:ℂ→ℝ} {b:ℝ} {z:ℂ}
    (harm:HarmonicAt X z) (iso:⟪fderiv ℝ X z 1,fderiv ℝ X z I⟫=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖)
    (sρ:ContDiffAt ℝ 2 ρ z) (pρ:0<ρ z)
    (bound:(Δ (fun w=>Real.log (ρ w))) z≤4*b*‖fderiv ℝ X z 1‖^2) :
    0≤(Δ (fun w=>b*‖X w‖^2-Real.log (ρ w))) z := by
  let S:=fun w=>‖X w‖^2
  have ss:ContDiffAt ℝ 2 S z:=harm.1.norm_sq (𝕜:=ℝ)
  change 0≤(Δ (b • S - (fun w=>Real.log (ρ w)))) z
  have bs:ContDiffAt ℝ 2 (b • S) z:=ss.const_smul b
  rw [bs.laplacian_sub (sρ.log pρ.ne'),laplacian_smul b ss,smul_eq_mul]
  have eq:(Δ S) z=4*‖fderiv ℝ X z 1‖^2:=harmonic_conformal_radius_squared_laplacian harm iso
  rw [eq]
  linarith only [bound]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_domain_weight_subharmonic
