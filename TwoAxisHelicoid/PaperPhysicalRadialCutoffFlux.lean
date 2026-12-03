import TwoAxisHelicoid.PaperRadialLogTiltIdentity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Matrix Set Filter Topology Function Laplacian InnerProductSpace

/-- In a conformal chart the Green boundary term for a cutoff of |X|²/R²
is bounded by 4C/R² times actual area density. All derivatives in the
left hand side are of the immersion and of the two displayed functions. -/
theorem physical_radial_log_cutoff_flux_bound {X : ℂ → Fin 3 → ℝ} {z : ℂ}
    (harm : ∀ k, HarmonicAt (fun w => X w k) z)
    (conf : ConformalCoordinateDerivatives X z) (inj : Injective (fderiv ℝ X z))
    (χ : ℝ → ℝ) {R C : ℝ} (rp : 0 < R)
    (dc : DifferentiableAt ℝ χ ((X z ⬝ᵥ X z)/R^2))
    (bound : |deriv χ ((X z ⬝ᵥ X z)/R^2)| ≤ C) :
    let U := fun w => χ ((X w ⬝ᵥ X w)/R^2)
    let V := fun w => Real.log (1 + X w ⬝ᵥ X w)
    |planePartial 1 U z * planePartial 1 V z +
      planePartial I U z * planePartial I V z| ≤
      (4*C/R^2)*(planePartial 1 X z ⬝ᵥ planePartial 1 X z) := by
  let S := fun w => X w ⬝ᵥ X w
  let g := planePartial 1 X z ⬝ᵥ planePartial 1 X z
  let k := deriv χ (S z/R^2)
  let n := harmonicChartNormal X z ⬝ᵥ X z
  have xa : AnalyticAt ℝ X z := analyticAt_pi_iff.mpr fun i => _root_.HarmonicAt.analyticAt (harm i)
  have sa : AnalyticAt ℝ S z := (spatialDotBilinear.analyticAt_bilinear (X z,X z)).comp₂ xa xa
  have sn : 0 ≤ S z := by simpa only [S,star_trivial] using dotProduct_star_self_nonneg (X z)
  have pos : 0 < 1+S z := by linarith
  have sp (v : ℂ) : planePartial v S z = 2 * (planePartial v X z ⬝ᵥ X z) := by
    change planePartial v (fun w => X w ⬝ᵥ X w) z = _
    rw [planePartial_dot xa.differentiableAt xa.differentiableAt,dotProduct_comm (X z)]
    ring
  have u (v : ℂ) : planePartial v (fun w => χ (S w/R^2)) z =
      (planePartial v S z/R^2)*k := by
    have d : HasFDerivAt (fun w=>S w/(R^2)) ((R^2)⁻¹ • fderiv ℝ S z) z := by
      have e : (fun w=>S w/(R^2))=(R^2)⁻¹ • S := by funext w; simp only [Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
      rw [e]
      exact sa.differentiableAt.hasFDerivAt.const_smul ((R^2)⁻¹)
    have h := dc.hasDerivAt.hasFDerivAt.comp z d
    change (fderiv ℝ (χ ∘ (fun w=>S w/R^2)) z) v = _
    rw [h.fderiv]
    change ((R^2)⁻¹ * planePartial v S z) * k = _
    ring
  have v (e : ℂ) : planePartial e (fun w => Real.log (1+S w)) z = planePartial e S z/(1+S z) := by
    have h := (Real.hasDerivAt_log pos.ne').hasFDerivAt.comp z
      (sa.differentiableAt.hasFDerivAt.const_add (1:ℝ))
    change (fderiv ℝ (Real.log ∘ (fun w=>1+S w)) z) e = _
    rw [h.fderiv]
    rfl
  obtain ⟨_,gp,ab,orth,_,nn,na,nb⟩ := harmonicChartNormal_data xa conf inj
  have p := conformal_tangent_parseval (W:=X z) gp rfl ab.symm orth nn na nb
  have de : (planePartial 1 S z)^2+(planePartial I S z)^2 = 4*g*(S z-n^2) := by
    rw [sp,sp]
    dsimp only [g,S,n]
    linear_combination 4*p
  have factor : |planePartial 1 S z/R^2*k*(planePartial 1 S z/(1+S z))+
      planePartial I S z/R^2*k*(planePartial I S z/(1+S z))| =
      |k|/R^2 * (((planePartial 1 S z)^2+(planePartial I S z)^2)/(1+S z)) := by
    rw [show planePartial 1 S z/R^2*k*(planePartial 1 S z/(1+S z))+
           planePartial I S z/R^2*k*(planePartial I S z/(1+S z)) =
           k/R^2*(((planePartial 1 S z)^2+(planePartial I S z)^2)/(1+S z)) by ring]
    have nnq : 0≤((planePartial 1 S z)^2+(planePartial I S z)^2)/(1+S z) :=
      div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) pos.le
    rw [abs_mul,abs_div,abs_of_nonneg (sq_nonneg R),abs_of_nonneg nnq]
  change |planePartial 1 (fun w => χ (S w/R^2)) z * planePartial 1 (fun w => Real.log (1+S w)) z +
    planePartial I (fun w => χ (S w/R^2)) z * planePartial I (fun w => Real.log (1+S w)) z| ≤ (4*C/R^2)*g
  rw [u,u,v,v,factor]
  have small : ((planePartial 1 S z)^2+(planePartial I S z)^2)/(1+S z) ≤ 4*g := by
    apply (div_le_iff₀ pos).mpr
    rw [de]
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg n]) (by positivity)
  calc
    _ ≤ |k|/R^2*(4*g) := mul_le_mul_of_nonneg_left small (by positivity)
    _ ≤ C/R^2*(4*g) := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right bound (sq_nonneg _)) (by positivity)
    _ = _ := by ring

end TwoAxisHelicoid.Paper
