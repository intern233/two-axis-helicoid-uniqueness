import TwoAxisHelicoid.RadialDensityComparison
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter
open scoped ContDiff Topology

/-- Upper Jacobi comparison up to a finite radius. No positive lower bound on the
length of the meridian, nor any bounds on angular derivatives, are needed. -/
theorem radial_density_upper_of_jacobi_inequality {j : ℂ → ℝ} (smooth : ContDiff ℝ ∞ j)
    {R C : ℝ} (pos : 0 < R) (nonneg : 0 ≤ C)
    (axis : ∀ θ : ℝ, j ((θ:ℂ)*I) = 0)
    (initial : ∀ θ : ℝ, radialPartial j ((θ:ℂ)*I) = 1)
    (positive : ∀ z : ℂ, 0 < z.re → z.re < R → 0 ≤ j z)
    (jacobi : ∀ z : ℂ, 0 < z.re → z.re < R →
      radialPartial (radialPartial j) z ≤ C^2 * j z)
    {z : ℂ} (hz : 0 ≤ z.re) (small : z.re < R) :
    j z ≤ Real.exp (C*R) * z.re := by
  let Z := fun r : ℝ => (r:ℂ)+(z.im:ℂ)*I
  let f := fun r => j (Z r)
  let d := fun r => radialPartial j (Z r)
  let dd := fun r => radialPartial (radialPartial j) (Z r)
  have df (r : ℝ) : HasDerivAt f (d r) r := radial_slice_derivative smooth z.im r
  have ddf (r : ℝ) : HasDerivAt d (dd r) r := radial_slice_derivative (radialPartial_smooth smooth) z.im r
  have f0 : f 0 = 0 := by simp [f,Z,axis]
  have d0 : d 0 = 1 := by simp [d,Z,initial]
  have rr (r : ℝ) : (Z r).re = r := by simp [Z]
  let w := fun r => Real.exp (-(C*r))*(d r + C*f r)
  have dw (r : ℝ) : HasDerivAt w
      (Real.exp (-(C*r))*(-C)*(d r+C*f r) + Real.exp (-(C*r))*(dd r+C*d r)) r := by
    have h := (((hasDerivAt_id r).const_mul C).neg.exp).mul ((ddf r).add ((df r).const_mul C))
    convert h using 1 <;> first | (funext t; simp [w]) | simp
  have anti : AntitoneOn w (Ico (0:ℝ) R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico _ _)
      (fun r _ => (dw r).continuousAt.continuousWithinAt) (fun r _ => (dw r).differentiableAt.differentiableWithinAt)
    intro r hr
    rw [interior_Ico] at hr
    rw [(dw r).deriv]
    have h : dd r ≤ C^2*f r := jacobi _ ((rr r).symm ▸ hr.1) ((rr r).symm ▸ hr.2)
    have h' := mul_nonneg (Real.exp_pos (-(C*r))).le (sub_nonneg.mpr h)
    linarith only [show Real.exp (-(C*r))*(-C)*(d r+C*f r) + Real.exp (-(C*r))*(dd r+C*d r) =
      -(Real.exp (-(C*r))*(C^2*f r-dd r)) by ring, h']
  have du (r : ℝ) (hr : r∈Ioo (0:ℝ) R) : d r ≤ Real.exp (C*R) := by
    have h := anti ⟨le_rfl,pos⟩ ⟨hr.1.le,hr.2⟩ hr.1.le
    have w0 : w 0 = 1 := by simp [w,d0,f0]
    rw [w0] at h
    change Real.exp (-(C*r))*(d r+C*f r) ≤ 1 at h
    rw [Real.exp_neg,←div_eq_inv_mul,div_le_one (Real.exp_pos _)] at h
    have hf : 0 ≤ f r := positive _ ((rr r).symm ▸ hr.1) ((rr r).symm ▸ hr.2)
    exact (le_add_of_nonneg_right (mul_nonneg nonneg hf)).trans (h.trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2.le nonneg)))
  let v := fun r => Real.exp (C*R)*r - f r
  have dv (r : ℝ) : HasDerivAt v (Real.exp (C*R) - d r) r := by
    convert (((hasDerivAt_id r).const_mul (Real.exp (C*R))).sub (df r)) using 1 <;> first | (funext t; simp [v]) | simp
  have mono : MonotoneOn v (Ico (0:ℝ) R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
      (fun r _ => (dv r).continuousAt.continuousWithinAt) (fun r _ => (dv r).differentiableAt.differentiableWithinAt)
    intro r hr
    rw [(dv r).deriv]
    rw [interior_Ico] at hr
    exact sub_nonneg.mpr (du _ hr)
  have hh := mono ⟨le_rfl,pos⟩ ⟨hz,small⟩ hz
  have same : Z z.re = z := Complex.re_add_im _
  simpa [v,f0,f,same] using hh

#print axioms radial_density_upper_of_jacobi_inequality
end TwoAxisHelicoid
