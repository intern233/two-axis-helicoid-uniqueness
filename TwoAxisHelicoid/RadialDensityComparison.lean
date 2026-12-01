import TwoAxisHelicoid.PolarLengthCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter
open scoped ContDiff Topology

theorem radial_slice_derivative {j : ℂ → ℝ} (smooth : ContDiff ℝ ∞ j) (θ r : ℝ) :
    HasDerivAt (fun t : ℝ => j ((t:ℂ)+(θ:ℂ)*I))
      (radialPartial j ((r:ℂ)+(θ:ℂ)*I)) r := by
  have h := (smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
    (Complex.ofRealCLM.hasFDerivAt.hasDerivAt.add_const ((θ:ℂ)*I))
  simpa [radialPartial,Function.comp_def] using h

/-- Nonnegative radial second derivative and the actual polar initial
data force the angular Jacobi density to be at least the radius. -/
theorem radial_density_ge_radius {j : ℂ → ℝ} (smooth : ContDiff ℝ ∞ j)
    {R : ℝ} (positiveR : 0<R)
    (axis : ∀ θ : ℝ,j ((θ:ℂ)*I)=0)
    (initial : ∀ θ : ℝ,radialPartial j ((θ:ℂ)*I)=1)
    (convex : ∀ z : ℂ,0<z.re → z.re<R → 0≤radialPartial (radialPartial j) z)
    {z : ℂ} (nonnegative : 0≤z.re) (small : z.re<R) : z.re≤j z := by
  let f : ℝ → ℝ := fun r => j ((r:ℂ)+(z.im:ℂ)*I)
  let df : ℝ → ℝ := fun r => radialPartial j ((r:ℂ)+(z.im:ℂ)*I)
  have derivative (r : ℝ) : HasDerivAt f (df r) r := radial_slice_derivative smooth z.im r
  have second (r : ℝ) : HasDerivAt df
      (radialPartial (radialPartial j) ((r:ℂ)+(z.im:ℂ)*I)) r :=
    radial_slice_derivative (radialPartial_smooth smooth) z.im r
  have monotone : MonotoneOn df (Ico (0:ℝ) R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
      (fun r _ => (second r).continuousAt.continuousWithinAt)
      (fun r _ => (second r).differentiableAt.differentiableWithinAt)
    intro r hr
    rw [interior_Ico] at hr
    rw [(second r).deriv]
    exact convex _ (by simpa using hr.1) (by simpa using hr.2)
  have lowerDerivative (r : ℝ) (hr : r∈Ico (0:ℝ) R) : 1≤df r := by
    have h := monotone ⟨le_rfl,positiveR⟩ hr hr.1
    simpa only [df,ofReal_zero,zero_add,initial] using h
  have monotoneDifference : MonotoneOn (fun r => f r-r) (Ico (0:ℝ) R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
      (fun r _ => ((derivative r).sub (hasDerivAt_id r)).continuousAt.continuousWithinAt)
      (fun r _ => ((derivative r).sub (hasDerivAt_id r)).differentiableAt.differentiableWithinAt)
    intro r hr
    rw [interior_Ico] at hr
    rw [((derivative r).sub (hasDerivAt_id r)).deriv]
    exact sub_nonneg.mpr (lowerDerivative r ⟨hr.1.le,hr.2⟩)
  have lower := monotoneDifference ⟨le_rfl,positiveR⟩ ⟨nonnegative,small⟩ nonnegative
  have reconstruct : (z.re:ℂ)+(z.im:ℂ)*I=z := by apply Complex.ext <;> simp
  simp only [f,ofReal_zero,zero_add,axis,sub_zero,reconstruct] at lower
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.radial_density_ge_radius
