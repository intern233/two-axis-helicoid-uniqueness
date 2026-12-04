import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology

/-- Avoiding a wedge about a differentiable graph separates all sufficiently
short secants from its tangent plane, with a uniform positive aperture. -/
theorem tangent_secants_of_graph_wedge {S : Set (ℂ × ℝ)} {u : ℂ → ℝ}
    {D : ℂ →L[ℝ] ℝ} (atOrigin : u 0 = 0) (diff : HasFDerivAt u D 0)
    {r α : ℝ} (hr : 0 < r) (hα : 0 < α)
    (avoid : ∀ z ∈ ball (0 : ℂ) r \ {0}, ∀ t : ℝ, |t| < α * ‖z‖ → (z,u z+t) ∉ S) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℂ × ℝ in 𝓝 0,
      p ∈ S → ‖p‖ ≤ C * |p.2 - D p.1| := by
  let h := 2 / α
  have hh : 0 < h := by dsimp [h]; positivity
  let C := 1 + (‖D‖ + 1) * h
  have hC : 0 < C := by dsimp [C]; positivity
  have remainder : ∀ᶠ z : ℂ in 𝓝 0, |u z - D z| ≤ (α/2) * ‖z‖ := by
    simpa only [atOrigin,sub_zero,Real.norm_eq_abs] using diff.isLittleO.bound (half_pos hα)
  have fstLim : Tendsto (Prod.fst : ℂ × ℝ → ℂ) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt
  refine ⟨C,hC,?_⟩
  filter_upwards [fstLim.eventually remainder,
    fstLim.eventually (ball_mem_nhds (0 : ℂ) hr)] with p approx near hS
  let b := |p.2 - D p.1|
  have hb : 0 ≤ b := abs_nonneg _
  have small : (α/2)*‖p.1‖ ≤ b := by
    by_cases zero : p.1 = 0
    · simpa only [zero,norm_zero,mul_zero] using hb
    have lower : α*‖p.1‖ ≤ |p.2 - u p.1| := by
      by_contra! bad
      exact avoid p.1 ⟨near,zero⟩ (p.2-u p.1) bad (by simpa using hS)
    have tri := norm_sub_le_norm_sub_add_norm_sub p.2 (D p.1) (u p.1)
    simp only [Real.norm_eq_abs,abs_sub_comm (D p.1) (u p.1)] at tri
    dsimp [b]
    linarith
  have zbound : ‖p.1‖ ≤ h * b := by
    dsimp [h]
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]
    linarith
  have ell : ‖D p.1‖ ≤ ‖D‖ * ‖p.1‖ := D.le_opNorm _
  have vbound : ‖p.2‖ ≤ b + ‖D‖ * ‖p.1‖ := by
    calc
      ‖p.2‖ = ‖(p.2-D p.1)+D p.1‖ := by rw [sub_add_cancel]
      _ ≤ ‖p.2-D p.1‖+‖D p.1‖ := norm_add_le _ _
      _ ≤ b+‖D‖ * ‖p.1‖ := add_le_add (le_refl _) ell
  rw [Prod.norm_def]
  apply max_le
  · apply zbound.trans
    dsimp [C]
    nlinarith [mul_nonneg (norm_nonneg D) (mul_nonneg hh.le hb)]
  · apply vbound.trans
    dsimp [C]
    nlinarith [mul_nonneg (norm_nonneg D) (sub_nonneg.mpr zbound),mul_nonneg hh.le hb]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.tangent_secants_of_graph_wedge
