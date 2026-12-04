import TwoAxisHelicoid.PolynomialHeightMeromorphic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric

/-- The maximum on a closed concentric annulus is controlled by its two
actual boundary circles. The radii need not form a geometric progression. -/
theorem annular_norm_le_from_two_circles {f : ℂ → ℂ} {a b C : ℝ}
    (hol : ∀ z : ℂ, a ≤ ‖z‖ → ‖z‖ ≤ b → DifferentiableAt ℂ f z)
    (boundary : ∀ z : ℂ, ‖z‖=a ∨ ‖z‖=b → ‖f z‖ ≤ C)
    {z : ℂ} (ha : a ≤ ‖z‖) (hb : ‖z‖ ≤ b) : ‖f z‖ ≤ C := by
  let V : Set ℂ := {w | a ≤ ‖w‖ ∧ ‖w‖ ≤ b}
  have closed : IsClosed V := (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)
  have bounded : Bornology.IsBounded V := (isBounded_closedBall (x:=(0:ℂ)) (r:=b)).subset
    (fun _ h => mem_closedBall_zero_iff.mpr h.2)
  have df : DiffContOnCl ℂ f V := ⟨fun w hw => (hol w hw.1 hw.2).differentiableWithinAt,by
    rw [closed.closure_eq]
    exact fun w hw => (hol w hw.1 hw.2).continuousAt.continuousWithinAt⟩
  apply norm_le_of_forall_mem_frontier_norm_le bounded df _ (subset_closure (show z ∈ V from ⟨ha,hb⟩))
  intro w hw
  apply boundary
  have mem : w ∈ V := closed.closure_eq ▸ frontier_subset_closure hw
  by_contra! ne
  have strict : {v : ℂ | a < ‖v‖ ∧ ‖v‖ < b} ∈ 𝓝 w :=
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).mem_nhds
      ⟨lt_of_le_of_ne mem.1 ne.1.symm,lt_of_le_of_ne mem.2 ne.2⟩
  exact hw.2 (mem_interior_iff_mem_nhds.mpr (mem_of_superset strict fun _ h => ⟨h.1.le,h.2.le⟩))

/-- A bound on the real part propagates across the same annulus even if
the imaginary part of the potential has no size bound. -/
theorem annular_abs_real_le_from_two_circles {f : ℂ → ℂ} {a b C : ℝ}
    (hol : ∀ z : ℂ, a ≤ ‖z‖ → ‖z‖ ≤ b → DifferentiableAt ℂ f z)
    (boundary : ∀ z : ℂ, ‖z‖=a ∨ ‖z‖=b → |(f z).re| ≤ C)
    {z : ℂ} (ha : a ≤ ‖z‖) (hb : ‖z‖ ≤ b) : |(f z).re| ≤ C := by
  have upper := annular_norm_le_from_two_circles (f:=fun w => exp (f w))
    (fun w h k => (hol w h k).cexp) (C:=Real.exp C) (fun w h => by
      rw [norm_exp]; exact Real.exp_le_exp.mpr ((abs_le.mp (boundary w h)).2)) ha hb
  have lower := annular_norm_le_from_two_circles (f:=fun w => exp (-f w))
    (fun w h k => (hol w h k).neg.cexp) (C:=Real.exp C) (fun w h => by
      rw [norm_exp,neg_re]; exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (boundary w h)).1])) ha hb
  rw [norm_exp] at upper
  rw [norm_exp,neg_re] at lower
  exact abs_le.mpr ⟨by linarith [Real.exp_le_exp.mp lower],Real.exp_le_exp.mp upper⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.annular_norm_le_from_two_circles
#print axioms TwoAxisHelicoid.Paper.annular_abs_real_le_from_two_circles
