import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Filter Set Metric Topology Bornology
open scoped Topology

/-- A single boundary point can be omitted in the maximum-modulus
estimate for a bounded holomorphic function. The proof applies the
ordinary maximum principle to z f(z)^n and then lets n increase. -/
theorem maximum_modulus_ignoring_zero {U : Set ℂ} {f : ℂ → ℂ}
    (bU : IsBounded U) (hol : DifferentiableOn ℂ f U)
    (cont : ∀ q∈closure U, q≠0 → ContinuousWithinAt f (closure U) q)
    {B : ℝ} (bound : ∀ q∈closure U, ‖f q‖≤B)
    (edge : ∀ q∈frontier U, q≠0 → ‖f q‖≤1) :
    ∀ p∈U, p≠0 → ‖f p‖≤1 := by
  obtain ⟨R,cap⟩ := isBounded_iff_forall_norm_le.mp bU.closure
  intro p hp np
  by_contra! high
  have pp := norm_pos_iff.mpr np
  obtain ⟨n,large⟩ := ((tendsto_pow_atTop_atTop_of_one_lt high).eventually_gt_atTop (R/‖p‖)).exists
  let F := fun z : ℂ => z*(f z)^n
  have continuous : ContinuousOn F (closure U) := by
    intro q hq
    by_cases eq : q=0
    · subst q
      rw [ContinuousWithinAt,show F 0=0 by simp [F],tendsto_zero_iff_norm_tendsto_zero]
      have lim : Tendsto (fun z : ℂ => ‖z‖*B^n) (𝓝[closure U] 0) (𝓝 0) := by
        simpa only [norm_zero,zero_mul] using
          (continuous_norm.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[closure U] (0:ℂ) ≤ 𝓝 0)).mul_const (B^n)
      apply squeeze_zero' (.of_forall fun z => norm_nonneg (F z)) _ lim
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [show ‖F z‖=‖z‖*‖f z‖^n by simp only [F,norm_mul,norm_pow]]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (bound z hz) _) (norm_nonneg _)
    · exact continuousWithinAt_id.mul ((cont q hq eq).pow n)
  have dc : DiffContOnCl ℂ F U := ⟨differentiableOn_id.mul (hol.pow n),continuous⟩
  have limit : ‖F p‖≤R := Complex.norm_le_of_forall_mem_frontier_norm_le bU dc (fun q hq => by
    by_cases eq : q=0
    · subst q
      simpa only [F,zero_mul,norm_zero] using (norm_nonneg p).trans (cap p (subset_closure hp))
    · rw [show ‖F q‖=‖q‖*‖f q‖^n by simp only [F,norm_mul,norm_pow]]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (edge q hq eq))).trans (cap q hq.1))
    (subset_closure hp)
  rw [show ‖F p‖=‖p‖*‖f p‖^n by simp only [F,norm_mul,norm_pow],mul_comm] at limit
  exact (not_lt_of_ge ((le_div_iff₀ pp).mpr limit)) large

end TwoAxisHelicoid.Paper
