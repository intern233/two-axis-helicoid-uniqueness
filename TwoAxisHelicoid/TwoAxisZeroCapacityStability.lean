import TwoAxisHelicoid.BallChartIntrinsicStability
import TwoAxisHelicoid.PlanarOpenMetricIntegral
import TwoAxisHelicoid.RadialMetricExtension
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.PartialDiffeomorph.Chart
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Integration.Measure.Riemannian.Properties
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Zero-Capacity Extension of Intrinsic Jacobi Stability Across Isolated Punctures

In dimension `2`, a single point has zero logarithmic capacity. Consequently, if a smooth
Riemannian surface `(M, g)` with continuous potential `V : M → ℝ` satisfies the intrinsic
Jacobi stability inequality `0 ≤ intrinsicJacobiEnergy g V ψ` for all smooth compactly
supported tests `ψ` vanishing near a closed discrete set of punctures `P ⊆ M`, then the
same inequality holds for **all** smooth compactly supported tests `φ : M → ℝ` (including
tests nonzero at the punctures `P`).

In particular, for a blowdown singular leaf `Λ` whose removable punctures `P ⊆ S \ {0}`
are filled by smooth minimal disks (`TwoAxisSingularSmoothLeaf`), `1/2`-stability (or
general `c`-stability) on the regular leaf `Λ` extends automatically to the puncture-filled
smooth minimal surface `Λ̄ = Λ ∪ P`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid.Paper

open Complex Set Filter Metric MeasureTheory Topology Function Bundle Manifold
open scoped Topology Manifold ContDiff RealInnerProductSpace ENNReal TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Measure
  DifferentialGeometry.Integral.Measure

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ### Part 1: Explicit 2D Dyadic-Average Zero-Capacity Cutoff on `ℂ` -/

/-- A fixed smooth unit bump on `ℂ` with `b = 1` on `closedBall 0 1` and `b = 0` outside `ball 0 2`. -/
private def unitComplexBump : ContDiffBump (0 : ℂ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private lemma volume_real_closedBall_complex_le (z₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall z₀ r) ≤ 4 * r ^ 2 := by
  have heq : volume.real (closedBall z₀ r) = r ^ 2 * Real.pi := by
    rw [Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr, ENNReal.coe_toReal]
    rfl
  rw [heq]
  nlinarith [Real.pi_le_four, sq_nonneg r]

private lemma unitComplexBump_contDiff : ContDiff ℝ ∞ (unitComplexBump : ℂ → ℝ) :=
  unitComplexBump.contDiff (n := (⊤ : ℕ∞))

private lemma unitComplexBump_fderiv_bdd :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z : ℂ, ‖fderiv ℝ unitComplexBump z‖ ≤ D := by
  have hcont : Continuous (fderiv ℝ (unitComplexBump : ℂ → ℝ)) :=
    unitComplexBump_contDiff.continuous_fderiv (by simp)
  have hsupp : HasCompactSupport (fderiv ℝ (unitComplexBump : ℂ → ℝ)) :=
    unitComplexBump.hasCompactSupport.fderiv ℝ
  obtain ⟨D, hD⟩ := hcont.bounded_above_of_compact_support hsupp
  exact ⟨max 0 D, le_max_left _ _, fun z => (hD z).trans (le_max_right _ _)⟩

/-- **2D Zero-Capacity Puncture Cutoff**:
for any outer radius `r₀ > 0` and any `ε > 0`, there is a `C^∞` cutoff `η : ℂ → ℝ` with
`0 ≤ η ≤ 1`, `η = 0` on a ball around `0`, `η = 1` outside `ball 0 r₀`, and
`∫ z : ℂ, ‖fderiv ℝ η z‖ ^ 2 < ε`. -/
theorem exists_smooth_puncture_cutoff {r₀ ε : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) :
    ∃ (η : ℂ → ℝ) (δ : ℝ),
      0 < δ ∧ δ < r₀ ∧
      ContDiff ℝ ∞ η ∧
      (∀ z : ℂ, 0 ≤ η z ∧ η z ≤ 1) ∧
      (∀ z ∈ ball (0 : ℂ) δ, η z = 0) ∧
      (∀ z : ℂ, r₀ ≤ ‖z‖ → η z = 1) ∧
      Integrable (fun z : ℂ => ‖fderiv ℝ η z‖ ^ 2) ∧
      (∫ z : ℂ, ‖fderiv ℝ η z‖ ^ 2) < ε := by
  obtain ⟨D, hD0, hD⟩ := unitComplexBump_fderiv_bdd
  -- Pick `M : ℕ` with `2 / 4^M < r₀` and `n : ℕ` (`n ≥ 1`) with `16 * D^2 / n < ε`!
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 2 / (4 : ℝ) ^ M < r₀ := by
    have ht : Tendsto (fun k : ℕ => (2 : ℝ) / (4 : ℝ) ^ k) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => ((1 / 4 : ℝ)) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa [div_eq_mul_inv, inv_pow] using (tendsto_const_nhds (x := (2 : ℝ))).mul h1
    exact (ht.eventually (eventually_lt_nhds hr₀)).exists
  obtain ⟨n, hn_pos, hn⟩ : ∃ n : ℕ, 0 < n ∧ (16 * D ^ 2) / (n : ℝ) < ε := by
    obtain ⟨m, hm⟩ := exists_nat_gt ((16 * D ^ 2) / ε)
    refine ⟨m + 1, Nat.succ_pos m, ?_⟩
    have hm1 : (16 * D ^ 2) / ε < ((m + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hpos]
    have := (div_lt_iff₀ hε).mp hm1
    linarith
  let b_k (k : ℕ) (z : ℂ) : ℝ := unitComplexBump ((4 : ℝ) ^ k • z)
  let η (z : ℂ) : ℝ := 1 - (1 / (n : ℝ)) * ∑ k ∈ Finset.Ico M (M + n), b_k k z
  have hbk_sm (k : ℕ) : ContDiff ℝ ∞ (b_k k) :=
    unitComplexBump_contDiff.comp (contDiff_id.const_smul ((4 : ℝ) ^ k))
  have hη_sm : ContDiff ℝ ∞ η :=
    contDiff_const.sub (contDiff_const.mul (ContDiff.sum fun k _ => hbk_sm k))
  have hcard : (Finset.Ico M (M + n)).card = n := by simp
  have hη_bounds (z : ℂ) : 0 ≤ η z ∧ η z ≤ 1 := by
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.Ico M (M + n), b_k k z :=
      Finset.sum_nonneg fun k _ => unitComplexBump.nonneg
    have hsum_le : ∑ k ∈ Finset.Ico M (M + n), b_k k z ≤ (n : ℝ) := by
      calc ∑ k ∈ Finset.Ico M (M + n), b_k k z
          ≤ ∑ _k ∈ Finset.Ico M (M + n), (1 : ℝ) := Finset.sum_le_sum fun k _ => unitComplexBump.le_one
        _ = (n : ℝ) := by simp [hcard]
    have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    dsimp only [η]
    constructor
    · have : (1 / (n : ℝ)) * ∑ k ∈ Finset.Ico M (M + n), b_k k z ≤ 1 := by
        rw [one_div, inv_mul_le_iff₀ hn_pos']; linarith
      linarith
    · have : 0 ≤ (1 / (n : ℝ)) * ∑ k ∈ Finset.Ico M (M + n), b_k k z := by positivity
      linarith
  let δ : ℝ := 1 / (4 : ℝ) ^ (M + n)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt : δ < r₀ := by
    have hpow : (4 : ℝ) ^ M ≤ (4 : ℝ) ^ (M + n) := pow_le_pow_right₀ (by norm_num) (Nat.le_add_right M n)
    have h1 : 1 / (4 : ℝ) ^ (M + n) ≤ 1 / (4 : ℝ) ^ M := one_div_le_one_div_of_le (by positivity) hpow
    have h2 : 1 / (4 : ℝ) ^ M < 2 / (4 : ℝ) ^ M := by
      rw [div_lt_div_iff_of_pos_right (by positivity)]; norm_num
    exact (h1.trans_lt h2).trans hM
  have hη_zero (z : ℂ) (hz : z ∈ ball (0 : ℂ) δ) : η z = 0 := by
    have hzn : ‖z‖ < 1 / (4 : ℝ) ^ (M + n) := mem_ball_zero_iff.mp hz
    have h1 (k : ℕ) (hk : k ∈ Finset.Ico M (M + n)) : b_k k z = 1 := by
      apply unitComplexBump.one_of_mem_closedBall
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hpow : (4 : ℝ) ^ k ≤ (4 : ℝ) ^ (M + n) :=
        pow_le_pow_right₀ (by norm_num) (Finset.mem_Ico.mp hk).2.le
      have hmul : (4 : ℝ) ^ k * ‖z‖ ≤ (4 : ℝ) ^ (M + n) * ‖z‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg z)
      have hlt : (4 : ℝ) ^ (M + n) * ‖z‖ < 1 := by
        have := (lt_div_iff₀ (show (0 : ℝ) < (4 : ℝ) ^ (M + n) by positivity)).mp hzn
        linarith
      exact (hmul.trans_lt hlt).le
    dsimp only [η]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, hcard, nsmul_eq_mul, mul_one,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hn_pos.ne'), sub_self]
  have hη_one (z : ℂ) (hz : r₀ ≤ ‖z‖) : η z = 1 := by
    have h0 (k : ℕ) (hk : k ∈ Finset.Ico M (M + n)) : b_k k z = 0 := by
      apply unitComplexBump.zero_of_le_dist
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      change (2 : ℝ) ≤ (4 : ℝ) ^ k * ‖z‖
      have hpow : (4 : ℝ) ^ M ≤ (4 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num) (Finset.mem_Ico.mp hk).1
      have h2 : (2 : ℝ) < (4 : ℝ) ^ M * r₀ := by
        have := (div_lt_iff₀ (show (0 : ℝ) < (4 : ℝ) ^ M by positivity)).mp hM
        linarith
      have h3 : (4 : ℝ) ^ M * r₀ ≤ (4 : ℝ) ^ k * ‖z‖ :=
        mul_le_mul hpow hz hr₀.le (by positivity)
      linarith
    dsimp only [η]
    rw [Finset.sum_congr rfl h0, Finset.sum_const_zero, mul_zero, sub_zero]
  -- Exact derivative of `b_k` and pairwise-disjoint annular support!
  have hfd_bk (k : ℕ) (z : ℂ) :
      fderiv ℝ (b_k k) z = (4 : ℝ) ^ k • fderiv ℝ (unitComplexBump : ℂ → ℝ) ((4 : ℝ) ^ k • z) := by
    have hsm : HasFDerivAt (fun w : ℂ => (4 : ℝ) ^ k • w)
        ((4 : ℝ) ^ k • ContinuousLinearMap.id ℝ ℂ) z :=
      (hasFDerivAt_id z).const_smul ((4 : ℝ) ^ k)
    have hcomp : HasFDerivAt (b_k k)
        ((fderiv ℝ (unitComplexBump : ℂ → ℝ) ((4 : ℝ) ^ k • z)).comp
          ((4 : ℝ) ^ k • ContinuousLinearMap.id ℝ ℂ)) z :=
      (unitComplexBump_contDiff.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp z hsm
    exact hcomp.fderiv.trans (by ext v; simp)
  have hfd_bk_zero_of_le (k : ℕ) (z : ℂ) (hz : ‖z‖ < 1 / (4 : ℝ) ^ k) : fderiv ℝ (b_k k) z = 0 := by
    have hev : b_k k =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
      apply unitComplexBump.one_of_mem_closedBall
      rw [mem_closedBall_zero_iff]
      change ‖(4 : ℝ) ^ k • w‖ ≤ (1 : ℝ)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have h1 := (lt_div_iff₀ (show (0 : ℝ) < (4 : ℝ) ^ k by positivity)).mp (mem_ball_zero_iff.mp hw)
      linarith
    rw [hev.fderiv_eq, fderiv_const_apply]
  have hfd_bk_zero_of_ge (k : ℕ) (z : ℂ) (hz : 2 / (4 : ℝ) ^ k < ‖z‖) : fderiv ℝ (b_k k) z = 0 := by
    have hev : b_k k =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
      apply unitComplexBump.zero_of_le_dist
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      change (2 : ℝ) ≤ (4 : ℝ) ^ k * ‖w‖
      have h1 := (div_lt_iff₀ (show (0 : ℝ) < (4 : ℝ) ^ k by positivity)).mp hw
      linarith
    rw [hev.fderiv_eq, fderiv_const_apply]
  have hfd_bk_disj (k₁ k₂ : ℕ) (hne : k₁ ≠ k₂) (z : ℂ)
      (h1 : fderiv ℝ (b_k k₁) z ≠ 0) : fderiv ℝ (b_k k₂) z = 0 := by
    have hlo1 : 1 / (4 : ℝ) ^ k₁ ≤ ‖z‖ := le_of_not_gt fun h => h1 (hfd_bk_zero_of_le k₁ z h)
    have hhi1 : ‖z‖ ≤ 2 / (4 : ℝ) ^ k₁ := le_of_not_gt fun h => h1 (hfd_bk_zero_of_ge k₁ z h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply hfd_bk_zero_of_ge
      have hpow : (4 : ℝ) ^ (k₁ + 1) ≤ (4 : ℝ) ^ k₂ := pow_le_pow_right₀ (by norm_num) hlt
      rw [pow_succ] at hpow
      have h2 : 2 / (4 : ℝ) ^ k₂ < 1 / (4 : ℝ) ^ k₁ := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) k₁]
      exact h2.trans_le hlo1
    · apply hfd_bk_zero_of_le
      have hpow : (4 : ℝ) ^ (k₂ + 1) ≤ (4 : ℝ) ^ k₁ := pow_le_pow_right₀ (by norm_num) hgt
      rw [pow_succ] at hpow
      have h2 : 2 / (4 : ℝ) ^ k₁ < 1 / (4 : ℝ) ^ k₂ := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) k₂]
      exact hhi1.trans_lt h2
  have hfd_η (z : ℂ) :
      fderiv ℝ η z = -(1 / (n : ℝ)) • ∑ k ∈ Finset.Ico M (M + n), fderiv ℝ (b_k k) z := by
    have hsum : HasFDerivAt (fun w => ∑ k ∈ Finset.Ico M (M + n), b_k k w)
        (∑ k ∈ Finset.Ico M (M + n), fderiv ℝ (b_k k) z) z :=
      HasFDerivAt.fun_sum fun k _ => ((hbk_sm k).differentiable (by simp) z).hasFDerivAt
    have htot := (hasFDerivAt_const (1 : ℝ) z).sub (hsum.const_mul (1 / (n : ℝ)))
    have hEq : η = (fun _ : ℂ => (1 : ℝ)) -
        fun w : ℂ => (1 / (n : ℝ)) * ∑ k ∈ Finset.Ico M (M + n), b_k k w := rfl
    rw [hEq, htot.fderiv]
    ext v; simp
  have hnorm_sq_η (z : ℂ) :
      ‖fderiv ℝ η z‖ ^ 2 = (1 / (n : ℝ) ^ 2) * ∑ k ∈ Finset.Ico M (M + n), ‖fderiv ℝ (b_k k) z‖ ^ 2 := by
    rw [hfd_η, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), mul_pow,
      one_div, inv_pow, ← one_div]
    congr 1
    by_cases hex : ∃ k ∈ Finset.Ico M (M + n), fderiv ℝ (b_k k) z ≠ 0
    · obtain ⟨k₀, hk₀, hne₀⟩ := hex
      have hsum1 : ∑ k ∈ Finset.Ico M (M + n), fderiv ℝ (b_k k) z = fderiv ℝ (b_k k₀) z :=
        Finset.sum_eq_single k₀ (fun k _ hne => hfd_bk_disj k₀ k hne.symm z hne₀) (fun h => (h hk₀).elim)
      have hsum2 : ∑ k ∈ Finset.Ico M (M + n), ‖fderiv ℝ (b_k k) z‖ ^ 2 = ‖fderiv ℝ (b_k k₀) z‖ ^ 2 :=
        Finset.sum_eq_single k₀ (fun k _ hne => by rw [hfd_bk_disj k₀ k hne.symm z hne₀, norm_zero, zero_pow two_ne_zero])
          (fun h => (h hk₀).elim)
      rw [hsum1, hsum2]
    · push Not at hex
      have h1 : ∑ k ∈ Finset.Ico M (M + n), fderiv ℝ (b_k k) z = 0 :=
        Finset.sum_eq_zero fun k hk => hex k hk
      have h2 : ∑ k ∈ Finset.Ico M (M + n), ‖fderiv ℝ (b_k k) z‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [hex k hk, norm_zero, zero_pow two_ne_zero]
      rw [h1, h2, norm_zero, zero_pow two_ne_zero]
  -- Bound each `∫ ‖fderiv ℝ (b_k k) z‖ ^ 2 ≤ 16 * D ^ 2`!
  have hbk_int (k : ℕ) :
      Integrable (fun z : ℂ => ‖fderiv ℝ (b_k k) z‖ ^ 2) ∧
      (∫ z : ℂ, ‖fderiv ℝ (b_k k) z‖ ^ 2) ≤ 16 * D ^ 2 := by
    have hcont : Continuous (fun z : ℂ => ‖fderiv ℝ (b_k k) z‖ ^ 2) :=
      (((hbk_sm k).continuous_fderiv (by simp)).norm).pow 2
    have hsupp : HasCompactSupport (fun z : ℂ => ‖fderiv ℝ (b_k k) z‖ ^ 2) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (2 / (4 : ℝ) ^ k)) ?_
      intro z hz
      rw [Function.mem_support] at hz
      by_contra hnot
      rw [mem_closedBall_zero_iff, not_le] at hnot
      exact hz (by rw [hfd_bk_zero_of_ge k z hnot, norm_zero, zero_pow two_ne_zero])
    have hint : Integrable (fun z : ℂ => ‖fderiv ℝ (b_k k) z‖ ^ 2) :=
      hcont.integrable_of_hasCompactSupport hsupp
    refine ⟨hint, ?_⟩
    have hsub_zero : ∀ z ∉ closedBall (0 : ℂ) (2 / (4 : ℝ) ^ k), ‖fderiv ℝ (b_k k) z‖ ^ 2 = 0 := fun z hz => by
      rw [mem_closedBall_zero_iff, not_le] at hz
      rw [hfd_bk_zero_of_ge k z hz, norm_zero, zero_pow two_ne_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsub_zero]
    have hpt : ∀ z ∈ closedBall (0 : ℂ) (2 / (4 : ℝ) ^ k),
        ‖fderiv ℝ (b_k k) z‖ ^ 2 ≤ ((4 : ℝ) ^ k * D) ^ 2 := fun z _ => by
      rw [hfd_bk k z, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (hD _) (by positivity)) 2
    have hle := setIntegral_mono_on hint.integrableOn
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)) measurableSet_closedBall hpt
    rw [setIntegral_const, smul_eq_mul] at hle
    have hvol : volume.real (closedBall (0 : ℂ) (2 / (4 : ℝ) ^ k)) ≤
        4 * (2 / (4 : ℝ) ^ k) ^ 2 := volume_real_closedBall_complex_le 0 (by positivity)
    have hmul_v := mul_le_mul_of_nonneg_right hvol (sq_nonneg ((4 : ℝ) ^ k * D))
    have hring : 4 * (2 / (4 : ℝ) ^ k) ^ 2 * ((4 : ℝ) ^ k * D) ^ 2 = 16 * D ^ 2 := by
      have hne : (4 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [hne]; ring
    linarith
  have hη_int : Integrable (fun z : ℂ => ‖fderiv ℝ η z‖ ^ 2) := by
    have hEq : (fun z : ℂ => ‖fderiv ℝ η z‖ ^ 2) =
        fun z => (1 / (n : ℝ) ^ 2) * ∑ k ∈ Finset.Ico M (M + n), ‖fderiv ℝ (b_k k) z‖ ^ 2 :=
      funext hnorm_sq_η
    rw [hEq]
    exact (integrable_finsetSum _ fun k _ => (hbk_int k).1).const_mul _
  have hη_bound : (∫ z : ℂ, ‖fderiv ℝ η z‖ ^ 2) < ε := by
    have hEq : (fun z : ℂ => ‖fderiv ℝ η z‖ ^ 2) =
        fun z => (1 / (n : ℝ) ^ 2) * ∑ k ∈ Finset.Ico M (M + n), ‖fderiv ℝ (b_k k) z‖ ^ 2 :=
      funext hnorm_sq_η
    rw [hEq, integral_const_mul, integral_finsetSum _ fun k _ => (hbk_int k).1]
    have hsum_le : ∑ k ∈ Finset.Ico M (M + n), (∫ z : ℂ, ‖fderiv ℝ (b_k k) z‖ ^ 2) ≤
        (n : ℝ) * (16 * D ^ 2) := by
      calc ∑ k ∈ Finset.Ico M (M + n), (∫ z : ℂ, ‖fderiv ℝ (b_k k) z‖ ^ 2)
          ≤ ∑ _k ∈ Finset.Ico M (M + n), (16 * D ^ 2) := Finset.sum_le_sum fun k _ => (hbk_int k).2
        _ = (n : ℝ) * (16 * D ^ 2) := by simp [hcard]
    have hmul := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 by positivity)
    have hsimp : (1 / (n : ℝ) ^ 2) * ((n : ℝ) * (16 * D ^ 2)) = (16 * D ^ 2) / (n : ℝ) := by
      have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      field_simp [hne]
    linarith
  exact ⟨η, δ, hδ_pos, hδ_lt, hη_sm, hη_bounds, hη_zero, hη_one, hη_int, hη_bound⟩

/-! ### Part 2: Zero-Capacity Punctured Stability on Planar Open Domains `U ⊆ ℂ` -/

/-- **Planar Zero-Capacity Punctured Stability**:
if a planar Dirichlet-potential quadratic form `∫ (|∇ ψ|² - Q ψ²)` is nonnegative on all smooth
compactly supported functions `ψ` supported in `U \ {z₀}`, then it is nonnegative on all smooth
compactly supported functions `φ` supported in `U`. -/
theorem zero_capacity_punctured_stability_plane {U : Set ℂ} (hU : IsOpen U) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    {Q : ℂ → ℝ} (hQ : ContinuousOn Q U)
    (hstab : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U \ {z₀} →
      0 ≤ ∫ z : ℂ, (fderiv ℝ ψ z 1) ^ 2 + (fderiv ℝ ψ z I) ^ 2 - Q z * (ψ z) ^ 2)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_c : HasCompactSupport φ) (hφ_u : tsupport φ ⊆ U) :
    0 ≤ ∫ z : ℂ, (fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z I) ^ 2 - Q z * (φ z) ^ 2 := by
  -- Prove `-ε ≤ I(φ)` for every `ε > 0`!
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz₀)
  -- Uniform bounds `M_φ, M_∇, M_Q` on `closedBall z₀ (R₀ / 2) ⊆ U`!
  let K₀ : Set ℂ := closedBall z₀ (R₀ / 2)
  have hK₀_comp : IsCompact K₀ := isCompact_closedBall z₀ (R₀ / 2)
  have hK₀_sub : K₀ ⊆ U := (closedBall_subset_ball (half_lt_self hR₀_pos)).trans hR₀_sub
  obtain ⟨Mφ, hMφ_pos, hMφ⟩ : ∃ M > 0, ∀ z ∈ K₀, |φ z| ≤ M := by
    obtain ⟨M, hM⟩ := hK₀_comp.exists_bound_of_continuousOn hφ.continuous.continuousOn
    refine ⟨max 1 M, by positivity, fun z hz => ?_⟩
    have h1 : |φ z| ≤ M := by simpa [Real.norm_eq_abs] using hM z hz
    exact h1.trans (le_max_right 1 M)
  obtain ⟨Mgrad, hMgrad_pos, hMgrad⟩ : ∃ M > 0, ∀ z ∈ K₀, (fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z I) ^ 2 ≤ M := by
    have hc : Continuous (fun z : ℂ => (fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z I) ^ 2) :=
      (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2).add
        (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2)
    obtain ⟨M, hM⟩ := hK₀_comp.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max 1 M, by positivity, fun z hz => ?_⟩
    have h1 : |(fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z I) ^ 2| ≤ M := by
      simpa [Real.norm_eq_abs] using hM z hz
    exact (le_abs_self _).trans (h1.trans (le_max_right 1 M))
  obtain ⟨MQ, hMQ_pos, hMQ⟩ : ∃ M > 0, ∀ z ∈ K₀, |Q z| ≤ M := by
    obtain ⟨M, hM⟩ := hK₀_comp.exists_bound_of_continuousOn (hQ.mono hK₀_sub)
    refine ⟨max 1 M, by positivity, fun z hz => ?_⟩
    have h1 : |Q z| ≤ M := by simpa [Real.norm_eq_abs] using hM z hz
    exact h1.trans (le_max_right 1 M)
  -- Pick `r₁ ∈ (0, R₀ / 2]` small enough that `4 * r₁² * (Mgrad + MQ * Mφ²) < ε / 2`!
  let C_ball : ℝ := Mgrad + MQ * Mφ ^ 2
  have hCb_pos : 0 < C_ball := by dsimp [C_ball]; positivity
  let r₁ : ℝ := min (R₀ / 2) (Real.sqrt (ε / (16 * C_ball)))
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hR₀_pos) (Real.sqrt_pos.mpr (by positivity))
  have hr₁_le : r₁ ≤ R₀ / 2 := min_le_left _ _
  have hr₁_vol : 4 * r₁ ^ 2 * C_ball < ε / 2 := by
    have hsq : r₁ ^ 2 ≤ ε / (16 * C_ball) := by
      have hle : r₁ ≤ Real.sqrt (ε / (16 * C_ball)) := min_le_right _ _
      have h1 := pow_le_pow_left₀ hr₁_pos.le hle 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq hCb_pos.le) (by norm_num : (0 : ℝ) ≤ 4)
    have hring : 4 * (ε / (16 * C_ball) * C_ball) = ε / 4 := by
      have hcb : C_ball ≠ 0 := hCb_pos.ne'
      field_simp [hcb]; ring
    linarith
  -- Get zero-capacity cutoff `η₀` with outer radius `r₁` and Dirichlet energy `< ε / (8 * Mφ^2)`!
  obtain ⟨η₀, δ, hδ_pos, _, hη₀_sm, hη₀_b, hη₀_zero, hη₀_one, hη₀_int, hη₀_ener⟩ :=
    exists_smooth_puncture_cutoff hr₁_pos (show 0 < ε / (8 * Mφ ^ 2) by positivity)
  let η : ℂ → ℝ := fun z => η₀ (z - z₀)
  let ψ : ℂ → ℝ := fun z => η z * φ z
  have hη_sm : ContDiff ℝ ∞ η := hη₀_sm.comp (contDiff_id.sub contDiff_const)
  have hψ_sm : ContDiff ℝ ∞ ψ := hη_sm.mul hφ
  have hψ_c : HasCompactSupport ψ := hφ_c.mul_left
  have hψ_u : tsupport ψ ⊆ U \ {z₀} := by
    intro z hz
    have hzU : z ∈ U := hφ_u (tsupport_mul_subset_right hz)
    refine ⟨hzU, fun hzeq => ?_⟩
    rw [mem_singleton_iff] at hzeq
    rw [hzeq] at hz
    have hev : ψ =ᶠ[𝓝 z₀] 0 := by
      filter_upwards [ball_mem_nhds z₀ hδ_pos] with w hw
      have hw' : w - z₀ ∈ ball (0 : ℂ) δ := by simpa [mem_ball, dist_eq_norm] using hw
      simp [ψ, η, hη₀_zero _ hw']
    exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hz
  have hstab_ψ := hstab ψ hψ_sm hψ_c hψ_u
  -- Integrability of both integrands (continuous with compact support in `U`)!
  have hint_of (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hfu : tsupport f ⊆ U) :
      Integrable (fun z : ℂ => (fderiv ℝ f z 1) ^ 2 + (fderiv ℝ f z I) ^ 2 - Q z * (f z) ^ 2) := by
    have hg1 : Integrable (fun z : ℂ => (fderiv ℝ f z 1) ^ 2) :=
      (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hfc fun z hz => by
          change (fderiv ℝ f z 1) ^ 2 = 0
          rw [fderiv_of_notMem_tsupport ℝ hz]; simp)
    have hgI : Integrable (fun z : ℂ => (fderiv ℝ f z I) ^ 2) :=
      (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hfc fun z hz => by
          change (fderiv ℝ f z I) ^ 2 = 0
          rw [fderiv_of_notMem_tsupport ℝ hz]; simp)
    have hpot : Integrable (fun z : ℂ => Q z * (f z) ^ 2) := by
      have hcont_on : ContinuousOn (fun z : ℂ => Q z * (f z) ^ 2) (tsupport f) :=
        (hQ.mono hfu).mul (hf.continuous.pow 2).continuousOn
      have hsupp : Function.support (fun z : ℂ => Q z * (f z) ^ 2) ⊆ tsupport f := by
        intro z hz; by_contra hnot
        have : f z = 0 := image_eq_zero_of_notMem_tsupport hnot
        exact hz (by simp [this])
      exact hcont_on.integrableOn_compact hfc |>.integrable_of_forall_notMem_eq_zero fun z hz =>
        by_contra fun hne => hz (hsupp hne)
    exact (hg1.add hgI).sub hpot
  have hint_φ := hint_of φ hφ hφ_c hφ_u
  have hint_ψ := hint_of ψ hψ_sm hψ_c (hψ_u.trans Set.sdiff_subset)
  -- Pointwise comparison between integrand of `ψ` and integrand of `φ`!
  have hdiff_eq :
      (∫ z : ℂ, ((fderiv ℝ ψ z 1) ^ 2 + (fderiv ℝ ψ z I) ^ 2 - Q z * (ψ z) ^ 2)) -
      (∫ z : ℂ, ((fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z I) ^ 2 - Q z * (φ z) ^ 2)) =
      ∫ z : ℂ, (((fderiv ℝ ψ z 1) ^ 2 + (fderiv ℝ ψ z I) ^ 2 - Q z * (ψ z) ^ 2) -
        ((fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z I) ^ 2 - Q z * (φ z) ^ 2)) :=
    (integral_sub hint_ψ hint_φ).symm
  -- Outside `closedBall z₀ r₁`, `ψ =ᶠ[𝓝 z] φ`, so the difference vanishes!
  have hdiff_zero_out : ∀ z ∉ closedBall z₀ r₁,
      (((fderiv ℝ ψ z 1) ^ 2 + (fderiv ℝ ψ z I) ^ 2 - Q z * (ψ z) ^ 2) -
       ((fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z I) ^ 2 - Q z * (φ z) ^ 2)) = 0 := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm, not_le] at hz
    have hev : ψ =ᶠ[𝓝 z] φ := by
      filter_upwards [(isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hz] with w hw
      have hw' : r₁ ≤ ‖w - z₀‖ := le_of_lt hw
      change η₀ (w - z₀) * φ w = φ w
      rw [hη₀_one _ hw', one_mul]
    rw [hev.fderiv_eq, hev.self_of_nhds, sub_self]
  -- On `closedBall z₀ r₁`, bound the difference by `C_ball + 4 * Mφ^2 * ‖fderiv ℝ η₀ (z - z₀)‖^2`!
  have hdiff_le_in : ∀ z ∈ closedBall z₀ r₁,
      (((fderiv ℝ ψ z 1) ^ 2 + (fderiv ℝ ψ z I) ^ 2 - Q z * (ψ z) ^ 2) -
       ((fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z I) ^ 2 - Q z * (φ z) ^ 2)) ≤
      C_ball + 4 * Mφ ^ 2 * ‖fderiv ℝ η₀ (z - z₀)‖ ^ 2 := by
    intro z hz
    have hzK₀ : z ∈ K₀ := closedBall_subset_closedBall hr₁_le hz
    have hηb := hη₀_b (z - z₀)
    have hfd_η : fderiv ℝ η z = fderiv ℝ η₀ (z - z₀) := by
      have h1 := ((hη₀_sm.differentiable (by simp) (z - z₀)).hasFDerivAt).comp z
        ((hasFDerivAt_id z).sub_const z₀)
      simpa [η, Function.comp_def] using h1.fderiv
    have hfd_ψ (v : ℂ) : fderiv ℝ ψ z v = η z * fderiv ℝ φ z v + φ z * fderiv ℝ η z v := by
      have h1 := ((hη_sm.differentiable (by simp) z).hasFDerivAt).mul
        ((hφ.differentiable (by simp) z).hasFDerivAt)
      have h2 := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) h1.fderiv
      change (fderiv ℝ (fun w => η w * φ w) z) v = _
      simpa [Pi.mul_def, mul_comm, add_comm] using h2
    have hsq_v (v : ℂ) (hv : ‖v‖ = 1) :
        (fderiv ℝ ψ z v) ^ 2 ≤ 2 * (fderiv ℝ φ z v) ^ 2 + 2 * Mφ ^ 2 * ‖fderiv ℝ η₀ (z - z₀)‖ ^ 2 := by
      rw [hfd_ψ v]
      have h2ab : (η z * fderiv ℝ φ z v + φ z * fderiv ℝ η z v) ^ 2 ≤
          2 * (η z * fderiv ℝ φ z v) ^ 2 + 2 * (φ z * fderiv ℝ η z v) ^ 2 := by
        nlinarith [sq_nonneg (η z * fderiv ℝ φ z v - φ z * fderiv ℝ η z v)]
      have hηsq : (η z) ^ 2 ≤ 1 := by nlinarith [hηb.1, hηb.2]
      have ht1 : (η z * fderiv ℝ φ z v) ^ 2 ≤ (fderiv ℝ φ z v) ^ 2 := by
        rw [mul_pow]; nlinarith [sq_nonneg (fderiv ℝ φ z v)]
      have hφsq : (φ z) ^ 2 ≤ Mφ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hMφ z hzK₀) 2
      have hfdn : (fderiv ℝ η z v) ^ 2 ≤ ‖fderiv ℝ η₀ (z - z₀)‖ ^ 2 := by
        rw [hfd_η, ← sq_abs]
        have hle := ContinuousLinearMap.le_opNorm (fderiv ℝ η₀ (z - z₀)) v
        rw [hv, mul_one, Real.norm_eq_abs] at hle
        exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      have ht2 : (φ z * fderiv ℝ η z v) ^ 2 ≤ Mφ ^ 2 * ‖fderiv ℝ η₀ (z - z₀)‖ ^ 2 := by
        rw [mul_pow]; exact mul_le_mul hφsq hfdn (sq_nonneg _) (sq_nonneg _)
      linarith
    have hgrad_le : (fderiv ℝ ψ z 1) ^ 2 + (fderiv ℝ ψ z I) ^ 2 -
        ((fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z I) ^ 2) ≤
        Mgrad + 4 * Mφ ^ 2 * ‖fderiv ℝ η₀ (z - z₀)‖ ^ 2 := by
      have h1 := hsq_v 1 norm_one
      have hI := hsq_v I Complex.norm_I
      linarith [hMgrad z hzK₀]
    have hpot_le : -(Q z * (ψ z) ^ 2) + Q z * (φ z) ^ 2 ≤ MQ * Mφ ^ 2 := by
      have hfac : -(Q z * (ψ z) ^ 2) + Q z * (φ z) ^ 2 = Q z * (1 - (η z) ^ 2) * (φ z) ^ 2 := by
        dsimp only [ψ]; ring
      rw [hfac]
      have h1η : 0 ≤ 1 - (η z) ^ 2 ∧ 1 - (η z) ^ 2 ≤ 1 := ⟨by nlinarith [hηb.1, hηb.2], by nlinarith [sq_nonneg (η z)]⟩
      have hφsq : (φ z) ^ 2 ≤ Mφ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hMφ z hzK₀) 2
      have hQle : Q z ≤ MQ := (le_abs_self _).trans (hMQ z hzK₀)
      have hprod_nonneg : 0 ≤ (1 - (η z) ^ 2) * (φ z) ^ 2 := mul_nonneg h1η.1 (sq_nonneg _)
      have hprod_le : (1 - (η z) ^ 2) * (φ z) ^ 2 ≤ Mφ ^ 2 := by nlinarith [h1η.2, hφsq, sq_nonneg (φ z)]
      nlinarith [abs_le.mp (hMQ z hzK₀)]
    dsimp only [C_ball]; linarith
  -- Integrate the upper bound over `closedBall z₀ r₁`!
  have hint_shift : Integrable (fun z : ℂ => ‖fderiv ℝ η₀ (z - z₀)‖ ^ 2) :=
    hη₀_int.comp_sub_right z₀
  have hint_rhs : IntegrableOn (fun z : ℂ => C_ball + 4 * Mφ ^ 2 * ‖fderiv ℝ η₀ (z - z₀)‖ ^ 2)
      (closedBall z₀ r₁) :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).add
      ((hint_shift.const_mul (4 * Mφ ^ 2)).integrableOn)
  have hle_int :
      (∫ z : ℂ, ((fderiv ℝ ψ z 1) ^ 2 + (fderiv ℝ ψ z I) ^ 2 - Q z * (ψ z) ^ 2)) -
      (∫ z : ℂ, ((fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z I) ^ 2 - Q z * (φ z) ^ 2)) ≤
      ∫ z in closedBall z₀ r₁, (C_ball + 4 * Mφ ^ 2 * ‖fderiv ℝ η₀ (z - z₀)‖ ^ 2) := by
    rw [hdiff_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero hdiff_zero_out]
    exact setIntegral_mono_on (hint_ψ.sub hint_φ).integrableOn hint_rhs measurableSet_closedBall hdiff_le_in
  have hrhs_bound :
      (∫ z in closedBall z₀ r₁, (C_ball + 4 * Mφ ^ 2 * ‖fderiv ℝ η₀ (z - z₀)‖ ^ 2)) < ε := by
    rw [integral_add (integrableOn_const (hs := measure_closedBall_lt_top.ne))
      ((hint_shift.const_mul (4 * Mφ ^ 2)).integrableOn),
      setIntegral_const, smul_eq_mul, integral_const_mul]
    have hvol : volume.real (closedBall z₀ r₁) ≤ 4 * r₁ ^ 2 :=
      volume_real_closedBall_complex_le z₀ hr₁_pos.le
    have hmul_v := mul_le_mul_of_nonneg_right hvol hCb_pos.le
    have hpart2 : (∫ z in closedBall z₀ r₁, ‖fderiv ℝ η₀ (z - z₀)‖ ^ 2) ≤
        ∫ z : ℂ, ‖fderiv ℝ η₀ z‖ ^ 2 := by
      have h1 := setIntegral_le_integral (s := closedBall z₀ r₁) hint_shift (Eventually.of_forall fun _ => sq_nonneg _)
      exact h1.trans_eq (integral_sub_right_eq_self (fun z : ℂ => ‖fderiv ℝ η₀ z‖ ^ 2) z₀)
    have hpart2_lt : 4 * Mφ ^ 2 * (∫ z in closedBall z₀ r₁, ‖fderiv ℝ η₀ (z - z₀)‖ ^ 2) < ε / 2 := by
      have hmul := mul_lt_mul_of_pos_left (hpart2.trans_lt hη₀_ener) (show 0 < 4 * Mφ ^ 2 by positivity)
      have hring : 4 * Mφ ^ 2 * (ε / (8 * Mφ ^ 2)) = ε / 2 := by
        have hne : Mφ ^ 2 ≠ 0 := by positivity
        field_simp [hne]; ring
      linarith
    linarith
  linarith

/-! ### Part 3: Zero-Capacity Punctured Stability on Any Smooth Riemannian Surface `(M, g)` -/

private lemma normGradSqFun_mul_le {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ, ℂ) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) M) {χ φ : M → ℝ}
    (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ φ) (x : M) :
    normGradSqFun g (fun y => χ y * φ y) x ≤
      2 * (χ x) ^ 2 * normGradSqFun g φ x + 2 * (φ x) ^ 2 * normGradSqFun g χ x := by
  have hgrad_in (f : M → ℝ) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
      g.inner x (gradientFun g f x) v = mvfderiv (I := 𝓘(ℝ, ℂ)) f x v :=
    congrArg (fun α : Module.Dual ℝ (TangentSpace 𝓘(ℝ, ℂ) x) => α v)
      ((metricFlatEquiv g x).apply_symm_apply (mvfderiv (I := 𝓘(ℝ, ℂ)) f x).toLinearMap)
  have hgrad : gradientFun g (fun y => χ y * φ y) x =
      χ x • gradientFun g φ x + φ x • gradientFun g χ x := by
    apply (metricFlatEquiv g x).injective
    ext v
    rw [metricFlatEquiv_apply, metricFlatEquiv_apply, hgrad_in, map_add, map_smul, map_smul]
    change mvfderiv (I := 𝓘(ℝ, ℂ)) (fun y => χ y * φ y) x v =
      χ x * g.inner x (gradientFun g φ x) v + φ x * g.inner x (gradientFun g χ x) v
    rw [hgrad_in, hgrad_in]
    have hmul := ((hχ.mdifferentiable (by simp) x).hasMFDerivAt).mul ((hφ.mdifferentiable (by simp) x).hasMFDerivAt)
    have heq := congrArg (fun L : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℝ => L v) hmul.mfderiv
    exact heq
  let a : TangentSpace 𝓘(ℝ, ℂ) x := χ x • gradientFun g φ x
  let b : TangentSpace 𝓘(ℝ, ℂ) x := φ x • gradientFun g χ x
  have hnonneg : 0 ≤ g.inner x (a - b) (a - b) := by
    by_cases h0 : a - b = 0
    · rw [h0]; simp
    · exact (g.pos x (a - b) h0).le
  have hexp1 : g.inner x (a + b) (a + b) = g.inner x a a + 2 * g.inner x a b + g.inner x b b := by
    rw [map_add, map_add]
    change (g.inner x a a + g.inner x b a) + (g.inner x a b + g.inner x b b) = _
    rw [g.symm x b a]; ring
  have hexp2 : g.inner x (a - b) (a - b) = g.inner x a a - 2 * g.inner x a b + g.inner x b b := by
    rw [map_sub, map_sub]
    change (g.inner x a a - g.inner x b a) - (g.inner x a b - g.inner x b b) = _
    rw [g.symm x b a]; ring
  have ha : g.inner x a a = (χ x) ^ 2 * normGradSqFun g φ x := by
    change g.inner x (χ x • gradientFun g φ x) (χ x • gradientFun g φ x) =
      (χ x) ^ 2 * g.inner x (gradientFun g φ x) (gradientFun g φ x)
    rw [map_smul, map_smul]
    change χ x * (χ x * g.inner x (gradientFun g φ x) (gradientFun g φ x)) = _; ring
  have hb : g.inner x b b = (φ x) ^ 2 * normGradSqFun g χ x := by
    change g.inner x (φ x • gradientFun g χ x) (φ x • gradientFun g χ x) =
      (φ x) ^ 2 * g.inner x (gradientFun g χ x) (gradientFun g χ x)
    rw [map_smul, map_smul]
    change φ x * (φ x * g.inner x (gradientFun g χ x) (gradientFun g χ x)) = _; ring
  have hnorm : normGradSqFun g (fun y => χ y * φ y) x = g.inner x (a + b) (a + b) := by
    change g.inner x (gradientFun g (fun y => χ y * φ y) x)
      (gradientFun g (fun y => χ y * φ y) x) = g.inner x (a + b) (a + b)
    rw [hgrad]
  linarith

private lemma normGradSqFun_cont {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ, ℂ) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) M) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f) : Continuous (normGradSqFun g f) := by
  exact (normGradSqFun_contMDiff g hf).continuous

private lemma integrable_jacobi_integrand {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ, ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) M) {V f : M → ℝ} (hV : Continuous V)
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) :
    letI : MeasurableSpace M := borel M
    Integrable (fun x : M => normGradSqFun g f x - V x * (f x) ^ 2)
      (riemannianVolumeMeasure (I := 𝓘(ℝ, ℂ)) (M := M) g) := by
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, ℂ)
  have _ : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := 𝓘(ℝ, ℂ)) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ, ℂ)) (M := M) g
  have hcont : Continuous (fun x : M => normGradSqFun g f x - V x * (f x) ^ 2) :=
    (normGradSqFun_cont g hf).sub (hV.mul (hf.continuous.pow 2))
  have hsupp : HasCompactSupport (fun x : M => normGradSqFun g f x - V x * (f x) ^ 2) := by
    refine HasCompactSupport.intro hfc fun x hx => ?_
    have hgerm : f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hx
    have hmf : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) f x = 0 := by
      simpa only [mfderiv_const, ContinuousLinearMap.comp_zero] using
        hgerm.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℝ))
    rw [normGradSqFun_eq_zero_iff.mpr hmf, image_eq_zero_of_notMem_tsupport hx]
    simp
  exact hcont.integrable_of_hasCompactSupport hsupp

private lemma normGradSqFun_eq_of_eventuallyEq {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ, ℂ) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) M) {f₁ f₂ : M → ℝ} {x : M}
    (h : f₁ =ᶠ[𝓝 x] f₂) : normGradSqFun g f₁ x = normGradSqFun g f₂ x := by
  have hgrad_in (f : M → ℝ) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
      g.inner x (gradientFun g f x) v = mvfderiv (I := 𝓘(ℝ, ℂ)) f x v :=
    congrArg (fun α : Module.Dual ℝ (TangentSpace 𝓘(ℝ, ℂ) x) => α v)
      ((metricFlatEquiv g x).apply_symm_apply (mvfderiv (I := 𝓘(ℝ, ℂ)) f x).toLinearMap)
  have hgrad : gradientFun g f₁ x = gradientFun g f₂ x := by
    apply (metricFlatEquiv g x).injective
    ext v
    rw [metricFlatEquiv_apply, metricFlatEquiv_apply, hgrad_in, hgrad_in]
    exact congrArg (fun L : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℝ => L v)
      (h.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℝ)))
  change g.inner x (gradientFun g f₁ x) (gradientFun g f₁ x) =
    g.inner x (gradientFun g f₂ x) (gradientFun g f₂ x)
  rw [hgrad]

set_option maxHeartbeats 1200000 in
/-- **Single-Puncture Intrinsic Zero-Capacity Stability Avoiding an Arbitrary Set `B`**:
on any smooth Riemannian 2-manifold `(M, g)` with continuous potential `V : M → ℝ`, if
`0 ≤ intrinsicJacobiEnergy g V ψ` holds for all smooth compactly supported tests `ψ`
whose support avoids `insert p₀ B`, then it holds for all smooth compactly supported tests `φ`
whose support avoids `B`. -/
theorem zero_capacity_punctured_stability_manifold_avoiding {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) M) {V : M → ℝ} (hV : Continuous V)
    (B : Set M) (p₀ : M)
    (hstab : ∀ ψ : M → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ → HasCompactSupport ψ →
      Disjoint (tsupport ψ) (insert p₀ B) → 0 ≤ intrinsicJacobiEnergy g V ψ)
    {φ : M → ℝ} (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ φ) (hφ_c : HasCompactSupport φ)
    (hφ_disj : Disjoint (tsupport φ) B) :
    0 ≤ intrinsicJacobiEnergy g V φ := by
  classical
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let _ : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact ℂ M
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, ℂ)
  have _ : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := 𝓘(ℝ, ℂ)) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ, ℂ)) (M := M) g
  -- Build a smooth partial diffeomorphism `Φ : ℂ ⇀ M` centered at `Φ 0 = p₀`!
  let c : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) M ℂ ∞ :=
    DifferentialGeometry.PartialDiffeomorph.extChartAt 𝓘(ℝ, ℂ) ∞ p₀
  let T : Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ := {
    toFun := fun w => w + c p₀
    invFun := fun w => w - c p₀
    left_inv := fun w => add_sub_cancel_right w (c p₀)
    right_inv := fun w => sub_add_cancel w (c p₀)
    contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
    contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff }
  let Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ M ∞ := T.toPartialDiffeomorph.trans c.symm
  have hc_mem : p₀ ∈ c.source := mem_extChartAt_source p₀
  have hT0 : T 0 = c p₀ := zero_add _
  have hΦ_zero_mem : (0 : ℂ) ∈ Φ.source := by
    refine ⟨mem_univ _, ?_⟩
    change T 0 ∈ c.target
    rw [hT0]
    exact c.map_source' hc_mem
  have hΦ_zero : Φ 0 = p₀ := by
    change c.symm (T 0) = p₀
    rw [hT0]
    exact c.left_inv' hc_mem
  -- Pick `R > 0` so `ball (0 : ℂ) (3 * R) ⊆ Φ.source`, and build the extended planar metric `h`!
  obtain ⟨R3, hR3_pos, hR3_sub⟩ := Metric.mem_nhds_iff.mp (Φ.open_source.mem_nhds hΦ_zero_mem)
  let R : ℝ := R3 / 3
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hdomain : ball (0 : ℂ) (3 * R) ⊆ Φ.source := by
    simpa [R, mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)] using hR3_sub
  let b := pullbackMetricCoefficients g Φ
  have hsmoothB : ContDiffOn ℝ ∞ b (ball (0 : ℂ) (3 * R)) :=
    contDiffOn_pullback_metric_coefficients g isOpen_ball (Φ.contMDiffOn_toFun.mono hdomain)
  have hsymmB (z : ℂ) (_ : z ∈ ball (0 : ℂ) (3 * R)) (v w : ℂ) : b z v w = b z w v :=
    g.symm _ _ _
  have hposB (z : ℂ) (hz : z ∈ ball (0 : ℂ) (3 * R)) (v : ℂ) (hv : v ≠ 0) : 0 < b z v v := by
    have isLocal : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Φ : ℂ → M) z :=
      ⟨Φ, hdomain hz, fun _ _ => rfl⟩
    exact pullbackMetricCoefficients_pos g
      (isLocal.mfderivToContinuousLinearEquiv (by simp)).injective hv
  let extCoeff := radialMetricExtension b R
  have hext_smooth : ContDiff ℝ ∞ extCoeff := radialMetricExtension_smooth hR_pos hsmoothB
  obtain ⟨h, hcoeff⟩ := exists_planar_metric_of_coefficients extCoeff
    hext_smooth
    (radialMetricExtension_symmetric hR_pos hsymmB)
    (radialMetricExtension_positive hR_pos hposB)
  let U : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) R, isOpen_ball⟩
  have hwithin : (U : Set ℂ) ⊆ Φ.source :=
    (ball_subset_ball (by linarith : R ≤ 3 * R)).trans hdomain
  let W : TopologicalSpace.Opens M := ⟨Φ '' (U : Set ℂ), image_opens_isOpen Φ hwithin⟩
  let Ψ : U ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ W :=
    DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo Φ hwithin
  let _ : MeasurableSpace U := borel U
  let _ : BorelSpace U := ⟨rfl⟩
  let _ : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let _ : SigmaCompactSpace U := inferInstance
  let _ : MeasurableSpace W := borel W
  let _ : BorelSpace W := ⟨rfl⟩
  let _ : LocallyCompactSpace W := W.isOpen.locallyCompactSpace
  let _ : SigmaCompactSpace W := inferInstance
  have hsame_U (x : U) (v w : ℂ) :
      (partialChartMetric g Φ hwithin).inner x v w = h.inner (x : ℂ) v w := by
    rw [partialChartMetric_inner g Φ hwithin x v w]
    have hinner : ‖(x : ℂ)‖ ≤ R := (mem_ball_zero_iff.mp x.property).le
    exact ((hcoeff x v w).trans (congrArg (fun B => B v w)
      (radialMetricExtension_eq_on_inner b hR_pos hinner))).symm
  have hmetric_eq : partialChartMetric g Φ hwithin = h.restrictOpen U :=
    SmoothRiemannianMetric.ext_inner hsame_U
  -- Uniform ellipticity `lam_min > 0` and area density bound `M_area > 0` on `closedBall 0 (R / 2)`!
  let D_half : Set ℂ := closedBall (0 : ℂ) (R / 2)
  have hD_half_sub_U : D_half ⊆ (U : Set ℂ) :=
    closedBall_subset_ball (half_lt_self hR_pos)
  have hD_half_comp : IsCompact D_half := isCompact_closedBall 0 (R / 2)
  have hK_half_comp : IsCompact (Φ '' D_half) :=
    hD_half_comp.image_of_continuousOn
      (Φ.contMDiffOn_toFun.continuousOn.mono (hD_half_sub_U.trans hwithin))
  obtain ⟨lam_min, hlam_pos, hlam_le⟩ :
      ∃ lam > 0, ∀ z ∈ D_half, ∀ v : ℂ, lam * ‖v‖ ^ 2 ≤ h.inner z v v := by
    have hprod_comp : IsCompact (D_half ×ˢ Metric.sphere (0 : ℂ) 1) :=
      hD_half_comp.prod (isCompact_sphere (0 : ℂ) 1)
    have hprod_ne : (D_half ×ˢ Metric.sphere (0 : ℂ) 1).Nonempty :=
      ⟨(0, 1), by simp [D_half]; positivity, by simp⟩
    have hcont_inner : Continuous (fun p : ℂ × ℂ => h.inner p.1 p.2 p.2) := by
      have heq : (fun p : ℂ × ℂ => h.inner p.1 p.2 p.2) = fun p => extCoeff p.1 p.2 p.2 := by
        funext p; exact hcoeff p.1 p.2 p.2
      rw [heq]
      exact ((hext_smooth.continuous.comp continuous_fst).clm_apply continuous_snd).clm_apply
        continuous_snd
    obtain ⟨⟨z_m, v_m⟩, hzm_mem, hmin⟩ := hprod_comp.exists_isMinOn hprod_ne hcont_inner.continuousOn
    have hv_ne : v_m ≠ 0 := by
      intro h0
      have hv1 : ‖v_m‖ = 1 := mem_sphere_zero_iff_norm.mp hzm_mem.2
      rw [h0, norm_zero] at hv1
      norm_num at hv1
    refine ⟨h.inner z_m v_m v_m, h.pos z_m v_m hv_ne, fun z hz v => ?_⟩
    by_cases hv0 : v = 0
    · have hnorm0 : ‖v‖ = 0 := by rw [hv0, norm_zero]
      rw [hnorm0, zero_pow two_ne_zero, mul_zero]
      let vt : TangentSpace 𝓘(ℝ, ℂ) z := v
      have hv' : vt = (0 : TangentSpace 𝓘(ℝ, ℂ) z) := by change v = 0; exact hv0
      change 0 ≤ h.inner z vt vt
      rw [hv', map_zero]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let u : ℂ := ‖v‖⁻¹ • v
      have hu_mem : u ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn),
          inv_mul_cancel₀ hvn.ne']
      have hmin_u : h.inner z_m v_m v_m ≤ h.inner z u u :=
        hmin (show (z, u) ∈ D_half ×ˢ Metric.sphere (0 : ℂ) 1 from ⟨hz, hu_mem⟩)
      have hscale : h.inner z v v = ‖v‖ ^ 2 * h.inner z u u := by
        let vt : TangentSpace 𝓘(ℝ, ℂ) z := v
        let ut : TangentSpace 𝓘(ℝ, ℂ) z := u
        have hv_eq : vt = ‖v‖ • ut := by
          change v = ‖v‖ • (‖v‖⁻¹ • v)
          rw [smul_smul, mul_inv_cancel₀ hvn.ne', one_smul]
        change h.inner z vt vt = ‖v‖ ^ 2 * h.inner z ut ut
        rw [hv_eq, map_smul]
        change ‖v‖ * h.inner z (‖v‖ • ut) ut = ‖v‖ ^ 2 * h.inner z ut ut
        rw [map_smul]
        change ‖v‖ * (‖v‖ * h.inner z ut ut) = ‖v‖ ^ 2 * h.inner z ut ut
        ring
      rw [hscale]
      nlinarith [sq_nonneg ‖v‖]
  have hcont_area : Continuous (fun z : ℂ => metricCartesianAreaDensity (planarMetricCoefficients h) z) := by
    simp_rw [← planar_riemannian_volume_density]
    exact (riemannianVolumeDensity_contMDiff (euclideanMetric (E := ℂ)) h).continuous
  obtain ⟨M_area, hM_area_pos, hM_area⟩ :
      ∃ M > 0, ∀ z ∈ D_half, metricCartesianAreaDensity (planarMetricCoefficients h) z ≤ M := by
    obtain ⟨M, hM⟩ := hD_half_comp.exists_bound_of_continuousOn hcont_area.continuousOn
    refine ⟨max 1 M, by positivity, fun z hz => ?_⟩
    have h1 : |metricCartesianAreaDensity (planarMetricCoefficients h) z| ≤ M := by
      simpa [Real.norm_eq_abs] using hM z hz
    exact (le_abs_self _).trans (h1.trans (le_max_right 1 M))
  -- Uniform bounds on `φ`, `normGradSqFun g φ`, and `|V|` on the compact set `Φ '' D_half`!
  obtain ⟨Mφ, hMφ_pos, hMφ⟩ : ∃ M > 0, ∀ x ∈ Φ '' D_half, |φ x| ≤ M := by
    obtain ⟨M, hM⟩ := hK_half_comp.exists_bound_of_continuousOn hφ.continuous.continuousOn
    refine ⟨max 1 M, by positivity, fun x hx => ?_⟩
    have h1 : |φ x| ≤ M := by simpa [Real.norm_eq_abs] using hM x hx
    exact h1.trans (le_max_right 1 M)
  obtain ⟨Mgrad, hMgrad_pos, hMgrad⟩ : ∃ M > 0, ∀ x ∈ Φ '' D_half, normGradSqFun g φ x ≤ M := by
    obtain ⟨M, hM⟩ := hK_half_comp.exists_bound_of_continuousOn (normGradSqFun_cont g hφ).continuousOn
    refine ⟨max 1 M, by positivity, fun x hx => ?_⟩
    have h1 : |normGradSqFun g φ x| ≤ M := by simpa [Real.norm_eq_abs] using hM x hx
    exact (le_abs_self _).trans (h1.trans (le_max_right 1 M))
  obtain ⟨MV, hMV_pos, hMV⟩ : ∃ M > 0, ∀ x ∈ Φ '' D_half, |V x| ≤ M := by
    obtain ⟨M, hM⟩ := hK_half_comp.exists_bound_of_continuousOn hV.continuousOn
    refine ⟨max 1 M, by positivity, fun x hx => ?_⟩
    have h1 : |V x| ≤ M := by simpa [Real.norm_eq_abs] using hM x hx
    exact h1.trans (le_max_right 1 M)
  -- Show `-ε ≤ intrinsicJacobiEnergy g V φ` for every `ε > 0`!
  apply le_of_forall_pos_le_add
  intro ε hε
  let C_ball : ℝ := Mgrad + MV * Mφ ^ 2
  have hCb_pos : 0 < C_ball := by dsimp [C_ball]; positivity
  let r₁ : ℝ := min (R / 2) (Real.sqrt (ε / (16 * M_area * C_ball)))
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hR_pos) (Real.sqrt_pos.mpr (by positivity))
  have hr₁_le : r₁ ≤ R / 2 := min_le_left _ _
  have hr₁_vol : 4 * r₁ ^ 2 * (M_area * C_ball) < ε / 2 := by
    have hsq : r₁ ^ 2 ≤ ε / (16 * M_area * C_ball) := by
      have hle : r₁ ≤ Real.sqrt (ε / (16 * M_area * C_ball)) := min_le_right _ _
      have h1 := pow_le_pow_left₀ hr₁_pos.le hle 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hsq (show 0 ≤ M_area * C_ball by positivity)) (by norm_num : (0 : ℝ) ≤ 4)
    have hring : 4 * (ε / (16 * M_area * C_ball) * (M_area * C_ball)) = ε / 4 := by
      have hma : M_area ≠ 0 := hM_area_pos.ne'
      have hcb : C_ball ≠ 0 := hCb_pos.ne'
      field_simp [hma, hcb]; ring
    linarith
  -- Construct the 2D zero-capacity cutoff `η₀ : ℂ → ℝ` with outer radius `r₁`!
  let C_grad : ℝ := 2 * M_area * Mφ ^ 2 * lam_min⁻¹
  have hCgrad_pos : 0 < C_grad := by dsimp [C_grad]; positivity
  obtain ⟨η₀, δ, hδ_pos, hδ_lt, hη₀_sm, hη₀_b, hη₀_zero, hη₀_one, hη₀_int, hη₀_ener⟩ :=
    exists_smooth_puncture_cutoff hr₁_pos (show 0 < ε / (4 * C_grad) by positivity)
  have hD_r₁_sub_half : closedBall (0 : ℂ) r₁ ⊆ D_half := closedBall_subset_closedBall hr₁_le
  have hD_r₁_sub_U : closedBall (0 : ℂ) r₁ ⊆ (U : Set ℂ) := hD_r₁_sub_half.trans hD_half_sub_U
  let K_r₁ : Set M := Φ '' closedBall (0 : ℂ) r₁
  have hK_r₁_comp : IsCompact K_r₁ :=
    (isCompact_closedBall (0 : ℂ) r₁).image_of_continuousOn
      (Φ.contMDiffOn_toFun.continuousOn.mono (hD_r₁_sub_U.trans hwithin))
  have hK_r₁_closed : IsClosed K_r₁ := hK_r₁_comp.isClosed
  have hK_r₁_meas : MeasurableSet K_r₁ := hK_r₁_closed.measurableSet
  have hK_r₁_sub_half : K_r₁ ⊆ Φ '' D_half := image_mono hD_r₁_sub_half
  have hK_r₁_sub_W : K_r₁ ⊆ (W : Set M) := image_mono hD_r₁_sub_U
  -- Push `η₀` to a global smooth cutoff `χ : M → ℝ` equal to `1` outside `K_r₁`!
  let χ : M → ℝ := fun x => if x ∈ (W : Set M) then η₀ (Φ.symm x) else 1
  have hχ_on_W (x : M) (hx : x ∈ (W : Set M)) : χ x = η₀ (Φ.symm x) := by
    dsimp only [χ]; split_ifs; rfl
  have hχ_outside (x : M) (hx : x ∉ K_r₁) : χ x = 1 := by
    dsimp only [χ]
    split_ifs with hxW
    · obtain ⟨z, hzU, rfl⟩ := hxW
      have hleft : Φ.symm (Φ z) = z := Φ.left_inv' (hwithin hzU)
      rw [hleft]
      have hz_out : r₁ < ‖z‖ := by
        by_contra hle
        rw [not_lt] at hle
        exact hx ⟨z, mem_closedBall_zero_iff.mpr hle, rfl⟩
      exact hη₀_one z hz_out.le
    · rfl
  have hχ_bounds (x : M) : 0 ≤ χ x ∧ χ x ≤ 1 := by
    dsimp only [χ]
    split_ifs
    · exact hη₀_b _
    · exact ⟨zero_le_one, le_refl 1⟩
  have hχ_sm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ := by
    intro x
    by_cases hxW : x ∈ (W : Set M)
    · have hW_sub_tgt : (W : Set M) ⊆ Φ.target := by
        rintro _ ⟨z, hzU, rfl⟩; exact Φ.map_source' (hwithin hzU)
      have hev : χ =ᶠ[𝓝 x] fun y => η₀ (Φ.symm y) := by
        filter_upwards [W.isOpen.mem_nhds hxW] with y hy
        exact hχ_on_W y hy
      exact ((hη₀_sm.contMDiff.contMDiffAt).comp x
        (Φ.symm.contMDiffOn_toFun.contMDiffAt (Φ.open_target.mem_nhds (hW_sub_tgt hxW)))).congr_of_eventuallyEq hev
    · have hx_out : x ∈ K_r₁ᶜ := fun h => hxW (hK_r₁_sub_W h)
      have hev : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [hK_r₁_closed.isOpen_compl.mem_nhds hx_out] with y hy
        exact hχ_outside y hy
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  -- Define `ψ := χ * φ`, check it avoids `insert p₀ B`, and invoke `hstab`!
  let ψ : M → ℝ := fun x => χ x * φ x
  have hψ_sm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ := hχ_sm.mul hφ
  have hψ_c : HasCompactSupport ψ := hφ_c.mul_left
  have hψ_disj : Disjoint (tsupport ψ) (insert p₀ B) := by
    rw [Set.disjoint_insert_right]
    refine ⟨?_, hφ_disj.mono_left tsupport_mul_subset_right⟩
    have hδ_sub_U : ball (0 : ℂ) δ ⊆ (U : Set ℂ) :=
      ball_subset_ball (hδ_lt.le.trans (hr₁_le.trans (half_lt_self hR_pos).le))
    let Vδ : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) δ, isOpen_ball⟩
    have hVδ_open : IsOpen (Φ '' (Vδ : Set ℂ)) :=
      image_opens_isOpen Φ (hδ_sub_U.trans hwithin)
    have hp₀_mem : p₀ ∈ Φ '' (Vδ : Set ℂ) :=
      ⟨0, mem_ball_self hδ_pos, hΦ_zero⟩
    have hev : ψ =ᶠ[𝓝 p₀] 0 := by
      filter_upwards [hVδ_open.mem_nhds hp₀_mem] with y hy
      obtain ⟨z, hzδ, rfl⟩ := hy
      have hyW : Φ z ∈ (W : Set M) := ⟨z, hδ_sub_U hzδ, rfl⟩
      have hleft : Φ.symm (Φ z) = z := Φ.left_inv' (hwithin (hδ_sub_U hzδ))
      change χ (Φ z) * φ (Φ z) = 0
      rw [hχ_on_W _ hyW, hleft, hη₀_zero z hzδ, zero_mul]
    exact notMem_tsupport_iff_eventuallyEq.mpr hev
  have hstab_ψ : 0 ≤ intrinsicJacobiEnergy g V ψ := hstab ψ hψ_sm hψ_c hψ_disj
  -- Compare `intrinsicJacobiEnergy g V ψ - intrinsicJacobiEnergy g V φ` on `K_r₁`!
  let μ_g : Measure M := riemannianVolumeMeasure (I := 𝓘(ℝ, ℂ)) (M := M) g
  have hint_ψ := integrable_jacobi_integrand g hV hψ_sm hψ_c
  have hint_φ := integrable_jacobi_integrand g hV hφ hφ_c
  have hdiff_eq :
      intrinsicJacobiEnergy g V ψ - intrinsicJacobiEnergy g V φ =
        ∫ x in K_r₁, ((normGradSqFun g ψ x - V x * (ψ x) ^ 2) -
          (normGradSqFun g φ x - V x * (φ x) ^ 2)) ∂μ_g := by
    unfold intrinsicJacobiEnergy
    rw [← integral_sub hint_ψ hint_φ]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hev : ψ =ᶠ[𝓝 x] φ := by
      filter_upwards [hK_r₁_closed.isOpen_compl.mem_nhds hx] with y hy
      simp [ψ, hχ_outside y hy]
    rw [normGradSqFun_eq_of_eventuallyEq g hev, hev.self_of_nhds, sub_self]
  have hdiff_pt : ∀ x ∈ K_r₁,
      ((normGradSqFun g ψ x - V x * (ψ x) ^ 2) - (normGradSqFun g φ x - V x * (φ x) ^ 2)) ≤
        C_ball + 2 * Mφ ^ 2 * normGradSqFun g χ x := by
    intro x hx
    have hx_half : x ∈ Φ '' D_half := hK_r₁_sub_half hx
    have hχb := hχ_bounds x
    have hgrad_mul := normGradSqFun_mul_le g hχ_sm hφ x
    have hχsq : (χ x) ^ 2 ≤ 1 := by nlinarith [hχb.1, hχb.2]
    have hφsq : (φ x) ^ 2 ≤ Mφ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hMφ x hx_half) 2
    have hgrad_nonneg : 0 ≤ normGradSqFun g φ x := by
      change 0 ≤ g.inner x (gradientFun g φ x) (gradientFun g φ x)
      by_cases hv : gradientFun g φ x = 0
      · rw [hv]; simp
      · exact (g.pos x _ hv).le
    have hχgrad_nonneg : 0 ≤ normGradSqFun g χ x := by
      change 0 ≤ g.inner x (gradientFun g χ x) (gradientFun g χ x)
      by_cases hv : gradientFun g χ x = 0
      · rw [hv]; simp
      · exact (g.pos x _ hv).le
    have ht1 : 2 * (χ x) ^ 2 * normGradSqFun g φ x - normGradSqFun g φ x ≤ Mgrad := by
      nlinarith [hMgrad x hx_half]
    have ht2 : 2 * (φ x) ^ 2 * normGradSqFun g χ x ≤ 2 * Mφ ^ 2 * normGradSqFun g χ x := by
      nlinarith
    have hpot : -(V x * (ψ x) ^ 2) + V x * (φ x) ^ 2 ≤ MV * Mφ ^ 2 := by
      have hfac : -(V x * (ψ x) ^ 2) + V x * (φ x) ^ 2 = V x * (1 - (χ x) ^ 2) * (φ x) ^ 2 := by
        dsimp only [ψ]; ring
      rw [hfac]
      have h1χ : 0 ≤ 1 - (χ x) ^ 2 ∧ 1 - (χ x) ^ 2 ≤ 1 :=
        ⟨by nlinarith [hχb.1, hχb.2], by nlinarith [sq_nonneg (χ x)]⟩
      have hprod_nonneg : 0 ≤ (1 - (χ x) ^ 2) * (φ x) ^ 2 := mul_nonneg h1χ.1 (sq_nonneg _)
      have hprod_le : (1 - (χ x) ^ 2) * (φ x) ^ 2 ≤ Mφ ^ 2 := by
        nlinarith [h1χ.2, hφsq, sq_nonneg (φ x)]
      nlinarith [abs_le.mp (hMV x hx_half)]
    dsimp only [C_ball]
    linarith
  -- Transport `∫ x in K_r₁, F x ∂μ_g` to Lebesgue integration on `closedBall (0 : ℂ) r₁`!
  have htransport (F : M → ℝ) :
      (∫ x in K_r₁, F x ∂μ_g) =
        ∫ z in closedBall (0 : ℂ) r₁,
          metricCartesianAreaDensity (planarMetricCoefficients h) z * F (Φ z) := by
    have hEmbW : MeasurableEmbedding (Subtype.val : W → M) :=
      W.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel W)
    have hstep1 := hEmbW.setIntegral_map
      (μ := riemannianVolumeMeasure (I := 𝓘(ℝ, ℂ)) (M := W) (g.restrictOpen W)) F K_r₁
    rw [riemannianVolumeMeasure_map_restrictOpen g W, Measure.restrict_restrict hK_r₁_meas,
      inter_eq_left.mpr hK_r₁_sub_W] at hstep1
    have hEmbΨ : MeasurableEmbedding (Ψ.symm : W → U) :=
      Ψ.symm.toHomeomorph.isClosedEmbedding.measurableEmbedding
    have hstep2 := hEmbΨ.setIntegral_map
      (μ := riemannianVolumeMeasure (I := 𝓘(ℝ, ℂ)) (M := W) (g.restrictOpen W))
      (fun u : U => F (Φ u)) ((Subtype.val : U → ℂ) ⁻¹' closedBall (0 : ℂ) r₁)
    rw [← riemannianVolumeMeasure_pullback_cross (g.restrictOpen W) Ψ] at hstep2
    have hpre_eq :
        (Ψ.symm : W → U) ⁻¹' ((Subtype.val : U → ℂ) ⁻¹' closedBall (0 : ℂ) r₁) =
          (Subtype.val : W → M) ⁻¹' K_r₁ := by
      ext w
      simp only [mem_preimage]
      constructor
      · intro hw
        exact ⟨(Ψ.symm w : ℂ), hw, congrArg Subtype.val (Ψ.apply_symm_apply w)⟩
      · rintro ⟨z, hz, hzw⟩
        have hzU : z ∈ (U : Set ℂ) := hD_r₁_sub_U hz
        have h2 : Ψ ⟨z, hzU⟩ = w := Subtype.ext hzw
        have h3 : Ψ.symm w = ⟨z, hzU⟩ := by rw [← h2, Ψ.symm_apply_apply]
        rw [h3]; exact hz
    have hfun_eq : (fun w : W => F (Φ (Ψ.symm w))) = (fun w : W => F w) := by
      funext w
      exact congrArg F (congrArg Subtype.val (Ψ.apply_symm_apply w))
    rw [hpre_eq, hfun_eq] at hstep2
    have hstep3 := planar_open_metric_setIntegral U (partialChartMetric g Φ hwithin) h
      hsame_U (fun z => F (Φ z)) measurableSet_closedBall hD_r₁_sub_U
    calc (∫ x in K_r₁, F x ∂μ_g)
        = ∫ w in (Subtype.val : W → M) ⁻¹' K_r₁, F w
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, ℂ)) (M := W) (g.restrictOpen W) := hstep1
      _ = ∫ u in (Subtype.val : U → ℂ) ⁻¹' closedBall (0 : ℂ) r₁, F (Φ u)
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, ℂ)) (M := U) (partialChartMetric g Φ hwithin) := hstep2.symm
      _ = ∫ z in closedBall (0 : ℂ) r₁,
            metricCartesianAreaDensity (planarMetricCoefficients h) z * F (Φ z) := hstep3
  -- Exact pullback of `normGradSqFun g χ (Φ z)` and ellipticity bound on `closedBall 0 r₁`!
  have hχ_grad_eq (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r₁) :
      normGradSqFun g χ (Φ z) = normGradSqFun h η₀ z := by
    let u : U := ⟨z, hD_r₁_sub_U hz⟩
    have h1 : normGradSqFun (g.restrictOpen W) (χ ∘ Subtype.val) (Ψ u) = normGradSqFun g χ (Φ z) :=
      normGradSqFun_restrictOpen g W hχ_sm (Ψ u)
    have h2 : normGradSqFun (partialChartMetric g Φ hwithin) ((χ ∘ Subtype.val) ∘ Ψ) u =
        normGradSqFun (g.restrictOpen W) (χ ∘ Subtype.val) (Ψ u) :=
      normGradSqFun_eq_of_pullback_inner (partialChartMetric g Φ hwithin) (g.restrictOpen W) Ψ u
        (Ψ.contMDiff.mdifferentiableAt (by simp))
        (Diffeomorph.pullbackMetricCross_inner (g.restrictOpen W) Ψ u)
        (Ψ.mfderivToContinuousLinearEquiv (by simp) u).surjective
        (χ ∘ Subtype.val)
        ((hχ_sm.comp (contMDiff_subtype_val (I := 𝓘(ℝ, ℂ)) (n := ∞))).mdifferentiableAt (by simp))
    have hcomp_eq : (χ ∘ Subtype.val) ∘ Ψ = η₀ ∘ Subtype.val := by
      funext v
      have hvW : Φ v ∈ (W : Set M) := ⟨v.1, v.2, rfl⟩
      have hleft : Φ.symm (Φ v) = v := Φ.left_inv' (hwithin v.2)
      change χ (Φ v) = η₀ v
      rw [hχ_on_W _ hvW, hleft]
    rw [← h1, ← h2, hmetric_eq, hcomp_eq]
    exact normGradSqFun_restrictOpen h U hη₀_sm.contMDiff u
  have hgrad_elliptic (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r₁) :
      normGradSqFun h η₀ z ≤ lam_min⁻¹ * ‖fderiv ℝ η₀ z‖ ^ 2 := by
    let v₀ : ℂ := gradientFun h η₀ z
    have hinner_eq : h.inner z v₀ v₀ = fderiv ℝ η₀ z v₀ := by
      let v₀t : TangentSpace 𝓘(ℝ, ℂ) z := gradientFun h η₀ z
      have h1 : h.inner z v₀t v₀t = mvfderiv (I := 𝓘(ℝ, ℂ)) η₀ z v₀t :=
        congrArg (fun α : Module.Dual ℝ (TangentSpace 𝓘(ℝ, ℂ) z) => α v₀t)
          ((metricFlatEquiv h z).apply_symm_apply (mvfderiv (I := 𝓘(ℝ, ℂ)) η₀ z).toLinearMap)
      have h2 : mvfderiv (I := 𝓘(ℝ, ℂ)) η₀ z = fderiv ℝ η₀ z := mfderiv_eq_fderiv
      exact h1.trans (congrArg (fun L : ℂ →L[ℝ] ℝ => L v₀) h2)
    have hnorm_le : h.inner z v₀ v₀ ≤ ‖fderiv ℝ η₀ z‖ * ‖v₀‖ := by
      rw [hinner_eq]
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ η₀ z) v₀)
    have hlam : lam_min * ‖v₀‖ ^ 2 ≤ h.inner z v₀ v₀ := hlam_le z (hD_r₁_sub_half hz) v₀
    change h.inner z v₀ v₀ ≤ lam_min⁻¹ * ‖fderiv ℝ η₀ z‖ ^ 2
    by_cases hv : v₀ = 0
    · have h0 : h.inner z v₀ v₀ = 0 := by
        let v₀t : TangentSpace 𝓘(ℝ, ℂ) z := gradientFun h η₀ z
        have hv' : v₀t = 0 := by change v₀ = 0; exact hv
        change h.inner z v₀t v₀t = 0
        rw [hv', map_zero]
      rw [h0]; positivity
    · have hvn : 0 < ‖v₀‖ := norm_pos_iff.mpr hv
      have h1 : lam_min * ‖v₀‖ ≤ ‖fderiv ℝ η₀ z‖ := by nlinarith
      have h2 : ‖v₀‖ ≤ lam_min⁻¹ * ‖fderiv ℝ η₀ z‖ := by
        rw [inv_mul_eq_div, le_div_iff₀ hlam_pos]; linarith
      have h3 : ‖fderiv ℝ η₀ z‖ * ‖v₀‖ ≤ lam_min⁻¹ * ‖fderiv ℝ η₀ z‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left h2 (norm_nonneg (fderiv ℝ η₀ z))
        linarith [show ‖fderiv ℝ η₀ z‖ * (lam_min⁻¹ * ‖fderiv ℝ η₀ z‖) = lam_min⁻¹ * ‖fderiv ℝ η₀ z‖ ^ 2 by ring]
      exact hnorm_le.trans h3
  -- Bound the integral over `K_r₁` by `< ε`!
  have hint_ub_M : IntegrableOn (fun x : M => C_ball + 2 * Mφ ^ 2 * normGradSqFun g χ x) K_r₁ μ_g := by
    have hcont_ub : Continuous (fun x : M => C_ball + 2 * Mφ ^ 2 * normGradSqFun g χ x) :=
      continuous_const.add (continuous_const.mul (normGradSqFun_cont g hχ_sm))
    exact hcont_ub.continuousOn.integrableOn_compact hK_r₁_comp
  have hle1 :
      intrinsicJacobiEnergy g V ψ - intrinsicJacobiEnergy g V φ ≤
        ∫ x in K_r₁, (C_ball + 2 * Mφ ^ 2 * normGradSqFun g χ x) ∂μ_g := by
    rw [hdiff_eq]
    exact setIntegral_mono_on (hint_ψ.sub hint_φ).integrableOn hint_ub_M hK_r₁_meas hdiff_pt
  rw [htransport] at hle1
  have hint_lhs_C : IntegrableOn
      (fun z : ℂ => metricCartesianAreaDensity (planarMetricCoefficients h) z *
        (C_ball + 2 * Mφ ^ 2 * normGradSqFun g χ (Φ z))) (closedBall (0 : ℂ) r₁) := by
    have hcont_on : ContinuousOn
        (fun z : ℂ => metricCartesianAreaDensity (planarMetricCoefficients h) z *
          (C_ball + 2 * Mφ ^ 2 * normGradSqFun g χ (Φ z))) (closedBall (0 : ℂ) r₁) :=
      hcont_area.continuousOn.mul
        (continuousOn_const.add (continuousOn_const.mul
          ((normGradSqFun_cont g hχ_sm).comp_continuousOn
            (Φ.contMDiffOn_toFun.continuousOn.mono (hD_r₁_sub_U.trans hwithin)))))
    exact hcont_on.integrableOn_compact (isCompact_closedBall (0 : ℂ) r₁)
  have hint_rhs_C : IntegrableOn
      (fun z : ℂ => M_area * C_ball + C_grad * ‖fderiv ℝ η₀ z‖ ^ 2) (closedBall (0 : ℂ) r₁) :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).add
      ((hη₀_int.const_mul C_grad).integrableOn)
  have hle2 :
      (∫ z in closedBall (0 : ℂ) r₁,
        metricCartesianAreaDensity (planarMetricCoefficients h) z *
          (C_ball + 2 * Mφ ^ 2 * normGradSqFun g χ (Φ z))) ≤
      ∫ z in closedBall (0 : ℂ) r₁, (M_area * C_ball + C_grad * ‖fderiv ℝ η₀ z‖ ^ 2) := by
    apply setIntegral_mono_on hint_lhs_C hint_rhs_C measurableSet_closedBall
    intro z hz
    have harea_nonneg : 0 ≤ metricCartesianAreaDensity (planarMetricCoefficients h) z :=
      Real.sqrt_nonneg _
    have harea_le : metricCartesianAreaDensity (planarMetricCoefficients h) z ≤ M_area :=
      hM_area z (hD_r₁_sub_half hz)
    have hgrad_le : normGradSqFun g χ (Φ z) ≤ lam_min⁻¹ * ‖fderiv ℝ η₀ z‖ ^ 2 := by
      rw [hχ_grad_eq z hz]; exact hgrad_elliptic z hz
    have hgrad_nonneg : 0 ≤ normGradSqFun g χ (Φ z) := by
      change 0 ≤ g.inner (Φ z) (gradientFun g χ (Φ z)) (gradientFun g χ (Φ z))
      by_cases hv : gradientFun g χ (Φ z) = 0
      · rw [hv]; simp
      · exact (g.pos (Φ z) _ hv).le
    have hstepA :
        metricCartesianAreaDensity (planarMetricCoefficients h) z *
          (C_ball + 2 * Mφ ^ 2 * normGradSqFun g χ (Φ z)) ≤
        M_area * (C_ball + 2 * Mφ ^ 2 * (lam_min⁻¹ * ‖fderiv ℝ η₀ z‖ ^ 2)) := by
      have hinner_le : C_ball + 2 * Mφ ^ 2 * normGradSqFun g χ (Φ z) ≤
          C_ball + 2 * Mφ ^ 2 * (lam_min⁻¹ * ‖fderiv ℝ η₀ z‖ ^ 2) := by nlinarith
      exact mul_le_mul harea_le hinner_le (by positivity) hM_area_pos.le
    have hring : M_area * (C_ball + 2 * Mφ ^ 2 * (lam_min⁻¹ * ‖fderiv ℝ η₀ z‖ ^ 2)) =
        M_area * C_ball + C_grad * ‖fderiv ℝ η₀ z‖ ^ 2 := by
      dsimp only [C_grad]; ring
    linarith
  have hrhs_lt :
      (∫ z in closedBall (0 : ℂ) r₁, (M_area * C_ball + C_grad * ‖fderiv ℝ η₀ z‖ ^ 2)) < ε := by
    rw [integral_add (integrableOn_const (hs := measure_closedBall_lt_top.ne))
      ((hη₀_int.const_mul C_grad).integrableOn),
      setIntegral_const, smul_eq_mul, integral_const_mul]
    have hvol : volume.real (closedBall (0 : ℂ) r₁) ≤ 4 * r₁ ^ 2 :=
      volume_real_closedBall_complex_le 0 hr₁_pos.le
    have hmul_v := mul_le_mul_of_nonneg_right hvol (show 0 ≤ M_area * C_ball by positivity)
    have hpart2 : (∫ z in closedBall (0 : ℂ) r₁, ‖fderiv ℝ η₀ z‖ ^ 2) ≤
        ∫ z : ℂ, ‖fderiv ℝ η₀ z‖ ^ 2 :=
      setIntegral_le_integral hη₀_int (Eventually.of_forall fun _ => sq_nonneg _)
    have hpart2_lt : C_grad * (∫ z in closedBall (0 : ℂ) r₁, ‖fderiv ℝ η₀ z‖ ^ 2) < ε / 2 := by
      have hmul := mul_lt_mul_of_pos_left (hpart2.trans_lt hη₀_ener) hCgrad_pos
      have hring : C_grad * (ε / (4 * C_grad)) = ε / 4 := by
        have hne : C_grad ≠ 0 := hCgrad_pos.ne'
        field_simp [hne]
      linarith
    linarith
  linarith

/-- **Single-Puncture Intrinsic Zero-Capacity Stability on Any Smooth Surface**:
on any smooth Riemannian 2-manifold `(M, g)` with continuous potential `V : M → ℝ`, if
`0 ≤ intrinsicJacobiEnergy g V ψ` holds for all smooth compactly supported tests `ψ`
whose support avoids a single point `p₀ : M`, then it holds for **all** smooth compactly
supported tests `φ : M → ℝ`. -/
theorem zero_capacity_punctured_stability_manifold {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) M) {V : M → ℝ} (hV : Continuous V) (p₀ : M)
    (hstab : ∀ ψ : M → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ → HasCompactSupport ψ →
      p₀ ∉ tsupport ψ → 0 ≤ intrinsicJacobiEnergy g V ψ)
    {φ : M → ℝ} (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ φ) (hφ_c : HasCompactSupport φ) :
    0 ≤ intrinsicJacobiEnergy g V φ :=
  zero_capacity_punctured_stability_manifold_avoiding g hV ∅ p₀
    (fun ψ hψ hψ_c hdisj => hstab ψ hψ hψ_c ((Set.disjoint_singleton_right).mp (by simpa using hdisj)))
    hφ hφ_c (Set.disjoint_empty _)

/-- **Finite-Puncture Intrinsic Zero-Capacity Stability Avoiding `B`**:
extending intrinsic Jacobi stability across any finite set `F : Finset M` of punctures while
preserving avoidance of an arbitrary background set `B : Set M`. -/
theorem zero_capacity_finset_punctured_stability_manifold_avoiding {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) M) {V : M → ℝ} (hV : Continuous V)
    (F : Finset M) :
    ∀ (B : Set M),
      (∀ ψ : M → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ → HasCompactSupport ψ →
        Disjoint (tsupport ψ) (B ∪ (F : Set M)) → 0 ≤ intrinsicJacobiEnergy g V ψ) →
      ∀ {φ : M → ℝ}, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ φ → HasCompactSupport φ →
        Disjoint (tsupport φ) B → 0 ≤ intrinsicJacobiEnergy g V φ := by
  classical
  refine Finset.induction_on F ?_ ?_
  · intro B hstab φ hφ hφ_c hφ_disj
    exact hstab φ hφ hφ_c (by simpa using hφ_disj)
  · intro p₀ F' _ ih B hstab φ hφ hφ_c hφ_disj
    refine zero_capacity_punctured_stability_manifold_avoiding g hV B p₀ ?_ hφ hφ_c hφ_disj
    intro ψ hψ hψ_c hψ_disj
    refine ih (insert p₀ B) ?_ hψ hψ_c hψ_disj
    intro χ hχ hχ_c hχ_disj
    apply hstab χ hχ hχ_c
    have heq : insert p₀ B ∪ (F' : Set M) = B ∪ ((insert p₀ F' : Finset M) : Set M) := by
      ext x; simp [or_left_comm, or_comm]
    rwa [← heq]

/-- **Discrete-Puncture Intrinsic Zero-Capacity Stability on Any Smooth Surface**:
if `P : Set M` is locally finite (every compact set `K ⊆ M` meets `P` in finitely many points),
and `0 ≤ intrinsicJacobiEnergy g V ψ` holds for all smooth compactly supported tests `ψ`
whose support is disjoint from `P`, then it holds for **all** smooth compactly supported
tests `φ : M → ℝ` on `M`. -/
theorem zero_capacity_discrete_punctured_stability_manifold {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) M) {V : M → ℝ} (hV : Continuous V)
    {P : Set M} (hP : ∀ K : Set M, IsCompact K → (K ∩ P).Finite)
    (hstab : ∀ ψ : M → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ → HasCompactSupport ψ →
      Disjoint (tsupport ψ) P → 0 ≤ intrinsicJacobiEnergy g V ψ)
    {φ : M → ℝ} (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ φ) (hφ_c : HasCompactSupport φ) :
    0 ≤ intrinsicJacobiEnergy g V φ := by
  let F : Finset M := (hP (tsupport φ) hφ_c).toFinset
  refine zero_capacity_finset_punctured_stability_manifold_avoiding g hV F (tsupport φ)ᶜ ?_
    hφ hφ_c disjoint_compl_right
  intro ψ hψ hψ_c hψ_disj
  apply hstab ψ hψ hψ_c
  rw [Set.disjoint_left]
  intro x hxψ hxP
  have hnot_compl : x ∉ (tsupport φ)ᶜ := fun hc =>
    Set.disjoint_left.mp hψ_disj hxψ (Or.inl hc)
  have hxφ : x ∈ tsupport φ := not_not.mp hnot_compl
  have hxF : x ∈ (F : Set M) := (hP (tsupport φ) hφ_c).mem_toFinset.mpr ⟨hxφ, hxP⟩
  exact Set.disjoint_left.mp hψ_disj hxψ (Or.inr hxF)

end TwoAxisHelicoid.Paper
