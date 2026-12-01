import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Module.Multilinear.Topology

/-!
# Banach-valued normally summable multilinear power series

This supplies a direct multi-variable analytic bridge. Both the common positive
radius and the summable coefficient majorant are proved at the application site;
they are not external analyticity assumptions about the final kernel.
-/

noncomputable section
namespace TwoAxisHelicoid
open Set Filter
open scoped Topology NNReal

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]

/-- Absolute convergence of all coefficient norms on one common positive
radius permits summing the actual formal multilinear series term by term. -/
theorem hasFPowerSeriesOnBall_tsum_banach_of_double_norm
    (p : ℕ → FormalMultilinearSeries ℂ E B) (f : ℕ → E → B)
    (r : ℝ≥0) (hr : 0 < r)
    (normal : Summable (fun ik : ℕ × ℕ => ‖p ik.1 ik.2‖*(r : ℝ)^ik.2))
    (sums : ∀ i y, ‖y‖ < r → HasSum (fun k => p i k (fun _ => y)) (f i y)) :
    HasFPowerSeriesOnBall (fun y => ∑' i, f i y) (fun k => ∑' i, p i k) 0 r := by
  let P : FormalMultilinearSeries ℂ E B := fun k => ∑' i, p i k
  have col (k : ℕ) : Summable (fun i => ‖p i k‖) := by
    have h := (normal.prod_symm.prod_factor k).mul_right ((r : ℝ)^k)⁻¹
    have hn : (r : ℝ)^k ≠ 0 := pow_ne_zero _ (NNReal.coe_ne_zero.mpr hr.ne')
    simpa only [Prod.swap_prod_mk, mul_assoc, mul_inv_cancel₀ hn, mul_one] using h
  have weighted : Summable (fun k => ‖P k‖*(r : ℝ)^k) := by
    apply normal.prod_symm.prod.of_nonneg_of_le (fun _ => by positivity)
    intro k
    change ‖P k‖*(r : ℝ)^k ≤ ∑' i, ‖p i k‖*(r : ℝ)^k
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (col k)) (by positivity)
  refine ⟨P.le_radius_of_summable_norm weighted, by exact_mod_cast hr, ?_⟩
  intro y hy
  have hyn : ‖y‖₊ < r := by simpa only [mem_eball_zero_iff, enorm_eq_nnnorm,
    ENNReal.coe_lt_coe] using hy
  have hyr : ‖y‖ < (r : ℝ) := hyn
  have evsummable : Summable (fun ik : ℕ × ℕ => p ik.1 ik.2 (fun _ => y)) := by
    apply normal.of_norm_bounded
    intro ik
    calc
      ‖p ik.1 ik.2 (fun _ => y)‖ ≤ ‖p ik.1 ik.2‖*‖y‖^ik.2 := by
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
          (p ik.1 ik.2).le_opNorm (fun _ => y)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hyr.le _) (norm_nonneg _)
  have evaluation (k : ℕ) : P k (fun _ => y) = ∑' i, p i k (fun _ => y) :=
    ContinuousMultilinearMap.tsum_eval (col k).of_norm _
  have hs : Summable (fun k => P k (fun _ => y)) := by
    simpa only [Prod.swap_prod_mk, evaluation] using! evsummable.prod_symm.prod
  have value : (∑' k, P k (fun _ => y)) = ∑' i, f i y := by
    simp_rw [evaluation]
    rw [evsummable.tsum_comm]
    exact tsum_congr fun i => (sums i y hyr).tsum_eq
  simpa only [zero_add] using value ▸ hs.hasSum

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.hasFPowerSeriesOnBall_tsum_banach_of_double_norm
