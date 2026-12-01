import TwoAxisHelicoid.NormallySummableBanachPowerSeries
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Multi-variable analyticity of exponentially normally summable families -/

noncomputable section
namespace TwoAxisHelicoid
open Complex Set
open scoped NNReal

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]

/-- An exponentially weighted norm bound supplies the actual power series
for an infinite family of exponentials of linear functionals. -/
theorem analyticAt_tsum_banach_exponential_zero
    (c : ℕ → B) (L : ℕ → E →L[ℂ] ℂ) (r : ℝ≥0) (hr : 0 < r)
    (normal : Summable (fun n => ‖c n‖*Real.exp (‖L n‖*(r : ℝ)))) :
    AnalyticAt ℂ (fun x => ∑' n, Complex.exp (L n x) • c n) 0 := by
  let p : ℕ → FormalMultilinearSeries ℂ E B :=
    fun i k => ((NormedSpace.expSeries ℂ ℂ).compContinuousLinearMap (L i) k).smulRight (c i)
  have coeff (i k : ℕ) : ‖p i k‖ ≤ ‖c i‖*(‖L i‖^k/(k.factorial : ℝ)) := by
    change ‖((NormedSpace.expSeries ℂ ℂ).compContinuousLinearMap (L i) k).smulRight (c i)‖ ≤ _
    rw [ContinuousMultilinearMap.norm_smulRight,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc
      ‖(NormedSpace.expSeries ℂ ℂ).compContinuousLinearMap (L i) k‖ ≤
          ‖NormedSpace.expSeries ℂ ℂ k‖*‖L i‖^k :=
        FormalMultilinearSeries.norm_compContinuousLinearMap_le _ _ _
      _ = _ := by
        simp only [NormedSpace.expSeries, norm_smul, norm_inv,
          Complex.norm_natCast, ContinuousMultilinearMap.norm_mkPiAlgebraFin, mul_one]
        ring
  have row (i : ℕ) : HasSum
      (fun k : ℕ => ‖c i‖*((‖L i‖*(r : ℝ))^k/(k.factorial : ℝ)))
      (‖c i‖*Real.exp (‖L i‖*(r : ℝ))) := by
    simpa only [Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (‖L i‖*(r : ℝ))).mul_left ‖c i‖
  have major : Summable (fun ik : ℕ × ℕ =>
      ‖c ik.1‖*((‖L ik.1‖*(r : ℝ))^ik.2/(ik.2.factorial : ℝ))) := by
    apply (summable_prod_of_nonneg (fun _ => by positivity)).mpr
    refine ⟨fun i => (row i).summable, ?_⟩
    simpa only [(row _).tsum_eq] using normal
  have bounds : Summable (fun ik : ℕ × ℕ => ‖p ik.1 ik.2‖*(r : ℝ)^ik.2) := by
    apply major.of_nonneg_of_le (fun _ => by positivity)
    intro ik
    calc
      ‖p ik.1 ik.2‖*(r : ℝ)^ik.2 ≤
          (‖c ik.1‖*(‖L ik.1‖^ik.2/(ik.2.factorial : ℝ)))*(r : ℝ)^ik.2 :=
        mul_le_mul_of_nonneg_right (coeff _ _) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have sums (i : ℕ) (y : E) (_hy : ‖y‖ < r) :
      HasSum (fun k => p i k (fun _ => y)) (Complex.exp (L i y) • c i) := by
    have h := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (L i y)).smul_const (c i)
    change HasSum (fun k => (NormedSpace.expSeries ℂ ℂ k (fun _ => L i y)) • c i) _
    simpa only [← Complex.exp_eq_exp_ℂ] using! h
  exact (hasFPowerSeriesOnBall_tsum_banach_of_double_norm p _ r hr bounds sums).analyticAt

/-- Centered form: analyticity follows at any point with a positive-radius
exponential normal bound. -/
theorem analyticAt_tsum_banach_exponential
    (c : ℕ → B) (L : ℕ → E →L[ℂ] ℂ) (x : E) (r : ℝ≥0) (hr : 0 < r)
    (normal : Summable (fun n => ‖Complex.exp (L n x) • c n‖*Real.exp (‖L n‖*(r : ℝ)))) :
    AnalyticAt ℂ (fun y => ∑' n, Complex.exp (L n y) • c n) x := by
  have ha := analyticAt_tsum_banach_exponential_zero (fun n => Complex.exp (L n x) • c n) L r hr normal
  have ha' : AnalyticAt ℂ
      (fun y => ∑' n, Complex.exp (L n y) • (Complex.exp (L n x) • c n)) (x-x) := by
    simpa only [sub_self] using ha
  have shift : AnalyticAt ℂ (fun y : E => y-x) x := analyticAt_id.sub analyticAt_const
  have hcomp := ha'.comp (f := fun y : E => y-x) (x := x) shift
  have equality : (fun y : E => ∑' n, Complex.exp (L n (y-x)) • (Complex.exp (L n x) • c n)) =
      (fun y : E => ∑' n, Complex.exp (L n y) • c n) := by
    funext y
    apply tsum_congr
    intro n
    rw [smul_smul, ← Complex.exp_add, map_sub, sub_add_cancel]
  simpa only [Function.comp_def, equality] using hcomp

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.analyticAt_tsum_banach_exponential
