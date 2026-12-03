import TwoAxisHelicoid.PaperLinearOrderAlternative
import TwoAxisHelicoid.PuncturedGaussLogFactorization
import Mathlib.Analysis.Meromorphic.NormalForm

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology

/-- A punctured holomorphic unit with at most inverse-linear growth of
the log of its norm is either meromorphic itself or has logarithmic
derivative with a genuine double pole. Winding may be any integer. -/
theorem gauss_alternative_of_log_norm_growth {g : ℂ → ℂ} {R C : ℝ}
    (rp : 0<R) (cp : 0<C)
    (reg : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → AnalyticAt ℂ g z ∧ g z≠0)
    (bound : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → |Real.log ‖g z‖|≤C/‖z‖) :
    MeromorphicAt g 0 ∨ (MeromorphicAt (logDeriv g) 0 ∧
      meromorphicOrderAt (logDeriv g) 0=((-2:ℤ):WithTop ℤ)) := by
  obtain ⟨n,F,fac⟩ := punctured_holomorphic_unit_factor rp reg
  let r := min R 1
  have hp : 0<r := lt_min rp zero_lt_one
  have positive : 0<C+|(n:ℝ)| := add_pos_of_pos_of_nonneg cp (abs_nonneg _)
  have cap (z : ℂ) (pos : 0<‖z‖) (small : ‖z‖<r) : |(F z).re|≤(C+|(n:ℝ)|)/‖z‖ := by
    have sz := small.trans_le (min_le_left R 1)
    have unit := small.le.trans (min_le_right R 1)
    have h := (fac z pos sz).2
    have e : Real.log ‖g z‖ = (n:ℝ)*Real.log ‖z‖+(F z).re := by
      rw [h,norm_mul,norm_zpow,Complex.norm_exp,Real.log_mul (zpow_ne_zero _ pos.ne') (Real.exp_pos _).ne',Real.log_zpow,Real.log_exp]
    have v : |Real.log ‖z‖| ≤ ‖z‖⁻¹ := by
      rw [abs_of_nonpos (Real.log_nonpos pos.le unit),←Real.log_inv]
      exact Real.log_le_self (inv_nonneg.mpr pos.le)
    calc
      |(F z).re| = |Real.log ‖g z‖ - (n:ℝ)*Real.log ‖z‖| := by rw [e]; ring_nf
      _ ≤ |Real.log ‖g z‖| + |(n:ℝ)*Real.log ‖z‖| := abs_sub _ _
      _ ≤ C/‖z‖+|(n:ℝ)| * ‖z‖⁻¹ := by
        rw [abs_mul]
        exact add_le_add (bound z pos sz) (mul_le_mul_of_nonneg_left v (abs_nonneg _))
      _ = _ := by ring
  obtain ⟨m,alt⟩ := meromorphic_alternative_of_linear_real_growth hp positive
    (fun z n h => (fac z n (h.trans_le (min_le_left _ _))).1.differentiableAt) cap
  have ev : ∀ᶠ z in 𝓝[≠] (0:ℂ), HasDerivAt F (logDeriv g z-(n:ℂ)/z) z ∧ g z=z^n*exp (F z) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) rp)] with z nz sm
    exact fac z (norm_pos_iff.mpr nz) (mem_ball_zero_iff.mp sm)
  have mi := (analyticAt_id (𝕜 := ℂ) (z := (0:ℂ))).meromorphicAt
  rcases alt with rem|pole
  · left
    have ae := m.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp rem
    let G := fun z : ℂ => z^n*exp (toMeromorphicNFAt F 0 z)
    have mg : MeromorphicAt G 0 := (mi.zpow n).mul ae.cexp'.meromorphicAt
    apply mg.congr
    filter_upwards [ev,m.eq_nhdsNE_toMeromorphicNFAt] with z h e
    exact (h.2.trans (congrArg (fun v => z^n*exp v) e)).symm
  · right
    let a : ℂ → ℂ := fun _ => (n:ℂ)
    let Q := a / (id:ℂ→ℂ)
    have ma : MeromorphicAt a 0 := analyticAt_const.meromorphicAt
    have mq : MeromorphicAt Q 0 := ma.div mi
    have add : logDeriv g =ᶠ[𝓝[≠] (0:ℂ)] (deriv F+Q) := by
      filter_upwards [ev] with z h
      change logDeriv g z = deriv F z + (n:ℂ)/z
      rw [h.1.deriv,sub_add_cancel]
    have lt : meromorphicOrderAt (deriv F) 0 < meromorphicOrderAt Q 0 := by
      rw [pole.2,show Q=a/(id:ℂ→ℂ) from rfl,meromorphicOrderAt_div ma mi,meromorphicOrderAt_id]
      dsimp only [a]
      rw [meromorphicOrderAt_const]
      split_ifs <;> norm_num
      · exact WithTop.coe_lt_top (-2:ℤ)
      · exact WithTop.coe_lt_coe.mpr (by decide : (-2:ℤ) < -1)
    exact ⟨(m.deriv.add mq).congr add.symm,(meromorphicOrderAt_congr add).trans
      ((meromorphicOrderAt_add_eq_left_of_lt mq lt).trans pole.2)⟩

end TwoAxisHelicoid.Paper
