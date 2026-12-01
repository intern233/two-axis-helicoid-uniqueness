import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Meromorphic.LogDeriv
import Mathlib.Tactic

set_option autoImplicit false
namespace TwoAxisHelicoid
open Complex Set Filter Metric
open scoped Topology

/-- A nontrivial reciprocal-linear combination cannot hide an isolated
essential singularity of a holomorphic function. The elementary growth
estimate supplies the meromorphic extension; no algebraic-extension
axiom or theorem about essential singularities is assumed. -/
theorem meromorphic_of_reciprocal_combination {g:ℂ → ℂ} {A B:ℂ} (hB:B≠0)
    (hol:∀ᶠ z in 𝓝[≠] (0:ℂ),DifferentiableAt ℂ g z)
    (mer:MeromorphicAt (fun z => A/g z+B*g z) 0) : MeromorphicAt g 0 := by
  obtain ⟨n,an⟩:=mer
  let f:=fun z:ℂ => A/g z+B*g z
  let F:=fun z:ℂ => z^n*f z
  have cont:ContinuousAt F 0:=by simpa only [sub_zero,smul_eq_mul] using an.continuousAt
  let C:=‖F 0‖+1
  have Cpos:0<C:=by dsimp [C];positivity
  have bounded:∀ᶠ z in 𝓝[≠] (0:ℂ),‖z‖^n*‖f z‖≤C := by
    have h:=cont.norm.eventually (gt_mem_nhds (lt_add_one ‖F 0‖))
    exact (h.filter_mono nhdsWithin_le_nhds).mono fun z hz => by
      rw [← norm_pow,← norm_mul]
      exact hz.le
  let D:=max 1 ((C+‖A‖)/‖B‖)
  have bpos:0<‖B‖:=norm_pos_iff.mpr hB
  have Dpos:0≤D:=(by norm_num : (0:ℝ)≤1).trans (le_max_left _ _)
  have growth:∀ᶠ z in 𝓝[≠] (0:ℂ),‖z‖^n*‖g z‖≤D := by
    filter_upwards [bounded,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) zero_lt_one)] with z hz near
    have small:‖z‖≤1:=(show ‖z‖<1 by simpa only [mem_ball,dist_zero_right] using near).le
    have power:‖z‖^n≤1:=pow_le_one₀ (norm_nonneg _) small
    by_cases low:‖g z‖≤1
    · exact ((mul_le_mul_of_nonneg_right power (norm_nonneg (g z))).trans (by simpa only [one_mul] using low)).trans (le_max_left _ _)
    have high:1≤‖g z‖:=(lt_of_not_ge low).le
    have inverse:‖A/g z‖≤‖A‖ := by
      rw [norm_div]
      exact div_le_self (norm_nonneg A) high
    have triangle:‖B‖*‖g z‖≤‖f z‖+‖A‖ := by
      have h:=norm_sub_le (f z) (A/g z)
      have eq:f z-A/g z=B*g z:=by dsimp [f];ring
      rw [eq,norm_mul] at h
      exact h.trans (add_le_add_right inverse _)
    have prod:‖B‖*(‖z‖^n*‖g z‖)≤C+‖A‖ := by
      have h:=mul_le_mul_of_nonneg_left triangle (pow_nonneg (norm_nonneg z) n)
      have a:=mul_le_of_le_one_left (norm_nonneg A) power
      nlinarith
    exact ((le_div_iff₀ bpos).mpr (by nlinarith [prod])).trans (le_max_right _ _)
  let H:=fun z:ℂ => (z-0)^(n+1) • g z
  refine ⟨n+1,Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_⟩
  · filter_upwards [hol] with z hz
    exact ((differentiableAt_id.sub_const 0).pow _).smul hz
  · change ContinuousAt H 0
    rw [continuousAt_iff_punctured_nhds,show H 0=0 by simp [H],tendsto_zero_iff_norm_tendsto_zero]
    have limit:Tendsto (fun z:ℂ => ‖z‖*D) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [norm_zero,zero_mul] using
        (continuous_norm.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℂ)≤𝓝 0)).mul_const D
    apply squeeze_zero' (Eventually.of_forall fun z => norm_nonneg (H z)) _ limit
    filter_upwards [growth] with z hz
    dsimp only [H]
    rw [sub_zero,norm_smul,norm_pow,pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hz (norm_nonneg z)]

/-- A double pole of the logarithmic derivative forces the underlying
function to be nonmeromorphic, irrespective of its chosen value at 0. -/
theorem not_meromorphic_of_logDeriv_double_pole {g:ℂ → ℂ}
    (nonzero:∀ᶠ z in 𝓝[≠] (0:ℂ),g z≠0)
    (order:meromorphicOrderAt (logDeriv g) 0=(-2:ℤ)) : ¬ MeromorphicAt g 0 := by
  intro mer
  by_cases zero:meromorphicOrderAt g 0=0
  · have h:=meromorphicOrderAt_logDeriv_nonneg mer zero
    rw [order] at h
    exact (by decide : ¬ (0:ℤ)≤ -2) (WithTop.coe_le_coe.mp h)
  have finite:meromorphicOrderAt g 0≠⊤ :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero mer).mpr nonzero
  have h:=meromorphicOrderAt_logDeriv_eq_neg_one mer zero finite
  rw [order] at h
  norm_num at h

theorem reciprocal_combination_not_meromorphic {g:ℂ → ℂ} {A B:ℂ} (hB:B≠0)
    (hol:∀ᶠ z in 𝓝[≠] (0:ℂ),DifferentiableAt ℂ g z)
    (nonzero:∀ᶠ z in 𝓝[≠] (0:ℂ),g z≠0)
    (order:meromorphicOrderAt (logDeriv g) 0=(-2:ℤ)) :
    ¬ MeromorphicAt (fun z=>A/g z+B*g z) 0 :=
  fun mer => not_meromorphic_of_logDeriv_double_pole nonzero order
    (meromorphic_of_reciprocal_combination hB hol mer)

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.meromorphic_of_reciprocal_combination
#print axioms TwoAxisHelicoid.reciprocal_combination_not_meromorphic
