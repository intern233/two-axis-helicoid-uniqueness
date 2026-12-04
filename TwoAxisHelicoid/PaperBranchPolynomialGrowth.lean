import TwoAxisHelicoid.PaperSpinEntireBranchTraces
import Mathlib.Analysis.Normed.Field.Lemmas

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function
open scoped Topology

/-- Inverse powers at genuine complex infinity, used for the odd-degree
branch-cover chart. -/
theorem spinBranch_inv_at_infinity : Tendsto (fun z : ℂ=>z⁻¹) (cocompact ℂ) (𝓝[≠] (0:ℂ)) := by
  rw [←Metric.cobounded_eq_cocompact]
  exact Filter.tendsto_inv₀_cobounded'

theorem spinLowPolynomial_div_limit (N : ℕ) (a : Fin N→ℂ) :
    Tendsto (fun z=>spinPolePolynomial N a z/z^N) (cocompact ℂ) (𝓝 0) := by
  classical
  have away : ∀ᶠ z in cocompact ℂ,z≠0 := (isCompact_singleton (x:=(0:ℂ))).compl_mem_cocompact
  have each (j : Fin N) : Tendsto (fun z : ℂ=>a j*z^j.val/z^N) (cocompact ℂ) (𝓝 0) := by
    let k := N-j.val
    have pos : 0<k := by dsimp [k]; have := j.isLt; omega
    have eq : N=j.val+k := by dsimp [k]; have := j.isLt; omega
    have h := tendsto_const_nhds (x:=(a j)) |>.mul ((spinBranch_inv_at_infinity.mono_right nhdsWithin_le_nhds).pow k)
    rw [zero_pow pos.ne',mul_zero] at h
    apply h.congr'
    filter_upwards [away] with z nz
    rw [show z^N=z^j.val*z^k from (congrArg (fun m : ℕ=>z^m) eq).trans (pow_add ..)]
    rw [inv_pow]
    field_simp
  have lim := tendsto_finsetSum Finset.univ (fun j _=>each j)
  simpa [spinPolePolynomial,Finset.sum_div] using lim

/-- Entire functions of strict order < N at infinity are precisely their
actual Taylor polynomials of degree < N. Includes N=0. -/
theorem spinEntire_strict_polynomial_growth (N : ℕ) (F : ℂ→ℂ) (hol : ∀ z,AnalyticAt ℂ F z)
    (growth : Tendsto (fun z=>F z/z^N) (cocompact ℂ) (𝓝 0)) :
    F=spinPolePolynomial N (fun j=>spinTaylorCoefficient F j.val) := by
  let a := fun j : Fin N=>spinTaylorCoefficient F j.val
  let P := spinPolePolynomial N a
  let R := F-P
  have analytic (z : ℂ) : AnalyticAt ℂ R z := (hol z).sub (spinPolePolynomial_analytic N a z)
  have vanish (m : ℕ) (small : m<N) : spinTaylorCoefficient R m=0 := by
    have hf := (hol 0).contDiffAt (n:=m)
    have hp := (spinPolePolynomial_analytic N a 0).contDiffAt (n:=m)
    have coeff := spinPolePolynomial_coeff N a m
    rw [dite_eq_left small] at coeff
    change iteratedDeriv m (F-P) 0 / (m.factorial:ℂ) = 0
    rw [iteratedDeriv_sub hf hp,sub_div]
    exact sub_eq_zero.mpr coeff.symm
  obtain ⟨g,hg,germ⟩ := (analytic_spin_pole_zero_iff N R (analytic 0)).1 ((splitLaurentJet_pole_zero_iff _ _).2 vanish)
  let H := fun z : ℂ=>if z=0 then g 0 else R z/z^N
  have near : H=ᶠ[𝓝 (0:ℂ)] g := by
    filter_upwards [germ] with z hz
    by_cases zero : z=0
    · simp [H,zero]
    · rw [show H z=R z/z^N by simp [H,zero],hz,mul_div_cancel_left₀ _ (pow_ne_zero N zero)]
  have entire (z : ℂ) : AnalyticAt ℂ H z := by
    by_cases zero : z=0
    · subst z
      exact hg.congr near.symm
    · apply ((analytic z).div (analyticAt_id.pow N) (pow_ne_zero N zero)).congr
      filter_upwards [eventually_ne_nhds zero] with w nw
      simp [H,nw]
  have atInfinity : Tendsto H (cocompact ℂ) (𝓝 0) := by
    have sub := growth.sub (spinLowPolynomial_div_limit N a)
    rw [sub_zero] at sub
    apply sub.congr'
    filter_upwards [(isCompact_singleton (x:=(0:ℂ))).compl_mem_cocompact] with z nz
    change z≠0 at nz
    simp [H,nz,R,P,sub_div]
  have hz := (show Differentiable ℂ H from fun z=>(entire z).differentiableAt).eq_const_of_tendsto_cocompact atInfinity
  have off (z : ℂ) (nz : z≠0) : R z=0 := by
    have eq := congrFun hz z
    change H z=0 at eq
    rw [show H z=R z/z^N by simp [H,nz]] at eq
    exact (div_eq_zero_iff.mp eq).resolve_right (pow_ne_zero N nz)
  have all : ∀ z,R z=0 := by
    intro z
    by_cases nz : z=0
    · subst z
      exact tendsto_nhds_unique_of_eventuallyEq ((analytic 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds : Tendsto (fun _ : ℂ=>(0:ℂ)) (𝓝[≠] 0) (𝓝 0))
        (by filter_upwards [self_mem_nhdsWithin] with z nz; exact off z nz)
    · exact off z nz
  funext z
  exact sub_eq_zero.mp (all z)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinLowPolynomial_div_limit
#print axioms TwoAxisHelicoid.Paper.spinEntire_strict_polynomial_growth

