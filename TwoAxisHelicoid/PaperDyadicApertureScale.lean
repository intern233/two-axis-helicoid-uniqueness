import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology

/-- Selecting a dyadic logarithmic radius simultaneously controls an
exponential sheet threshold and the accumulated oscillation across
a superlinear interval of angles. -/
theorem dyadic_scale_for_superlinear_aperture {q K D lam:ℝ}
    (qp:0 < q)(qs:q < 1)(kp:0 < K)(dp:0 < D)(lp:0 < lam)(J:ℕ):
    ∃α X:ℝ,0 < α ∧ 1≤X ∧ ∀x:ℝ,X≤x → ∃j:ℕ,J≤j ∧
      K*((2:ℝ)^(2*j+1)+1)≤lam*x ∧ D*q^j*(x^α+1)≤lam:=by
  have cont:Continuous (fun a:ℝ=>q*(4:ℝ)^a):=by fun_prop
  have ev:∀ᶠ a:ℝ in 𝓝 0,q*(4:ℝ)^a < 1:=cont.continuousAt.eventually_lt_const (by simpa using qs)
  have er:∀ᶠ a:ℝ in 𝓝[>] 0,q*(4:ℝ)^a < 1:=ev.filter_mono nhdsWithin_le_nhds
  obtain ⟨α,small,ap⟩:=(er.and self_mem_nhdsWithin).exists
  change 0 < α at ap
  let H:=max 1 (3*K/lam)
  have h1:1≤H:=le_max_left _ _
  have hp:0 < H:=by linarith
  have hk:3*K≤lam*H:=by
    have b:3*K/lam≤H:=le_max_right _ _
    exact (div_le_iff₀ lp).mp b |>.trans_eq (mul_comm _ _)
  have prod:0≤q*(4:ℝ)^α:=mul_nonneg qp.le (Real.rpow_nonneg (by norm_num) _)
  have lim₁:=tendsto_pow_atTop_nhds_zero_of_lt_one prod small
  have lim₂:=tendsto_pow_atTop_nhds_zero_of_lt_one qp.le qs
  let E:=D*(4*H)^α
  have lim:Tendsto (fun j:ℕ=>E*(q*(4:ℝ)^α)^j+D*q^j) atTop (𝓝 0):=by
    simpa only [mul_zero,add_zero] using (lim₁.const_mul E).add (lim₂.const_mul D)
  obtain ⟨j₀,tiny⟩:=eventually_atTop.mp (lim (gt_mem_nhds lp))
  let j₁:=max J j₀
  let X:=H*4^j₁
  have XH:H≤X:=le_mul_of_one_le_right hp.le (one_le_pow₀ (by norm_num))
  refine ⟨α,X,ap,h1.trans XH,?_⟩
  intro x hx
  obtain ⟨j,lo,hi⟩:=exists_nat_pow_near (show 1≤x/H from (one_le_div hp).mpr (XH.trans hx)) (show 1 < (4:ℝ) by norm_num)
  have a:H*4^j≤x:=by simpa only [mul_comm H] using (le_div_iff₀ hp).mp lo
  have b:x < (4*H)*4^j:=by have t:=(div_lt_iff₀ hp).mp hi;rw [pow_succ] at t;linarith
  have jj:j₁≤j:=by
    by_contra! fail
    have v:(4:ℝ)^(j+1)≤4^j₁:=pow_le_pow_right₀ (by norm_num) (by omega)
    have low:(4:ℝ)^j₁≤x/H:=(le_div_iff₀ hp).mpr (by simpa only [X,mul_comm H] using hx)
    exact (not_lt_of_ge (v.trans low)) hi
  have fj:1≤(4:ℝ)^j:=one_le_pow₀ (by norm_num)
  have eq:(2:ℝ)^(2*j+1)=2*4^j:=by rw [pow_succ,pow_mul];norm_num;ring
  refine ⟨j,(le_max_left _ _).trans jj,?_,?_⟩
  · rw [eq]
    have r:K*(2*4^j+1)≤3*K*4^j:=by nlinarith [mul_le_mul_of_nonneg_left fj kp.le]
    exact r.trans ((mul_le_mul_of_nonneg_right hk (by positivity)).trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left a lp.le))
  have xp:0≤x:=hp.le.trans (XH.trans hx)
  have powbd:=Real.rpow_le_rpow xp b.le ap.le
  have eqpow:((4:ℝ)^j)^α=((4:ℝ)^α)^j:=by
    rw [←Real.rpow_natCast (4:ℝ) j,←Real.rpow_mul (by norm_num),mul_comm,Real.rpow_mul (by norm_num),Real.rpow_natCast]
  rw [Real.mul_rpow (by positivity : 0≤4*H) (by positivity : 0≤(4:ℝ)^j),eqpow] at powbd
  have e:=tiny j ((le_max_right _ _).trans jj)
  have fac:0≤D*q^j:=by positivity
  calc
    _ ≤ D*q^j*((4*H)^α*((4:ℝ)^α)^j+1):=mul_le_mul_of_nonneg_left (add_le_add_left powbd _) fac
    _ = E*(q*(4:ℝ)^α)^j+D*q^j:=by dsimp [E];rw [mul_pow];ring
    _ ≤ _:=e.le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.dyadic_scale_for_superlinear_aperture
