import TwoAxisHelicoid.PaperParabolicPotentialGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex Real

theorem parabolic_wedge_norm {z:ℂ} {α:ℝ} (xp:1≤z.re) (ap:0≤α) (side:|z.im|≤z.re^(1+α)):
    1≤‖z‖ ∧ ‖z‖≤2*z.re^(1+α):=by
  have re:z.re≤z.re^(1+α):=by
    calc z.re=z.re^(1:ℝ):=(Real.rpow_one _).symm
         _≤_:=Real.rpow_le_rpow_of_exponent_le xp (by linarith)
  refine ⟨xp.trans ((le_abs_self _).trans (Complex.abs_re_le_norm z)),?_⟩
  have h:=Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg (by linarith)] at h;linarith

theorem parabolic_absorb_positive_power (e:ParabolicPotential) {α C c k P:ℝ}
    (ap:0≤α) (Cp:0≤C) (cp:0<c) (kp:0<k) (Pp:0≤P):
    ∀ᶠ x:ℝ in atTop,∀z:ℂ,z.re=x→|z.im|≤x^(1+α)→
      C*Real.exp (-c*x)*|e.eval z|≤k*parabolicRad (-P) z:=by
  obtain ⟨D,Dp,N,bound⟩:=e.polynomial_growth
  let s:ℝ:=(N:ℝ)+P
  have sp:0≤s:=add_nonneg (Nat.cast_nonneg _) Pp
  let K:=C*D*(2:ℝ)^s
  have tend:Tendsto (fun x:ℝ=>K*(x^((1+α)*s)*Real.exp (-c*x))) atTop (𝓝 (K*0)):=
    tendsto_const_nhds.mul (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ cp)
  rw [mul_zero] at tend
  filter_upwards [eventually_ge_atTop (1:ℝ),tend.eventually_le_const kp] with x xp small
  intro z zr side
  have width:=parabolic_wedge_norm (z:=z) (zr ▸ xp) ap (zr ▸ side)
  have rp:0<‖z‖:=zero_lt_one.trans_le width.1
  have xn:0≤x:=zero_le_one.trans xp
  have rd:‖z‖^s≤(2:ℝ)^s*x^((1+α)*s):=by
    calc ‖z‖^s≤(2*x^(1+α))^s:=Real.rpow_le_rpow rp.le (zr ▸ width.2) sp
         _=_:=by rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Real.rpow_nonneg xn _),←Real.rpow_mul xn]
  have comb:‖z‖^N*‖z‖^P=‖z‖^s:=by rw [←Real.rpow_natCast,←Real.rpow_add rp]
  rw [parabolicRad_norm,Real.rpow_neg rp.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos rp _)]
  calc C*Real.exp (-c*x)*|e.eval z| *‖z‖^P≤C*Real.exp (-c*x)*(D*‖z‖^N)*‖z‖^P:=by
         gcongr;exact bound z width.1
       _=C*D*Real.exp (-c*x)*‖z‖^s:=by rw [←comb];ring
       _≤C*D*Real.exp (-c*x)*((2:ℝ)^s*x^((1+α)*s)):=mul_le_mul_of_nonneg_left rd (by positivity)
       _=K*(x^((1+α)*s)*Real.exp (-c*x)):=by dsimp [K];ring
       _≤k:=small
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.parabolic_absorb_positive_power
