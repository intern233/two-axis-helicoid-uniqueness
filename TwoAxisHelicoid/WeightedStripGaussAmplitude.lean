module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

public section

namespace TwoAxisHelicoid
open Complex Filter Topology

/-- The analytic amplitude after separating the real exponential and the
integer power on all parallel height rays. The arguments are reciprocal
ray parameter and physical height, in that order. -/
noncomputable def weightedStripGaussAmplitude (m : ℤ) (c v : ℂ) (B : ℂ → ℂ) (s : ℝ × ℝ) : ℂ :=
  let a := v+(s.2:ℂ)*(s.1:ℂ)
  a^m*exp (c*(s.2:ℂ))*B ((s.1:ℂ)/a)

/-- The leading amplitude on a whole height slab has a nonzero
continuous extension to reciprocal infinity at each height. -/
theorem weighted_strip_gauss_amplitude_regular (m : ℤ) (c : ℂ) {v : ℂ} (vn : v≠0)
    {B : ℂ → ℂ} (cb : ContinuousAt B 0) (bn : B 0≠0) (x : ℝ) :
    ContinuousAt (weightedStripGaussAmplitude m c v B) (0,x) ∧
      weightedStripGaussAmplitude m c v B (0,x)=v^m*exp (c*(x:ℂ))*B 0 ∧
      weightedStripGaussAmplitude m c v B (0,x)≠0 := by
  let a (s : ℝ × ℝ) := v+(s.2:ℂ)*(s.1:ℂ)
  have a0 : a (0,x)=v := by simp [a]
  have ca : Continuous a := continuous_const.add ((continuous_ofReal.comp continuous_snd).mul
    (continuous_ofReal.comp continuous_fst))
  have na : a (0,x)≠0 := a0 ▸ vn
  have q : ContinuousAt (fun s : ℝ × ℝ => (s.1:ℂ)/a s) (0,x) :=
    (continuous_ofReal.comp continuous_fst).continuousAt.div ca.continuousAt na
  have b : ContinuousAt B ((((0,x):ℝ × ℝ).1:ℂ)/a (0,x)) := by simpa using cb
  have ex : Continuous (fun s : ℝ × ℝ => exp (c*(s.2:ℂ))) :=
    continuous_exp.comp (continuous_const.mul (continuous_ofReal.comp continuous_snd))
  have value : weightedStripGaussAmplitude m c v B (0,x)=v^m*exp (c*(x:ℂ))*B 0 := by
    simp [weightedStripGaussAmplitude]
  exact ⟨((ca.continuousAt.zpow₀ m (Or.inl na)).mul ex.continuousAt).mul (b.comp (f:=fun s : ℝ × ℝ => (s.1:ℂ)/a s) q),
    value,fun zero => (mul_ne_zero (mul_ne_zero (zpow_ne_zero m vn) (exp_ne_zero _)) bn) (value.symm.trans zero)⟩

/-- Exact factorization along each translated parameter ray, valid for
every integer power. The factor carrying exponential growth is real
provided the ray direction makes the linear exponent real. -/
theorem weighted_strip_gauss_factor (m : ℤ) (c v : ℂ) {ρ : ℝ} (realDirection : c*v=(ρ:ℂ))
    (B : ℂ → ℂ) (x t : ℝ) (positive : 0<t) :
    let w := (x:ℂ)+(t:ℂ)*v
    w^m*exp (c*w)*B w⁻¹=(↑(t^m*Real.exp (ρ*t)):ℂ)*weightedStripGaussAmplitude m c v B (t⁻¹,x) := by
  intro w
  let a := v+(x:ℂ)*((t:ℂ)⁻¹)
  have nt : (t:ℂ)≠0 := ofReal_ne_zero.mpr positive.ne'
  have splitw : w=(t:ℂ)*a := by dsimp [a,w]; field_simp [nt]; ring
  have arg : c*w=c*(x:ℂ)+((ρ*t:ℝ):ℂ) := by
    change c*((x:ℂ)+(t:ℂ)*v)=_
    rw [ofReal_mul,←realDirection]
    ring
  have reciprocal : w⁻¹=((t:ℂ)⁻¹)/a := by rw [splitw,mul_inv_rev,div_eq_mul_inv,mul_comm]
  change w^m*exp (c*w)*B w⁻¹=_
  rw [arg,exp_add,reciprocal,splitw,mul_zpow]
  simp only [weightedStripGaussAmplitude,ofReal_inv,ofReal_mul,ofReal_zpow,ofReal_exp]
  change ((t:ℂ)^m*a^m)*(exp (c*(x:ℂ))*exp ((ρ:ℂ)*(t:ℂ)))*B ((t:ℂ)⁻¹/a)=
    ((t:ℂ)^m*exp ((ρ:ℂ)*(t:ℂ)))*(a^m*exp (c*(x:ℂ))*B ((t:ℂ)⁻¹/a))
  ring

end TwoAxisHelicoid
