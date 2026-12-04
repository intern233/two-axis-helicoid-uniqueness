import TwoAxisHelicoid.PaperPhysicalLogGraphFirstForm

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex

/-- The cubic slope error has an explicit exponential radial majorant
in logarithmic coordinates, integrable for any height growth exponent
less than two thirds. -/
theorem cubic_log_height_error_majorant (z:ℂ){R κ ε β h:ℝ}(rp:0<R)(kp:0<κ)(ep:0<ε)
    (hp:0≤h)(bound:h≤ε*Real.exp (β*(z.re+1))):
    (κ*h)^3/‖Complex.exp z*(R:ℂ)‖^2≤
      ((κ*ε)^3*Real.exp (3*β)/R^2)*Real.exp ((3*β-2)*z.re):=by
  have sp:0<(Real.exp z.re*R)^2:=by positivity
  rw [norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
  apply (div_le_iff₀ sp).mpr
  calc
    _≤(κ*(ε*Real.exp (β*(z.re+1))))^3:=pow_le_pow_left₀ (mul_nonneg kp.le hp) (mul_le_mul_of_nonneg_left bound kp.le) _
    _=((κ*ε)^3*Real.exp (3*β)/R^2*Real.exp ((3*β-2)*z.re))*(Real.exp z.re*R)^2:=by
      have eq:Real.exp (β*(z.re+1))^3=Real.exp (3*β)*Real.exp ((3*β-2)*z.re)*Real.exp z.re^2:=by
        rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add]
        congr 1
        norm_num
        ring
      rw [mul_pow κ,mul_pow ε,eq]
      field_simp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.cubic_log_height_error_majorant
