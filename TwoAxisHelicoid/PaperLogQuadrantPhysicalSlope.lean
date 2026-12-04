import TwoAxisHelicoid.PaperQuadrantLogEmbedding
import TwoAxisHelicoid.PaperConformalLeafProjectionNorm

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Topology Metric
open scoped Topology

/-- Coordinates on the closed log quadrant, extended continuously to
the plane by fixing each exterior coordinate at its boundary value. -/
def closedLogQuadrantCoordinates (k:ℝ)(z:ℂ):Ici (0:ℝ)×Ici (0:ℝ):=
  (⟨max 0 z.re,show (0:ℝ) ≤ max 0 _ from le_max_left _ _⟩,⟨max 0 (z.im/k),show (0:ℝ) ≤ max 0 _ from le_max_left _ _⟩)

theorem closedLogQuadrantCoordinates_continuous (k:ℝ):Continuous (closedLogQuadrantCoordinates k):=
  ((continuous_const.max continuous_re).subtype_mk _).prodMk
    ((continuous_const.max (continuous_im.div_const k)).subtype_mk _)

theorem closedLogQuadrantCoordinates_linear {k:ℝ}(kn:k≠0){z:ℂ}(x:0≤z.re)(y:0≤z.im/k):
    let a:=closedLogQuadrantCoordinates k z
    ((a.1:ℝ):ℂ)+((k*(a.2:ℝ):ℝ):ℂ)*I=z:=by
  change ((max 0 z.re:ℝ):ℂ)+((k*max 0 (z.im/k):ℝ):ℂ)*I=z
  rw [max_eq_right x,max_eq_right y,show k*(z.im/k)=z.im by field_simp,Complex.re_add_im]

/-- For an exact logarithmic projection, the small physical tangent
tilt implies an arbitrarily small logarithmic derivative of the
height in the ordinary log-plane metric. -/
theorem log_sheet_physical_height_direction_bound
    (P:E3→L[ℝ]ℂ)(T:E3→L[ℝ]ℝ)(np:∀v,‖P v‖≤‖v‖)
    (split:∀v,‖v‖≤‖P v‖+|T v|){y u:E3}{w:ℂ}{d:ℝ}(dp:0≤d)
    (hp:0<T y)(yn:y≠0)(low:2*d*T y≤‖y‖)
    (tilt:‖y‖*|T u|≤d*T y*‖u‖)
    (cp:‖P u‖=‖P y‖*‖w‖):|T u|≤2*d*T y*‖w‖:=by
  have ub:=split u
  rw [cp] at ub
  have n:‖P y‖*‖w‖≤‖y‖*‖w‖:=mul_le_mul_of_nonneg_right (np y) (norm_nonneg _)
  have prod:=mul_le_mul_of_nonneg_left (show ‖u‖≤‖y‖*‖w‖+|T u| by linarith) (mul_nonneg dp hp.le)
  have half:=mul_le_mul_of_nonneg_right low (abs_nonneg (T u))
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr yn)
  nlinarith

/-- A sublinearly growing sheet stays in one fixed low cone at every
outward radius. -/
theorem sublinear_log_height_stays_in_cone {t β e R δ h:ℝ}(tn:0≤t)(bl:β≤1)(rp:0<R)(dp:0<δ)
    (eSmall:e≤δ*R/Real.exp β)(height:h<e*Real.exp (β*(t+1))):
    h<δ*(Real.exp t*R):=by
  have b:Real.exp (β*t)≤Real.exp t:=Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right bl tn])
  rw [mul_add,mul_one,Real.exp_add] at height
  have coef: e*Real.exp β≤δ*R:=(le_div_iff₀ (Real.exp_pos _)).mp eSmall
  calc
    _<e*(Real.exp (β*t)*Real.exp β):=height
    _=(e*Real.exp β)*Real.exp (β*t):=by ring
    _≤(δ*R)*Real.exp t:=mul_le_mul coef b (Real.exp_pos _).le (mul_nonneg dp.le rp.le)
    _=_:=by ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.closedLogQuadrantCoordinates_continuous
#print axioms TwoAxisHelicoid.Paper.closedLogQuadrantCoordinates_linear
#print axioms TwoAxisHelicoid.Paper.log_sheet_physical_height_direction_bound
#print axioms TwoAxisHelicoid.Paper.sublinear_log_height_stays_in_cone
