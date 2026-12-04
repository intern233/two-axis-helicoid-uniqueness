import TwoAxisHelicoid.PaperRawNormalAxisOutwardSheets

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- Sublinear outward growth preserves any prescribed linear
low-height cone along the whole exponential radial lift. -/
theorem sublinear_outward_path_stays_in_low_cone {h H r δ t:ℝ}
    (hp:0≤h)(tp:0≤t)(lo:h<(δ/Real.exp 1)*r)
    (bd:H≤Real.exp ((1/2:ℝ)*(t+1))*h):
    H<δ*(Real.exp t*r):=by
  have ex:Real.exp ((1/2:ℝ)*(t+1))≤Real.exp t*Real.exp 1:=by
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have ar:Real.exp t*Real.exp 1>0:=by positivity
  calc
    H≤Real.exp ((1/2:ℝ)*(t+1))*h:=bd
    _≤(Real.exp t*Real.exp 1)*h:=mul_le_mul_of_nonneg_right ex hp
    _<(Real.exp t*Real.exp 1)*((δ/Real.exp 1)*r):=mul_lt_mul_of_pos_left lo ar
    _=δ*(Real.exp t*r):=by field_simp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.sublinear_outward_path_stays_in_low_cone
