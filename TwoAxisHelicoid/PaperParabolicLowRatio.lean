import TwoAxisHelicoid.PaperParabolicActualLeafJets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped RealInnerProductSpace

theorem parabolic_low_ratio {θ δ:ℝ} (tp:0<θ) (dp:0<δ):
    ∃T:ℝ, 0≤T ∧ ∀x:ℝ,T<x→0≤x ∧
      Real.exp (x/2)<θ*Real.exp x ∧ Real.exp (x/2)<δ*Real.exp x ∧
      Real.exp (x/2)<(1/2:ℝ)*Real.exp x:=by
  let r:=min θ (min δ (1/2))
  have rp:0<r:=lt_min tp (lt_min dp (by norm_num))
  refine ⟨max 0 (-2*Real.log r),le_max_left _ _,?_⟩
  intro x hx
  have h:Real.log r> -x/2:=by have:=lt_of_le_of_lt (le_max_right _ _) hx;linarith
  have hr:Real.exp (-(x/2))<r:=by rw [←Real.exp_log rp];apply Real.exp_lt_exp.mpr;linarith
  have e:=mul_lt_mul_of_pos_right hr (Real.exp_pos x)
  rw [←Real.exp_add,show -(x/2)+x=x/2 by ring] at e
  have use(κ:ℝ)(bd:r≤κ):Real.exp (x/2)<κ*Real.exp x:=e.trans_le (mul_le_mul_of_nonneg_right bd (Real.exp_pos x).le)
  exact ⟨((le_max_left _ _).trans hx.le),use θ (min_le_left _ _),use δ ((min_le_right _ _).trans (min_le_left _ _)),
    use _ ((min_le_right _ _).trans (min_le_right _ _))⟩

theorem parabolic_projected_tangent_lower (P:E3→L[ℝ]ℂ) (m y:E3) (yp:0<‖y‖) {k:ℝ}
    (split:∀v,‖v‖≤‖P v‖+|inner ℝ v m|)
    (low:inner ℝ y m< (1/2:ℝ)*‖y‖) (D:ℂ→L[ℝ]E3)
    (sl:∀v,‖y‖*|inner ℝ (D v) m|≤ inner ℝ y m*‖D v‖)
    (speed:∀v,k/2*‖v‖≤‖D v‖) (v:ℂ):
    k/4*‖v‖≤‖P (D v)‖:=by
  have h:‖y‖*|inner ℝ (D v) m|≤‖y‖*((1/2:ℝ)*‖D v‖):=by
    apply (sl v).trans
    calc
      _ ≤ ((1/2:ℝ)*‖y‖)*‖D v‖:=mul_le_mul_of_nonneg_right low.le (norm_nonneg _)
      _ = _:=by ring
  have w:=(le_of_mul_le_mul_left h yp)
  linarith [split (D v),speed v]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.parabolic_low_ratio
#print axioms TwoAxisHelicoid.Paper.parabolic_projected_tangent_lower
