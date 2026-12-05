import TwoAxisHelicoid.PaperGraphFluxCubicError
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex
theorem the_full_directional_derivative_of_a_physical_conjugate_on_a_log_graph_is_the_rotated_height_differential_divided_by_its_area_factor (h φ:ℂ→L[ℝ]ℝ){W σ K:ℝ}(wp:1≤W)(sign:σ=1 ∨ σ= -1)
    (fx:W*φ 1= -σ*h I)(fy:W*φ I=σ*h 1)(bound:∀v:ℂ,|h v|≤K*‖v‖)(v:ℂ):
    W*φ v= -σ*h (I*v) ∧ |φ v|≤K*‖v‖:=by
  have de(v:ℂ):v=v.re • (1:ℂ)+v.im • I:=by apply Complex.ext <;> simp
  have rot:I*v=(-v.im) • (1:ℂ)+v.re • I:=by apply Complex.ext <;> simp
  have ev:φ v=v.re*φ 1+v.im*φ I:=by
    calc
      φ v=φ (v.re • (1:ℂ)+v.im • I):=congrArg φ (de v)
      _=_:=by rw [map_add,map_smul,map_smul];rfl
  have eh:h (I*v)= -v.im*h 1+v.re*h I:=by rw [rot,map_add,map_smul,map_smul];rfl
  have flow:W*φ v= -σ*h (I*v):=by rw [ev,eh];linear_combination v.re*fx+v.im*fy
  refine ⟨flow,?_⟩
  have mag:=congrArg abs flow
  have sr:|σ|=1:=by rcases sign with rfl|rfl <;> norm_num
  rw [abs_mul,abs_mul,abs_neg,sr,one_mul,abs_of_pos (zero_lt_one.trans_le wp)] at mag
  calc
    |φ v|≤W*|φ v|:=le_mul_of_one_le_left (abs_nonneg _) wp
    _=|h (I*v)|:=mag
    _≤K*‖I*v‖:=bound _
    _=K*‖v‖:=by rw [norm_mul,Complex.norm_I,one_mul]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_full_directional_derivative_of_a_physical_conjugate_on_a_log_graph_is_the_rotated_height_differential_divided_by_its_area_factor
