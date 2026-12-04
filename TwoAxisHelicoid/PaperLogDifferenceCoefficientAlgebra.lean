import TwoAxisHelicoid.PaperLogSheetDifferenceEquation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff

/-- The exact drift coefficients are bounded by the product of the
slope and the lower-sheet Hessian plus a quadratic slope error. -/
theorem physical_difference_coefficients_size {u v:ℂ→ℝ}{z:ℂ}{P H:ℝ}(hp:0≤P)(_hh:0≤H)
    (uh:∀i,|parabolicD i u z|≤P)(vh:∀i,|parabolicD i v z|≤P)
    (hj:∀i j,|parabolicD i (parabolicD j v) z|≤H):
    (∀i j,|logSheetPrincipal u z i j-(if i=j then 1 else 0)|≤Real.exp (-2*z.re)*P^2) ∧
    (∀i,|logSheetDrift u v z i|≤Real.exp (-2*z.re)*(4*P*H+4*P^2)):=by
  let p:=parabolicD 0 u z
  let q:=parabolicD 1 u z
  let r:=parabolicD 0 v z
  let s:=parabolicD 1 v z
  let e:=Real.exp (-2*z.re)
  have ne:0≤e:=(Real.exp_pos _).le
  have p₀:|p|≤P:=uh 0
  have q₀:|q|≤P:=uh 1
  have r₀:|r|≤P:=vh 0
  have s₀:|s|≤P:=vh 1
  have times{a b:ℝ}(x:|a|≤P)(y:|b|≤P):|a*b|≤P^2:=by
    rw [abs_mul,pow_two];exact mul_le_mul x y (abs_nonneg _) hp
  have sq{a:ℝ}(x:|a|≤P):|a^2|≤P^2:=by rw [pow_two a];exact times x x
  have pr:|p+r|≤2*P:=(abs_add_le _ _).trans (by linarith)
  have qs:|q+s|≤2*P:=(abs_add_le _ _).trans (by linarith)
  let H₀:=parabolicD 0 (parabolicD 0 v) z
  let H₁:=parabolicD 1 (parabolicD 1 v) z
  let M:=parabolicD 0 (parabolicD 1 v) z+parabolicD 1 (parabolicD 0 v) z
  have hm:|M|≤2*H:=(abs_add_le _ _).trans (by linarith [hj 0 1,hj 1 0])
  have dif(a b c d:ℝ)(ab:|a|≤2*P)(cb:|b|≤H)(cc:|c|≤P)(cd:|d|≤2*H):|a*b-c*d|≤4*P*H:=by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    have ei:=mul_le_mul ab cb (abs_nonneg _) (by positivity : 0≤2*P)
    have ej:=mul_le_mul cc cd (abs_nonneg _) hp
    linarith
  have drift₀:|(p+r)*H₁-q*M|≤4*P*H:=dif _ _ _ _ pr (hj 1 1) q₀ hm
  have drift₁:|(q+s)*H₀-r*M|≤4*P*H:=dif _ _ _ _ qs (hj 0 0) r₀ hm
  have cubic:|p^2+p*r+r^2+q^2|≤4*P^2:=by
    apply (abs_add_le _ _).trans
    have t:=abs_add_le (p^2+p*r) (r^2)
    linarith [abs_add_le (p^2) (p*r),sq p₀,times p₀ r₀,sq r₀,sq q₀]
  have extra:|r*(q+s)|≤4*P^2:=by
    rw [abs_mul]
    have e₁:=mul_le_mul r₀ qs (abs_nonneg _) hp
    nlinarith [sq_nonneg P]
  constructor
  · intro i j
    fin_cases i <;> fin_cases j
    · change |1+e*q^2-(if (0:Fin 2)=0 then 1 else 0)|≤e*P^2
      rw [ite_eq_left rfl,add_sub_cancel_left,abs_mul,abs_of_nonneg ne]
      exact mul_le_mul_of_nonneg_left (sq q₀) ne
    · change |-e*p*q-(if (0:Fin 2)=1 then 1 else 0)|≤e*P^2
      rw [ite_eq_right (by decide),sub_zero]
      simpa only [←neg_mul,mul_assoc,abs_neg,abs_mul,abs_of_nonneg ne] using mul_le_mul_of_nonneg_left (times p₀ q₀) ne
    · change |-e*p*q-(if (1:Fin 2)=0 then 1 else 0)|≤e*P^2
      rw [ite_eq_right (by decide),sub_zero]
      simpa only [←neg_mul,mul_assoc,abs_neg,abs_mul,abs_of_nonneg ne] using mul_le_mul_of_nonneg_left (times p₀ q₀) ne
    · change |1+e*p^2-(if (1:Fin 2)=1 then 1 else 0)|≤e*P^2
      rw [ite_eq_left rfl,add_sub_cancel_left,abs_mul,abs_of_nonneg ne]
      exact mul_le_mul_of_nonneg_left (sq p₀) ne
  · intro i
    fin_cases i
    · change |e*((p+r)*H₁-q*M+(p^2+p*r+r^2+q^2))|≤e*(4*P*H+4*P^2)
      rw [abs_mul,abs_of_nonneg ne]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add drift₀ cubic)) ne
    · change |e*((q+s)*H₀-r*M+r*(q+s))|≤e*(4*P*H+4*P^2)
      rw [abs_mul,abs_of_nonneg ne]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add drift₁ extra)) ne
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_difference_coefficients_size
