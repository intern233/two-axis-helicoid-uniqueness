import TwoAxisHelicoid.PaperRawQualitativeLogOrder
import TwoAxisHelicoid.PaperTwoIndependentRealMeromorphicProjectionsForceAllCoefficientsOfAPuncturedNullCurveToBeMeromorphic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Matrix
open scoped Topology Matrix

/-- The first two Taylor coefficients satisfy the null and orthogonality
relations when a common pole of the spatial primitive has degree at least
two. The first relation also holds for a simple pole. -/
theorem normalized_meromorphic_null_end_has_null_leading_term_and_orthogonal_next_coefficient
    (P f : Fin 3 → ℂ → ℂ) (m : ℕ) (hm : 0 < m)
    (af : ∀ j, AnalyticAt ℂ (f j) 0)
    (reg : ∀ j, ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ (P j) z)
    (rep : ∀ j, (fun z : ℂ => z^m*P j z) =ᶠ[𝓝[≠] (0:ℂ)] f j)
    (null : ∀ᶠ z in 𝓝[≠] (0:ℂ), ComplexNull (fun j => deriv (P j) z)) :
    ComplexNull (fun j => f j 0) ∧
      (1 < m → (fun j => f j 0) ⬝ᵥ (fun j => deriv (f j) 0)=0) := by
  let K := fun (j : Fin 3) (z : ℂ) => z * deriv (f j) z-(m:ℂ)*f j z
  have coeff (j : Fin 3) : (fun z : ℂ => z^(m+1)*deriv (P j) z) =ᶠ[𝓝[≠] (0:ℂ)] K j := by
    filter_upwards [punctured_germ_eventually_local (rep j),reg j,rep j] with z germ d eq
    have dd := ((hasDerivAt_pow m z).mul d.hasDerivAt).congr_of_eventuallyEq germ.symm
    have derivEq := dd.deriv
    change z^(m+1)*deriv (P j) z=z*deriv (f j) z-(m:ℂ)*f j z
    rw [derivEq,←eq,pow_succ]
    have ee : z*z^(m-1)=z^m := by rw [←pow_succ',Nat.sub_add_cancel hm]
    linear_combination -((m:ℂ)*P j z)*ee
  let L := fun z : ℂ => K 0 z^2+K 1 z^2+K 2 z^2
  have aK (j : Fin 3) : AnalyticAt ℂ (K j) 0 :=
    (analyticAt_id.mul (af j).deriv).sub (analyticAt_const.mul (af j))
  have aL : AnalyticAt ℂ L 0 := (((aK 0).pow 2).add ((aK 1).pow 2)).add ((aK 2).pow 2)
  have localL : L =ᶠ[𝓝[≠] (0:ℂ)] (fun _ => 0) := by
    filter_upwards [null,coeff 0,coeff 1,coeff 2] with z q e0 e1 e2
    change K 0 z^2+K 1 z^2+K 2 z^2=0
    rw [←e0,←e1,←e2]
    unfold ComplexNull at q
    linear_combination (z^(m+1))^2*q
  have all : L =ᶠ[𝓝 (0:ℂ)] (fun _ => 0) :=
    (aL.frequently_eq_iff_eventually_eq analyticAt_const).mp localL.frequently
  have dat (j : Fin 3) : HasDerivAt (K j) ((1-(m:ℂ))*deriv (f j) 0) 0 := by
    convert ((hasDerivAt_id (0:ℂ)).mul (af j).deriv.differentiableAt.hasDerivAt).sub
      ((af j).differentiableAt.hasDerivAt.const_mul (m:ℂ)) using 1
    · rfl
    · simp only [id_eq,zero_mul,add_zero,one_mul]
      ring
  have c0 := all.self_of_nhds
  change K 0 0^2+K 1 0^2+K 2 0^2=0 at c0
  simp only [K,zero_mul,zero_sub,neg_sq,mul_pow] at c0
  have non : (m:ℂ)≠0 := Nat.cast_ne_zero.mpr hm.ne'
  constructor
  · change f 0 0 ^ 2+f 1 0 ^ 2+f 2 0 ^ 2=0
    apply (mul_left_cancel₀ (pow_ne_zero 2 non))
    simpa only [mul_add,mul_zero] using c0
  · intro many
    have d := (((dat 0).pow 2).add ((dat 1).pow 2)).add ((dat 2).pow 2)
    have dz := (d.congr_of_eventuallyEq all.symm).unique (hasDerivAt_const (0:ℂ) (0:ℂ))
    simp only [K,zero_mul,zero_sub] at dz
    have nz : (2:ℂ)*m*((m:ℂ)-1)≠0 := by
      have neq : (m:ℂ)≠1 := by exact_mod_cast (by omega : m≠1)
      exact mul_ne_zero (mul_ne_zero (by norm_num) non) (sub_ne_zero.mpr neq)
    apply (mul_left_cancel₀ nz)
    rw [vec3_dotProduct,mul_zero]
    linear_combination dz

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.normalized_meromorphic_null_end_has_null_leading_term_and_orthogonal_next_coefficient
