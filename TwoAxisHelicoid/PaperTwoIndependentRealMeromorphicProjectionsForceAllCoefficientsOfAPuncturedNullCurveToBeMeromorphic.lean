import TwoAxisHelicoid.PaperAComplexPuncturedAnalyticFunctionWithMeromorphicSquareExtendsMeromorphically
import TwoAxisHelicoid.NullGaussAlgebra
import Mathlib.LinearAlgebra.CrossProduct
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex Matrix
open scoped Topology Matrix
set_option maxHeartbeats 1600000
private theorem crossSquare (a b p:Fin 3→ℂ):
    ((a ⨯₃ b) ⬝ᵥ p)^2=((a ⨯₃ b) ⬝ᵥ (a ⨯₃ b))*(p ⬝ᵥ p)-
      (b ⬝ᵥ b)*(a ⬝ᵥ p)^2+2*(a ⬝ᵥ b)*(a ⬝ᵥ p)*(b ⬝ᵥ p)-(a ⬝ᵥ a)*(b ⬝ᵥ p)^2:=by
  simp_rw [cross_apply,vec3_dotProduct]
  dsimp only [Matrix.cons_val]
  ring
private theorem frameCofactor (a b p:Fin 3→ℂ)(j:Fin 3):
    ((a ⨯₃ b) ⬝ᵥ (a ⨯₃ b))*p j=(b ⨯₃ (a ⨯₃ b)) j*(a ⬝ᵥ p)+
    ((a ⨯₃ b) ⨯₃ a) j*(b ⬝ᵥ p)+(a ⨯₃ b) j*((a ⨯₃ b) ⬝ᵥ p):=by
  have cases:j=0 ∨ j=1 ∨ j=2:=by omega
  rcases cases with h|h|h <;> subst j <;> simp_rw [cross_apply,vec3_dotProduct] <;> dsimp only [Matrix.cons_val] <;> ring

/-- Two independent real linear measurements determining meromorphic
punctured germs force the entire holomorphic null vector to be
meromorphic. This uses the bilinear null relation, including when a
measured direction vanishes identically. -/
theorem two_independent_real_meromorphic_projections_of_a_holomorphic_null_curve_force_all_coordinates
    {P:ℂ→Fin 3→ℂ}
    (diff:∀ᶠ z in 𝓝[≠](0:ℂ),∀j,DifferentiableAt ℂ (fun w=>P w j) z)
    (nil:∀ᶠ z in 𝓝[≠](0:ℂ),ComplexNull (P z))
    (a b:Fin 3→ℝ)(ind:crossProduct a b≠0)
    (ma:MeromorphicAt (fun z=>(fun j=>(a j:ℂ)) ⬝ᵥ P z) 0)
    (mb:MeromorphicAt (fun z=>(fun j=>(b j:ℂ)) ⬝ᵥ P z) 0):
    ∀j,MeromorphicAt (fun z=>P z j) 0:=by
  let A:=fun j=>(a j:ℂ)
  let B:=fun j=>(b j:ℂ)
  let C:=A ⨯₃ B
  let u:=fun z=>A ⬝ᵥ P z
  let v:=fun z=>B ⬝ᵥ P z
  let w:=fun z=>C ⬝ᵥ P z
  change MeromorphicAt u 0 at ma
  change MeromorphicAt v 0 at mb
  have castC(j:Fin 3):C j=((crossProduct a b j:ℝ):ℂ):=by
    fin_cases j <;> simp [C,A,B,cross_apply]
  have dn:C ⬝ᵥ C≠0:=by
    intro eq
    have real0:(crossProduct a b) ⬝ᵥ (crossProduct a b)=0:=by
      exact_mod_cast (by simpa only [vec3_dotProduct,castC,←Complex.ofReal_mul,←Complex.ofReal_add] using eq :
        (((crossProduct a b) ⬝ᵥ (crossProduct a b):ℝ):ℂ)=0)
    apply ind
    exact dotProduct_self_eq_zero.mp real0
  have mw:MeromorphicAt w 0:=by
    apply a_holomorphic_puncture_with_meromorphic_square_is_meromorphic
    · filter_upwards [diff] with z dz
      change DifferentiableAt ℂ (fun z=>∑j,C j*P z j) z
      exact DifferentiableAt.fun_sum (fun j _=>(dz j).const_mul (C j))
    · let t:=fun z=> -(B ⬝ᵥ B)*u z^2+(2*(A ⬝ᵥ B))*u z*v z-(A ⬝ᵥ A)*v z^2
      have mt:MeromorphicAt t 0:=(((MeromorphicAt.const _ 0).mul (ma.pow 2)).add
        (((MeromorphicAt.const _ 0).mul ma).mul mb)).sub ((MeromorphicAt.const _ 0).mul (mb.pow 2))
      apply mt.congr
      filter_upwards [nil] with z nz
      have dz:P z ⬝ᵥ P z=0:=by simpa only [ComplexNull,vec3_dotProduct,←sq] using nz
      have eq:=crossSquare A B (P z)
      rw [dz,mul_zero,zero_sub] at eq
      dsimp only [t,w,u,v,C]
      rw [eq]
      ring
  intro j
  let t:=fun z=>((B ⨯₃ C) j*u z+(C ⨯₃ A) j*v z+C j*w z)/(C ⬝ᵥ C)
  have mt:MeromorphicAt t 0:=((((MeromorphicAt.const _ 0).mul ma).add ((MeromorphicAt.const _ 0).mul mb)).add
    ((MeromorphicAt.const _ 0).mul mw)).div (MeromorphicAt.const _ 0)
  apply mt.congr (Eventually.of_forall fun z=>?_ )
  exact (div_eq_iff dn).mpr ((frameCofactor A B (P z) j).symm.trans (mul_comm _ _))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_independent_real_meromorphic_projections_of_a_holomorphic_null_curve_force_all_coordinates
