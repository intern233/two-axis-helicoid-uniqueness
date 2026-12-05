import TwoAxisHelicoid.PaperTwoIndependentRealMeromorphicProjectionsForceAllCoefficientsOfAPuncturedNullCurveToBeMeromorphic
import TwoAxisHelicoid.PaperActualChartWeierstrass
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Matrix Function
open scoped Topology Matrix ComplexConjugate
private theorem cofactor (a b p : Fin 3 → ℝ) (j : Fin 3) :
    ((a ⨯₃ b) ⬝ᵥ (a ⨯₃ b))*p j=(b ⨯₃ (a ⨯₃ b)) j*(a ⬝ᵥ p)+
    ((a ⨯₃ b) ⨯₃ a) j*(b ⬝ᵥ p)+(a ⨯₃ b) j*((a ⨯₃ b) ⬝ᵥ p) := by
  have cases:j=0 ∨ j=1 ∨ j=2:=by omega
  rcases cases with h|h|h <;> subst j <;> simp_rw [cross_apply,vec3_dotProduct] <;> dsimp only [Matrix.cons_val] <;> ring

/-- A nonzero null vector defines an actual spatial normal and a complex
horizontal projection which, together with that signed normal height, recovers
the three physical coordinates. -/
theorem a_nonzero_null_leading_vector_has_an_injective_real_normal_frame
    (a : Fin 3 → ℂ) (nil : ComplexNull a) (nz : a≠0) :
    ∃ w : Fin 3 → ℝ, w≠0 ∧ (fun j => (w j:ℂ)) ⬝ᵥ a=0 ∧
      Injective (fun x : Fin 3 → ℝ => ((2:ℂ)*((fun j => conj (a j)) ⬝ᵥ (fun j => (x j:ℂ))),w ⬝ᵥ x)) := by
  let b := fun j => (a j).re
  let c := fun j => (a j).im
  let w := b ⨯₃ c
  obtain ⟨size,orth⟩ := complexNull_real_identities nil
  have sums : b ⬝ᵥ b=nullMetric a ∧ c ⬝ᵥ c=nullMetric a ∧ b ⬝ᵥ c=0 := by
    simp only [b,c,vec3_dotProduct,←sq]
    exact ⟨rfl,size.symm,orth⟩
  have p := nullMetric_pos nil nz
  have pp : 0 < w ⬝ᵥ w := by
    rw [show w=b ⨯₃ c from rfl,cross_dot_cross,sums.1,sums.2.1,sums.2.2,zero_mul,sub_zero]
    positivity
  have wn : w≠0 := by intro e; simp [e] at pp
  refine ⟨w,wn,?_,?_⟩
  · have rb : w ⬝ᵥ b=0 := (dotProduct_comm _ _).trans (dot_self_cross b c)
    have rc : w ⬝ᵥ c=0 := (dotProduct_comm _ _).trans (dot_cross_self b c)
    apply Complex.ext
    · simpa [vec3_dotProduct,b] using rb
    · simpa [vec3_dotProduct,c] using rc
  · intro x y e
    have eq := mul_left_cancel₀ (by norm_num : (2:ℂ)≠0) (congrArg Prod.fst e)
    have rb : b ⬝ᵥ x=b ⬝ᵥ y := by
      simpa [b,vec3_dotProduct] using congrArg Complex.re eq
    have rc : c ⬝ᵥ x=c ⬝ᵥ y := by
      have im := congrArg Complex.im eq
      simp [vec3_dotProduct] at im
      change _ ⬝ᵥ _ = _ ⬝ᵥ _
      simp only [c,vec3_dotProduct]
      linear_combination -im
    have wv : w ⬝ᵥ x=w ⬝ᵥ y := congrArg Prod.snd e
    funext j
    apply mul_left_cancel₀ pp.ne'
    simpa only [cofactor b c x j,cofactor b c y j,rb,rc,wv] using
      (show (w ⬝ᵥ w)*x j=(w ⬝ᵥ w)*y j by
        rw [show w=b ⨯₃ c from rfl,cofactor,cofactor,rb,rc,wv])

theorem null_frame_complex_projection_of_real_parts (a v : Fin 3 → ℂ) :
    (2:ℂ)*((fun j => conj (a j)) ⬝ᵥ (fun j => ((v j).re:ℂ)))=
      (fun j => conj (a j)) ⬝ᵥ v + conj (a ⬝ᵥ v) := by
  rw [vec3_dotProduct,vec3_dotProduct,vec3_dotProduct]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_nonzero_null_leading_vector_has_an_injective_real_normal_frame
#print axioms TwoAxisHelicoid.Paper.null_frame_complex_projection_of_real_parts
