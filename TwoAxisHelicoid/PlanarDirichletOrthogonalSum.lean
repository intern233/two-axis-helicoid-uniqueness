import TwoAxisHelicoid.PlanarDisjointEnergy

set_option autoImplicit false

namespace TwoAxisHelicoid
open Set MeasureTheory Function
open scoped ContDiff

/-- Orthogonality of the actual derivatives suffices for the Dirichlet
energy identity. The functions themselves may have nested supports. -/
theorem planar_dirichlet_orthogonal_sum {ι : Type*} [Fintype ι]
    {v : ι → ℝ × ℝ → ℝ}
    (smooth : ∀ i, ContDiff ℝ ∞ (v i)) (compact : ∀ i, HasCompactSupport (v i))
    (orthogonal : ∀ p w : ℝ × ℝ, Pairwise
      (fun i j => fderiv ℝ (v i) p w*fderiv ℝ (v j) p w=0)) (c : ι → ℝ) :
    planarQuadraticEnergy (fun _ => 0) (fun p => ∑ i, c i*v i p)=
      ∑ i, c i^2*planarQuadraticEnergy (fun _ => 0) (v i) := by
  classical
  have derivative (p w : ℝ × ℝ) : fderiv ℝ (fun q => ∑ i, c i*v i q) p w=
      ∑ i, c i*fderiv ℝ (v i) p w := by
    have hd := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      (((smooth i).differentiable (by simp)) p).hasFDerivAt.const_smul (c i))
    have he := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L w) hd.fderiv
    simpa [Pi.smul_apply,smul_eq_mul] using! he
  have squared (p w : ℝ × ℝ) :
      (∑ i, c i*fderiv ℝ (v i) p w)^2=∑ i, c i^2*(fderiv ℝ (v i) p w)^2 := by
    rw [sum_sq_of_pairwise_products_zero (fun i => c i*fderiv ℝ (v i) p w) (by
      intro i j hij
      calc
        _=c i*c j*(fderiv ℝ (v i) p w*fderiv ℝ (v j) p w) := by ring
        _=0 := by rw [orthogonal p w hij,mul_zero])]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold planarQuadraticEnergy
  simp_rw [zero_mul,sub_zero,derivative,squared,←Finset.sum_add_distrib]
  rw [integral_finsetSum Finset.univ (fun i _ => by
    have integrable := ((smooth_compact_planar_derivative_square_integrable
      (smooth i) (compact i) (1,0)).add
      (smooth_compact_planar_derivative_square_integrable (smooth i) (compact i) (0,1))).const_mul (c i^2)
    convert integrable using 1
    funext p
    simp only [Pi.add_apply]
    ring)]
  apply Finset.sum_congr rfl
  intro i _
  rw [←integral_const_mul]
  congr 1
  funext p
  ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.planar_dirichlet_orthogonal_sum
