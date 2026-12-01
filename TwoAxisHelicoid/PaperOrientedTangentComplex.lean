import TwoAxisHelicoid.PaperStandardStatements

/-! Multiplication by i for the actual induced oriented conformal tangent
plane agrees with cross product by the unit normal. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Matrix
open scoped RealInnerProductSpace
set_option maxHeartbeats 1000000

theorem cross3_add_right (n u v : E3) : cross3 n (u+v)=cross3 n u+cross3 n v := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [cross3,cross_apply] <;> ring

theorem cross3_smul_right (c : ℝ) (n u : E3) : cross3 n (c • u)=c • cross3 n u := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [cross3,cross_apply]

theorem cross3_smul_left (c : ℝ) (n u : E3) : cross3 (c • n) u=c • cross3 n u := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [cross3,cross_apply]

theorem cross3_norm_sq (u v : E3) :
    ‖cross3 u v‖^2=‖u‖^2*‖v‖^2-⟪u,v⟫^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,Fin.sum_univ_three]
  change ((u 1*v 2-u 2*v 1)^2+(u 2*v 0-u 0*v 2)^2+(u 0*v 1-u 1*v 0)^2)=_
  ring

theorem cross3_cross_left (u v w : E3) :
    cross3 (cross3 u v) w=⟪u,w⟫ • v-⟪v,w⟫ • u := by
  apply PiLp.ext
  intro j
  fin_cases j <;>
    simp [cross3,cross_apply,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three] <;> ring

theorem oriented_conformal_cross_complex {u v n : E3}
    (hn : ‖n‖=1) (huv : ⟪u,v⟫=0) (hlen : ‖u‖=‖v‖)
    {c : ℝ} (hc : 0<c) (hor : cross3 u v=c • n) :
    cross3 n u=v ∧ cross3 n v= -u := by
  have hsq := cross3_norm_sq u v
  rw [hor,norm_smul,hn,mul_one,Real.norm_eq_abs,sq_abs,← hlen,huv] at hsq
  have ceq : c=‖u‖^2 := (sq_eq_sq₀ hc.le (sq_nonneg _)).mp (by nlinarith only [hsq])
  have hvu : ⟪v,u⟫=0 := by rw [real_inner_comm];exact huv
  constructor
  · have h := cross3_cross_left u v u
    rw [hor,cross3_smul_left,hvu,zero_smul,sub_zero,
      real_inner_self_eq_norm_sq,← ceq] at h
    exact (smul_right_injective _ hc.ne') h
  · have h := cross3_cross_left u v v
    rw [hor,cross3_smul_left,huv,zero_smul,zero_sub,
      real_inner_self_eq_norm_sq,← hlen,← ceq,← smul_neg] at h
    exact (smul_right_injective _ hc.ne') h

theorem paper_real_linear_complex_expansion (D : ℂ →L[ℝ] E3) (z : ℂ) :
    D z=z.re • D 1+z.im • D I := by
  have hz : z=z.re • (1:ℂ)+z.im • I := by apply Complex.ext <;> simp
  conv_lhs => rw [hz,map_add,map_smul,map_smul]

/-- The orientation/metric premises are precisely those of an inverse
chart in IsComplexStructureOf, together with the genuine unit-normal property. -/
theorem oriented_conformal_tangent_complex (D : ℂ →L[ℝ] E3) {n : E3}
    (hn : ‖n‖=1) (horth : ⟪D 1,D I⟫=0) (hlen : ‖D 1‖=‖D I‖)
    (hor : ∃ c : ℝ,0<c ∧ cross3 (D 1) (D I)=c • n) (z : ℂ) :
    cross3 n (D z)=D (I*z) := by
  obtain ⟨c,hc,he⟩ := hor
  obtain ⟨hu,hv⟩ := oriented_conformal_cross_complex hn horth hlen hc he
  rw [paper_real_linear_complex_expansion D z,cross3_add_right,
    cross3_smul_right,cross3_smul_right,hu,hv,paper_real_linear_complex_expansion D (I*z)]
  simp only [Complex.I_mul_re,Complex.I_mul_im,smul_neg,neg_smul]
  abel

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.oriented_conformal_tangent_complex
