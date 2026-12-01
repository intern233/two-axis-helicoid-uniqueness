import TwoAxisHelicoid.PaperOrientedTangentComplex

/-! The genuine height covector and its Hodge rotation in the induced
oriented tangent plane, and the resulting complex-linear height differential.
The Hodge convention is characterized on every positively oriented orthonormal
basis; it is not assumed as an extra geometric premise. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex
open scoped ComplexConjugate RealInnerProductSpace
set_option maxHeartbeats 1000000

def paperNormalQuarterTurn (n : E3) : E3 →L[ℝ] E3 :=
  ({ toFun := cross3 n
     map_add' := cross3_add_right n
     map_smul' := fun c v => cross3_smul_right c n v } : E3 →ₗ[ℝ] E3).toContinuousLinearMap

/-- On tangent covectors, *α(v) = -α(N×v). The following theorem proves
its standard values on every positive orthonormal tangent basis. -/
def paperTangentHodge (n : E3) (α : E3 →L[ℝ] ℝ) : E3 →L[ℝ] ℝ :=
  -(α.comp (paperNormalQuarterTurn n))

theorem paperTangentHodge_oriented_basis (n u v : E3) (hn : ‖n‖=1)
    (hu : ‖u‖=1) (hv : ‖v‖=1) (horth : ⟪u,v⟫=0) (hori : cross3 u v=n)
    (α : E3 →L[ℝ] ℝ) :
    paperTangentHodge n α u= -α v ∧ paperTangentHodge n α v=α u := by
  obtain ⟨h1,h2⟩ := oriented_conformal_cross_complex hn horth (hu.trans hv.symm)
    (c:=1) zero_lt_one (by simpa using hori)
  change -α (cross3 n u)= -α v ∧ -α (cross3 n v)=α u
  rw [h1,h2,map_neg,neg_neg]
  exact ⟨rfl,rfl⟩

def paperHeightCovector : E3 →L[ℝ] ℝ :=
  ({ toFun v := v 2
     map_add' _ _ := rfl
     map_smul' _ _ := rfl } : E3 →ₗ[ℝ] ℝ).toContinuousLinearMap

def paperHeightDifferentialAmbient (n : E3) : E3 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp paperHeightCovector+
    I • (Complex.ofRealCLM.comp (paperTangentHodge n paperHeightCovector))

theorem paperHeightDifferentialAmbient_apply (n v : E3) :
    paperHeightDifferentialAmbient n v=(v 2 : ℂ)-I*((cross3 n v) 2 : ℂ) := by
  simp [paperHeightDifferentialAmbient,paperHeightCovector,paperTangentHodge,paperNormalQuarterTurn,
    sub_eq_add_neg]
  rfl

/-- Real part is the actual differential of the ambient height coordinate. -/
theorem paperHeightDifferentialAmbient_real (n v : E3) :
    (paperHeightDifferentialAmbient n v).re=v 2 := by
  rw [paperHeightDifferentialAmbient_apply]
  simp

def paperLocalHeightDifferential (D : ℂ →L[ℝ] E3) : ℂ →L[ℂ] ℂ :=
  (((D 1) 2 : ℂ)-I*((D I) 2 : ℂ)) • ContinuousLinearMap.id ℂ ℂ

/-- Pulling the true height-plus-Hodge-height form back by an oriented
conformal chart gives this actual complex-linear 1-form. -/
theorem paperHeightDifferential_local (D : ℂ →L[ℝ] E3) {n : E3}
    (hn : ‖n‖=1) (horth : ⟪D 1,D I⟫=0) (hlen : ‖D 1‖=‖D I‖)
    (hor : ∃ c : ℝ,0<c ∧ cross3 (D 1) (D I)=c • n) (z : ℂ) :
    paperHeightDifferentialAmbient n (D z)=paperLocalHeightDifferential D z := by
  rw [paperHeightDifferentialAmbient_apply,oriented_conformal_tangent_complex D hn horth hlen hor,
    paper_real_linear_complex_expansion D z,paper_real_linear_complex_expansion D (I*z)]
  apply Complex.ext <;>
    simp [paperLocalHeightDifferential,Complex.mul_re,Complex.mul_im] <;> ring

/-- Orientation reversal changes the Hodge star sign on the same real tangent plane. -/
theorem paperTangentHodge_opposite (n : E3) (α : E3 →L[ℝ] ℝ) :
    paperTangentHodge (-n) α= -paperTangentHodge n α := by
  ext v
  have he : cross3 (-n) v= -cross3 n v := by
    simpa only [neg_one_smul] using cross3_smul_left (-1) n v
  change -α (cross3 (-n) v)= -(-α (cross3 n v))
  rw [he,map_neg]

theorem paperHeightDifferential_opposite (n v : E3) :
    paperHeightDifferentialAmbient (-n) v=conj (paperHeightDifferentialAmbient n v) := by
  simp only [paperHeightDifferentialAmbient,paperTangentHodge_opposite,
    add_apply,ContinuousLinearMap.comp_apply,smul_apply,
    neg_apply,Complex.ofRealCLM_apply,smul_eq_mul,map_add,map_mul,conj_ofReal,conj_I]
  push_cast
  ring

theorem paperHeightDifferential_scale (c : ℝ) (n v : E3) :
    paperHeightDifferentialAmbient n (c • v)=(c:ℂ)*paperHeightDifferentialAmbient n v := by
  rw [map_smul]
  rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paperTangentHodge_oriented_basis
#print axioms TwoAxisHelicoid.Paper.paperHeightDifferential_local
#print axioms TwoAxisHelicoid.Paper.paperHeightDifferential_opposite
