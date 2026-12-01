import TwoAxisHelicoid.PaperHeightHodgeDifferential
import TwoAxisHelicoid.PaperGaussSphereTransformations

/-! Literal height-form pullbacks for the actual ambient rotations in
Lemma 2.5(3). The forms use the induced tangent Hodge star, and the
pullbacks use the true Fréchet derivatives of the rotation maps. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex
open scoped ComplexConjugate

def paperVerticalRotationDerivative (q : ℂ) : E3 →L[ℝ] E3 :=
  ({ toFun := gaussVerticalRotation q
     map_add' x y := by apply PiLp.ext;intro j;fin_cases j <;> simp [gaussVerticalRotation] <;> ring
     map_smul' a x := by apply PiLp.ext;intro j;fin_cases j <;> simp [gaussVerticalRotation] <;> ring } :
     E3 →ₗ[ℝ] E3).toContinuousLinearMap

def paperHorizontalRotationDerivative : E3 →L[ℝ] E3 :=
  ({ toFun := gaussHorizontalRotation
     map_add' x y := by apply PiLp.ext;intro j;fin_cases j <;> simp [gaussHorizontalRotation,add_comm]
     map_smul' a x := by apply PiLp.ext;intro j;fin_cases j <;> simp [gaussHorizontalRotation] } :
     E3 →ₗ[ℝ] E3).toContinuousLinearMap

theorem gaussVerticalRotation_hasFDerivAt (q : ℂ) (x : E3) :
    HasFDerivAt (gaussVerticalRotation q) (paperVerticalRotationDerivative q) x :=
  (paperVerticalRotationDerivative q).hasFDerivAt

theorem gaussHorizontalRotation_hasFDerivAt (x : E3) :
    HasFDerivAt gaussHorizontalRotation paperHorizontalRotationDerivative x :=
  paperHorizontalRotationDerivative.hasFDerivAt

theorem heightDifferential_verticalRotation (q : ℂ) (hq : ‖q‖=1) (n v : E3) :
    paperHeightDifferentialAmbient (gaussVerticalRotation q n) (gaussVerticalRotation q v)=
      paperHeightDifferentialAmbient n v := by
  have hn : q.re^2+q.im^2=1 := by
    have h := Complex.normSq_eq_norm_sq q
    rw [hq] at h
    simpa only [Complex.normSq_apply,one_pow,pow_two,one_mul] using h
  have hc : (cross3 (gaussVerticalRotation q n) (gaussVerticalRotation q v)) 2=(cross3 n v) 2 := by
    simp [cross3,gaussVerticalRotation,cross_apply]
    linear_combination (n 0*v 1-n 1*v 0)*hn
  rw [paperHeightDifferentialAmbient_apply,paperHeightDifferentialAmbient_apply,hc]
  rfl

theorem heightDifferential_horizontalRotation (n v : E3) :
    paperHeightDifferentialAmbient (gaussHorizontalRotation n) (gaussHorizontalRotation v)=
      -paperHeightDifferentialAmbient n v := by
  have hc : (cross3 (gaussHorizontalRotation n) (gaussHorizontalRotation v)) 2= -(cross3 n v) 2 := by
    simp [cross3,gaussHorizontalRotation,cross_apply]
    ring
  rw [paperHeightDifferentialAmbient_apply,paperHeightDifferentialAmbient_apply,hc]
  change ((-v 2:ℝ):ℂ)-I*((-(cross3 n v) 2:ℝ):ℂ)= -((v 2:ℂ)-I*((cross3 n v) 2:ℂ))
  push_cast
  ring

/-- R*dh' = dh uses the actual derivative, at every point. -/
theorem heightDifferential_vertical_pullback (q : ℂ) (hq : ‖q‖=1) (n x : E3) :
    (paperHeightDifferentialAmbient (gaussVerticalRotation q n)).comp
      (fderiv ℝ (gaussVerticalRotation q) x)=paperHeightDifferentialAmbient n := by
  rw [(gaussVerticalRotation_hasFDerivAt q x).fderiv]
  ext v
  exact heightDifferential_verticalRotation q hq n v

/-- R*dh' = -dh for the actual half-turn (x₁,-x₂,-x₃). -/
theorem heightDifferential_horizontal_pullback (n x : E3) :
    (paperHeightDifferentialAmbient (gaussHorizontalRotation n)).comp
      (fderiv ℝ gaussHorizontalRotation x)= -paperHeightDifferentialAmbient n := by
  rw [(gaussHorizontalRotation_hasFDerivAt x).fderiv]
  ext v
  exact heightDifferential_horizontalRotation n v

theorem heightDifferential_positive_scale_pullback (c : ℝ) (n x : E3) :
    (paperHeightDifferentialAmbient n).comp
      (fderiv ℝ (fun y : E3 => c • y) x)=c • paperHeightDifferentialAmbient n := by
  have hd : HasFDerivAt (fun y : E3 => c • y) (c • ContinuousLinearMap.id ℝ E3) x :=
    (hasFDerivAt_id x).const_smul c
  rw [hd.fderiv]
  ext v
  change paperHeightDifferentialAmbient n (c • v)=c • paperHeightDifferentialAmbient n v
  exact map_smul _ c v

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.heightDifferential_vertical_pullback
#print axioms TwoAxisHelicoid.Paper.heightDifferential_horizontal_pullback
#print axioms TwoAxisHelicoid.Paper.heightDifferential_positive_scale_pullback
