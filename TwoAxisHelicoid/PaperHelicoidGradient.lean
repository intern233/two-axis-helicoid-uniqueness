import TwoAxisHelicoid.PaperHelicoidMetric
import TwoAxisHelicoid.PaperClassStatements

/-! The gradient in Definition-Lemma 2.2(2) is identified by its actual
Riesz pairing on the tangent plane induced by the helicoid immersion. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Real
open scoped RealInnerProductSpace

def helicoidParameterTangent (p : ℝ) (b v : ℝ × ℝ) : E3 :=
  v.1 • helicoidRadialVector b.2+v.2 • helicoidAngularVector p b.1 b.2

def helicoidGradientVector (p : ℝ) (u : ℝ × ℝ → ℝ) (b : ℝ × ℝ) : E3 :=
  fderiv ℝ u b (1,0) • helicoidRadialVector b.2+
    (fderiv ℝ u b (0,1)/(b.1^2+p^2)) • helicoidAngularVector p b.1 b.2

theorem helicoidParameterTangent_inner (p : ℝ) (b v w : ℝ × ℝ) :
    ⟪helicoidParameterTangent p b v,helicoidParameterTangent p b w⟫=
      v.1*w.1+(b.1^2+p^2)*v.2*w.2 := by
  obtain ⟨hR,hCross,hA⟩ := helicoidMap_partial_gram p b.1 b.2
  have hCross' : ⟪helicoidAngularVector p b.1 b.2,helicoidRadialVector b.2⟫=0 := by
    rw [real_inner_comm]
    exact hCross
  simp only [helicoidParameterTangent,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,hR,hCross,hCross',hA]
  ring

/-- The spatial vector represents the differential of u against every
actual tangent vector, rather than merely satisfying a named formula. -/
theorem helicoidGradientVector_pairing {p : ℝ} (hp : p≠0)
    (u : ℝ × ℝ → ℝ) (b v : ℝ × ℝ) :
    ⟪helicoidGradientVector p u b,helicoidParameterTangent p b v⟫=fderiv ℝ u b v := by
  have positive : 0<b.1^2+p^2 := by positivity
  have tangent : helicoidGradientVector p u b = helicoidParameterTangent p b
      (fderiv ℝ u b (1,0),fderiv ℝ u b (0,1)/(b.1^2+p^2)) := rfl
  rw [tangent,helicoidParameterTangent_inner]
  have decompose : v=v.1 • ((1,0):ℝ × ℝ)+v.2 • (0,1) := by ext <;> simp
  conv_rhs => rw [decompose,map_add,map_smul,map_smul]
  dsimp only [smul_eq_mul]
  field_simp

theorem helicoidGradientVector_norm_sq {p : ℝ} (hp : p≠0)
    (u : ℝ × ℝ → ℝ) (b : ℝ × ℝ) :
    ‖helicoidGradientVector p u b‖^2=
      (fderiv ℝ u b (1,0))^2+(fderiv ℝ u b (0,1))^2/(b.1^2+p^2) := by
  have positive : 0<b.1^2+p^2 := by positivity
  rw [← real_inner_self_eq_norm_sq]
  change ⟪helicoidParameterTangent p b
      (fderiv ℝ u b (1,0),fderiv ℝ u b (0,1)/(b.1^2+p^2)),
    helicoidParameterTangent p b
      (fderiv ℝ u b (1,0),fderiv ℝ u b (0,1)/(b.1^2+p^2))⟫=_
  rw [helicoidParameterTangent_inner]
  dsimp only
  field_simp

/-- The paper's explicit expression is the norm of the gradient for
the genuine induced metric. -/
theorem helicoidGradientVector_norm {p : ℝ} (hp : p≠0)
    (u : ℝ × ℝ → ℝ) (b : ℝ × ℝ) :
    ‖helicoidGradientVector p u b‖=helicoidGradNorm p u b := by
  rw [helicoidGradNorm,← helicoidGradientVector_norm_sq hp u b,Real.sqrt_sq (norm_nonneg _)]

/-- The Riesz representative is unique within the actual tangent plane. -/
theorem helicoidGradientVector_unique {p : ℝ} (hp : p≠0)
    (u : ℝ × ℝ → ℝ) (b w : ℝ × ℝ)
    (hw : ∀ v, ⟪helicoidParameterTangent p b w,helicoidParameterTangent p b v⟫=
      fderiv ℝ u b v) :
    helicoidParameterTangent p b w=helicoidGradientVector p u b := by
  have positive : 0<b.1^2+p^2 := by positivity
  have first := hw (1,0)
  have second := hw (0,1)
  rw [helicoidParameterTangent_inner] at first second
  simp only [mul_one,mul_zero,add_zero,zero_add] at first second
  have second' : w.2=fderiv ℝ u b (0,1)/(b.1^2+p^2) := by
    apply (eq_div_iff positive.ne').mpr
    simpa only [mul_comm] using second
  simp only [helicoidParameterTangent,helicoidGradientVector,first,second']

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.helicoidGradientVector_pairing
#print axioms TwoAxisHelicoid.Paper.helicoidGradientVector_norm
#print axioms TwoAxisHelicoid.Paper.helicoidGradientVector_unique
