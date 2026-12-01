import TwoAxisHelicoid.PaperHelicoidGradient
import TwoAxisHelicoid.PaperHelicoidEmbedding

/-! The computed Gram and gradient formulas refer to the full actual
Fréchet derivative of the proper helicoid parametrization. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Real
open scoped ContDiff RealInnerProductSpace

theorem helicoidMap_fderiv_radial (p : ℝ) (b : ℝ × ℝ) :
    fderiv ℝ (helicoidMap p) b (1,0)=helicoidRadialVector b.2 := by
  have hd := (helicoidMap_contDiff p).differentiable (by simp)
  have h := (hd b).hasFDerivAt.comp_hasDerivAt b.1
    ((hasDerivAt_id b.1).prodMk (hasDerivAt_const b.1 b.2))
  exact h.unique (helicoidMap_radial_hasDerivAt p b.1 b.2)

theorem helicoidMap_fderiv_angular (p : ℝ) (b : ℝ × ℝ) :
    fderiv ℝ (helicoidMap p) b (0,1)=helicoidAngularVector p b.1 b.2 := by
  have hd := (helicoidMap_contDiff p).differentiable (by simp)
  have h := (hd b).hasFDerivAt.comp_hasDerivAt b.2
    ((hasDerivAt_const b.2 b.1).prodMk (hasDerivAt_id b.2))
  exact h.unique (helicoidMap_angular_hasDerivAt p b.1 b.2)

theorem helicoidMap_fderiv (p : ℝ) (b v : ℝ × ℝ) :
    fderiv ℝ (helicoidMap p) b v=helicoidParameterTangent p b v := by
  have decompose : v=v.1 • ((1,0):ℝ × ℝ)+v.2 • (0,1) := by ext <;> simp
  conv_lhs => rw [decompose,map_add,map_smul,map_smul]
  rw [helicoidMap_fderiv_radial,helicoidMap_fderiv_angular]
  rfl

theorem helicoidMap_fderiv_inner (p : ℝ) (b v w : ℝ × ℝ) :
    ⟪fderiv ℝ (helicoidMap p) b v,fderiv ℝ (helicoidMap p) b w⟫=
      v.1*w.1+(b.1^2+p^2)*v.2*w.2 := by
  rw [helicoidMap_fderiv,helicoidMap_fderiv,helicoidParameterTangent_inner]

theorem helicoidMap_fderiv_injective {p : ℝ} (hp : p≠0) (b : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (helicoidMap p) b) := by
  intro v w eq
  have norm0 : fderiv ℝ (helicoidMap p) b (v-w)=0 := by rw [map_sub,eq,sub_self]
  have metric := helicoidMap_fderiv_inner p b (v-w) (v-w)
  rw [norm0,inner_zero_left] at metric
  have positive : 0<b.1^2+p^2 := by positivity
  have val : (v.1-w.1)^2+(b.1^2+p^2)*(v.2-w.2)^2=0 := by
    simpa only [Prod.fst_sub,Prod.snd_sub,pow_two,mul_assoc] using metric.symm
  have zeros := add_eq_zero_iff_of_nonneg (sq_nonneg (v.1-w.1))
    (mul_nonneg positive.le (sq_nonneg (v.2-w.2))) |>.mp val
  apply Prod.ext
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp zeros.1)
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp zeros.2).resolve_left positive.ne'))

theorem helicoidGradientVector_actual_differential {p : ℝ} (hp : p≠0)
    (u : ℝ × ℝ → ℝ) (b v : ℝ × ℝ) :
    ⟪helicoidGradientVector p u b,fderiv ℝ (helicoidMap p) b v⟫=fderiv ℝ u b v := by
  rw [helicoidMap_fderiv]
  exact helicoidGradientVector_pairing hp u b v

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.helicoidMap_fderiv_inner
#print axioms TwoAxisHelicoid.Paper.helicoidMap_fderiv_injective
#print axioms TwoAxisHelicoid.Paper.helicoidGradientVector_actual_differential
