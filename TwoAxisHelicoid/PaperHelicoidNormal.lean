import TwoAxisHelicoid.PaperHelicoidDifferential
import TwoAxisHelicoid.PaperClassTheorem

/-! The literal normal field of Definition-Lemma 2.2 is smooth, unit,
and orthogonal to the image of the full actual differential. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Real
open scoped ContDiff RealInnerProductSpace

theorem helicoidNormal_radial_inner (p : ℝ) (b : ℝ × ℝ) :
    ⟪helicoidNormal p b,helicoidRadialVector b.2⟫=0 := by
  rw [helicoidNormal,real_inner_smul_left]
  suffices ⟪coordinateToEuclidean ![p*sin b.2,-(p*cos b.2),b.1],
      helicoidRadialVector b.2⟫=0 by rw [this,mul_zero]
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,
    Fin.sum_univ_three]
  change cos b.2*(p*sin b.2)+sin b.2*(-(p*cos b.2))+0*b.1=0
  ring

theorem helicoidNormal_angular_inner (p : ℝ) (b : ℝ × ℝ) :
    ⟪helicoidNormal p b,helicoidAngularVector p b.1 b.2⟫=0 := by
  rw [helicoidNormal,real_inner_smul_left]
  suffices ⟪coordinateToEuclidean ![p*sin b.2,-(p*cos b.2),b.1],
      helicoidAngularVector p b.1 b.2⟫=0 by rw [this,mul_zero]
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,
    Fin.sum_univ_three]
  change (-b.1*sin b.2)*(p*sin b.2)+(b.1*cos b.2)*(-(p*cos b.2))+p*b.1=0
  nlinarith [congrArg (fun x : ℝ => p*b.1*x) (sin_sq_add_cos_sq b.2)]

theorem helicoidNormal_fderiv_inner (p : ℝ) (b v : ℝ × ℝ) :
    ⟪helicoidNormal p b,fderiv ℝ (helicoidMap p) b v⟫=0 := by
  rw [helicoidMap_fderiv]
  simp only [helicoidParameterTangent,inner_add_right,real_inner_smul_right,
    helicoidNormal_radial_inner,helicoidNormal_angular_inner,mul_zero,add_zero]

theorem helicoidNormal_contDiff {p : ℝ} (hp : p≠0) :
    ContDiff ℝ ω (helicoidNormal p) := by
  have pos (b : ℝ × ℝ) : 0<b.1^2+p^2 := by positivity
  have hq : ContDiff ℝ ω (fun b : ℝ × ℝ => b.1^2+p^2) := by fun_prop
  have hs : ContDiff ℝ ω (fun b : ℝ × ℝ => Real.sqrt (b.1^2+p^2)) :=
    hq.sqrt (fun b => (pos b).ne')
  apply (hs.inv (fun b => (Real.sqrt_pos.mpr (pos b)).ne')).smul
  apply coordinateToEuclidean.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp <;> fun_prop

/-- Full literal normal-field assertion, with no normality premise. -/
theorem helicoidNormal_is_smooth_unit_normal {p : ℝ} (hp : p≠0) :
    ContDiff ℝ ω (helicoidNormal p) ∧
    (∀ b, ‖helicoidNormal p b‖=1) ∧
    ∀ b v, ⟪helicoidNormal p b,fderiv ℝ (helicoidMap p) b v⟫=0 :=
  ⟨helicoidNormal_contDiff hp,norm_helicoidNormal p hp,helicoidNormal_fderiv_inner p⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.helicoidNormal_is_smooth_unit_normal
