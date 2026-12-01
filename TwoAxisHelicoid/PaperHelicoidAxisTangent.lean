import TwoAxisHelicoid.PaperHelicoidDifferential
import TwoAxisHelicoid.VerticalPhasePlaneCriterion

/-! The actual Fréchet tangent plane of the paper's same helicoid H_p,
at the physical axis point (0,0,s), in Cartesian coordinates. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Real
set_option maxHeartbeats 1200000

theorem paper_helicoid_axis_tangent {p:ℝ} (hp:p≠0) (s:ℝ) :
    range (fderiv ℝ (helicoidMap p) (0,s/p))=
      coordinateToEuclidean '' verticalGaussPlane (I*Complex.exp (I*((s/p:ℝ):ℂ))) := by
  have re:(Complex.exp (I*((s/p:ℝ):ℂ))).re=Real.cos (s/p):=by
    rw [mul_comm I,Complex.exp_ofReal_mul_I_re]
  have im:(Complex.exp (I*((s/p:ℝ):ℂ))).im=Real.sin (s/p):=by
    rw [mul_comm I,Complex.exp_ofReal_mul_I_im]
  have gr:(I*Complex.exp (I*((s/p:ℝ):ℂ))).re= -Real.sin (s/p):=by
    simp only [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,im]
  have gi:(I*Complex.exp (I*((s/p:ℝ):ℂ))).im=Real.cos (s/p):=by
    simp only [Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,re]
  have value (v:ℝ × ℝ):fderiv ℝ (helicoidMap p) (0,s/p) v=
      coordinateToEuclidean ![v.1*Real.cos (s/p),v.1*Real.sin (s/p),p*v.2]:=by
    rw [helicoidMap_fderiv]
    ext j
    fin_cases j <;> simp [helicoidParameterTangent,helicoidRadialVector,helicoidAngularVector,mul_comm]
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨![v.1*Real.cos (s/p),v.1*Real.sin (s/p),p*v.2],⟨v.1,p*v.2,?_⟩,(value v).symm⟩
    rw [gi,gr]
    simp
  · rintro ⟨q,⟨r,z,rfl⟩,rfl⟩
    refine ⟨(r,z/p),?_⟩
    rw [value,gi,gr]
    apply congrArg coordinateToEuclidean
    ext j
    fin_cases j <;> simp [hp,mul_div_cancel₀]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_helicoid_axis_tangent
