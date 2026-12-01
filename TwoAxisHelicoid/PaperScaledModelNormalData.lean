import TwoAxisHelicoid.PaperModelAxisMarking
import TwoAxisHelicoid.PaperModelIntegralFormula

/-! Full-axis images and all actual path integrals for the literal scaled
normal-form map. Scaling is by any nonzero real number, as in the paper. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Matrix
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

def scaledModelGlobal (κ : ℝ) (z : ℂ) : E3 := κ • coordinateToEuclidean (X0global z)

theorem x1Axis_smul_nonzero {κ : ℝ} (hκ : κ≠0) :
    (fun x : E3 => κ • x) '' x1Axis=x1Axis := by
  ext x
  constructor
  · rintro ⟨_,⟨r,rfl⟩,rfl⟩
    refine ⟨κ*r,?_⟩
    dsimp only
    rw [← map_smul]
    apply congrArg coordinateToEuclidean
    ext j
    fin_cases j <;> simp
  · rintro ⟨r,rfl⟩
    refine ⟨coordinateToEuclidean ![r/κ,0,0],⟨r/κ,rfl⟩,?_⟩
    dsimp only
    rw [← map_smul]
    apply congrArg coordinateToEuclidean
    ext j
    fin_cases j <;> simp [mul_div_cancel₀ r hκ]

theorem x3Axis_smul_nonzero {κ : ℝ} (hκ : κ≠0) :
    (fun x : E3 => κ • x) '' x3Axis=x3Axis := by
  ext x
  constructor
  · rintro ⟨_,⟨r,rfl⟩,rfl⟩
    refine ⟨κ*r,?_⟩
    dsimp only
    rw [← map_smul]
    apply congrArg coordinateToEuclidean
    ext j
    fin_cases j <;> simp
  · rintro ⟨r,rfl⟩
    refine ⟨coordinateToEuclidean ![0,0,r/κ],⟨r/κ,rfl⟩,?_⟩
    dsimp only
    rw [← map_smul]
    apply congrArg coordinateToEuclidean
    ext j
    fin_cases j <;> simp [mul_div_cancel₀ r hκ]

theorem scaled_model_axis_images {κ : ℝ} (hκ : κ≠0) :
    scaledModelGlobal κ '' modelRealParameters=x1Axis ∧
      scaledModelGlobal κ '' modelImaginaryParameters=x3Axis := by
  have he : scaledModelGlobal κ=(fun x : E3 => κ • x) ∘ (coordinateToEuclidean ∘ X0global) := rfl
  rw [he]
  constructor
  · rw [image_comp,X0global_real_axis_image]
    exact x1Axis_smul_nonzero hκ
  · rw [image_comp,X0global_imaginary_axis_image]
    exact x3Axis_smul_nonzero hκ

theorem scaled_model_periodic (κ : ℝ) (z ω : ℂ) (hω : ω∈certifiedPeriodPair.lattice) :
    scaledModelGlobal κ (z+ω)=scaledModelGlobal κ z := by
  unfold scaledModelGlobal
  rw [X0global_periodic z ω hω]

theorem scaled_model_reflections (κ : ℝ) {z : ℂ} (hz : z∉certifiedPeriodPair.lattice) :
    scaledModelGlobal κ (conj z)=
      coordinateToEuclidean ![scaledModelGlobal κ z 0,-scaledModelGlobal κ z 1,-scaledModelGlobal κ z 2] ∧
    scaledModelGlobal κ (-conj z)=
      coordinateToEuclidean ![-scaledModelGlobal κ z 0,-scaledModelGlobal κ z 1,scaledModelGlobal κ z 2] ∧
    scaledModelGlobal κ (-z)=
      coordinateToEuclidean ![-scaledModelGlobal κ z 0,scaledModelGlobal κ z 1,-scaledModelGlobal κ z 2] := by
  obtain ⟨hC,hV,hN⟩ := X0global_three_reflections hz
  simp only [scaledModelGlobal,hC,hV,hN,← map_smul]
  constructor
  · apply congrArg coordinateToEuclidean
    ext j
    fin_cases j <;> simp
  constructor
  · apply congrArg coordinateToEuclidean
    ext j
    fin_cases j <;> simp
  · apply congrArg coordinateToEuclidean
    ext j
    fin_cases j <;> simp

theorem scaled_model_path_integral (κ : ℝ) {x y : ℂ}
    (p : PiecewiseComplexPath certifiedPeriodPair.latticeᶜ x y) (j : Fin 3) :
    (p.integral (fun z => (κ:ℂ)*paperPhi0 z j)).re=
      κ*X0global y j-κ*X0global x j := by
  apply p.integral_re_eq_sub
  · exact continuousOn_const.mul ((continuous_apply j).continuousOn.comp paperPhi0_analytic.continuousOn
      (mapsTo_univ _ _))
  · intro z hz
    convert (X0global_coordinate_differential hz j).const_mul κ using 1
    ext w
    simp only [realCoefficientDerivative_apply,_root_.smul_apply]
    change (w*((κ:ℂ)*paperPhi0 z j)).re=κ*(w*paperPhi0 z j).re
    simp [Complex.mul_re,Complex.mul_im]
    ring

theorem scaled_model_integral_formula (κ : ℝ) {z : ℂ}
    (p : PiecewiseComplexPath certifiedPeriodPair.latticeᶜ 1 z) :
    scaledModelGlobal κ z=coordinateToEuclidean
      (fun j => (p.integral (fun w => (κ:ℂ)*paperPhi0 w j)).re) := by
  rw [scaledModelGlobal,← map_smul]
  apply congrArg coordinateToEuclidean
  ext j
  rw [scaled_model_path_integral]
  simp [X0global]

theorem scaled_model_all_torus_real_periods (κ : ℝ) {z ω : ℂ}
    (hω : ω∈certifiedPeriodPair.lattice)
    (p : PiecewiseComplexPath certifiedPeriodPair.latticeᶜ z (z+ω)) :
    ∀ j,(p.integral (fun w => (κ:ℂ)*paperPhi0 w j)).re=0 := by
  intro j
  rw [scaled_model_path_integral,X0global_periodic z ω hω,sub_self]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.scaled_model_axis_images
#print axioms TwoAxisHelicoid.Paper.scaled_model_reflections
#print axioms TwoAxisHelicoid.Paper.scaled_model_integral_formula
#print axioms TwoAxisHelicoid.Paper.scaled_model_all_torus_real_periods
