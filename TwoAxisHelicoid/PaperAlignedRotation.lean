import TwoAxisHelicoid.PaperProperRotation
import TwoAxisHelicoid.PaperGaussTransformations
import TwoAxisHelicoid.PaperTwoLinesGeometry

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Matrix
open scoped RealInnerProductSpace

/-- An arbitrary determinant-one rotation preserving the vertical axis
has the literal unit-phase form, with the same sign on its vertical and
horizontal orientation actions. -/
theorem paper_proper_axis_rotation_coordinates (R:E3 ≃ₗᵢ[ℝ] E3)
    (proper:paperRotationDeterminant R=1) {σ:ℝ} (sign:σ=1 ∨ σ= -1)
    (axis:R e3=σ • e3) :
    ∃ q:ℂ,‖q‖=1 ∧ ∀ x:E3,R x=coordinateToEuclidean
      ![q.re*x 0-σ*q.im*x 1,q.im*x 0+σ*q.re*x 1,σ*x 2] := by
  let a:E3:=coordinateToEuclidean ![1,0,0]
  let b:E3:=coordinateToEuclidean ![0,1,0]
  let u:=R a
  have σne:σ≠0:=by rcases sign with rfl|rfl <;> norm_num
  have u2:u 2=0 := by
    have ort:=R.inner_map_map a e3
    rw [axis,real_inner_smul_right,inner_e3] at ort
    have ae:⟪a,e3⟫=0:=by rw [inner_e3];rfl
    rw [ae] at ort
    exact (mul_eq_zero.mp ort).resolve_left σne
  have cross:cross3 e3 a=b := by
    ext j
    fin_cases j <;> simp [a,b,e3,cross3,cross_apply]
  have second:R b=σ • cross3 e3 u := by
    rw [← cross,← paperProperRotation_cross R proper,axis,cross3_smul_left]
  have unit:‖u‖=1 := by
    rw [R.norm_map]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [a,Fin.sum_univ_three]
  let q:ℂ:=⟨u 0,u 1⟩
  have qunit:‖q‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    have h:=congrArg (fun x:ℝ=>x^2) unit
    rw [EuclideanSpace.real_norm_sq_eq] at h
    rw [Complex.sq_norm]
    simpa [q,Complex.normSq_apply,Fin.sum_univ_three,u2,pow_two] using h
  refine ⟨q,qunit,?_⟩
  intro x
  have expansion:x=x 0 • a+x 1 • b+x 2 • e3 := by
    ext j
    fin_cases j <;> simp [a,b,e3]
  rw [expansion,map_add,map_add,map_smul,map_smul,map_smul,second,axis]
  simp only [show R a=u from rfl]
  ext j
  fin_cases j <;> simp [a,b,e3,q,cross3,cross_apply,u2] <;> ring

/-- The two branches are exactly a vertical rotation, or a vertical
rotation followed by the horizontal half-turn. -/
theorem paper_proper_axis_rotation_split (R:E3 ≃ₗᵢ[ℝ] E3)
    (proper:paperRotationDeterminant R=1) {σ:ℝ} (sign:σ=1 ∨ σ= -1)
    (axis:R e3=σ • e3) :
    ∃ q:ℂ,‖q‖=1 ∧
      ((σ=1 ∧ ∀ x,R x=gaussVerticalRotation q x) ∨
       (σ= -1 ∧ ∀ x,R x=gaussVerticalRotation q (gaussHorizontalRotation x))) := by
  obtain ⟨q,hq,formula⟩:=paper_proper_axis_rotation_coordinates R proper sign axis
  refine ⟨q,hq,?_⟩
  rcases sign with rfl|rfl
  · left
    refine ⟨rfl,fun x=>?_⟩
    simpa only [one_mul,gaussVerticalRotation] using! formula x
  · right
    refine ⟨rfl,fun x=>?_⟩
    rw [formula]
    ext j
    fin_cases j <;> simp [gaussVerticalRotation,gaussHorizontalRotation]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_proper_axis_rotation_coordinates
#print axioms TwoAxisHelicoid.Paper.paper_proper_axis_rotation_split
