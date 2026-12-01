import TwoAxisHelicoid.PaperHelicoidMetric
import TwoAxisHelicoid.PaperTheorem15

/-! The literal screw motion, translation, scale, reflection and half-turn
identities of Definition-Lemma 2.2(3), for arbitrary signed pitch. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Real Set

def helicoidScrew (p α : ℝ) (x : E3) : E3 :=
  coordinateToEuclidean ![x 0*cos α-x 1*sin α,x 0*sin α+x 1*cos α,x 2+p*α]

theorem helicoidScrew_comp (p α β : ℝ) (x : E3) :
    helicoidScrew p α (helicoidScrew p β x)=helicoidScrew p (α+β) x := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [helicoidScrew,cos_add,sin_add] <;> ring

theorem helicoidScrew_zero (p : ℝ) (x : E3) : helicoidScrew p 0 x=x := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [helicoidScrew]

theorem helicoidScrew_isometry (p α : ℝ) : Isometry (helicoidScrew p α) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_three]
  change ((x 0*cos α-x 1*sin α)-(y 0*cos α-y 1*sin α))^2+
    ((x 0*sin α+x 1*cos α)-(y 0*sin α+y 1*cos α))^2+
    ((x 2+p*α)-(y 2+p*α))^2=(x 0-y 0)^2+(x 1-y 1)^2+(x 2-y 2)^2
  calc
    _=((x 0-y 0)^2+(x 1-y 1)^2)*(sin α^2+cos α^2)+(x 2-y 2)^2 := by ring
    _=_ := by rw [sin_sq_add_cos_sq,mul_one]

def helicoidScrewIsometry (p α : ℝ) : E3 ≃ᵢ E3 where
  toFun := helicoidScrew p α
  invFun := helicoidScrew p (-α)
  left_inv x := by rw [helicoidScrew_comp,neg_add_cancel,helicoidScrew_zero]
  right_inv x := by rw [helicoidScrew_comp,add_neg_cancel,helicoidScrew_zero]
  isometry_toFun := helicoidScrew_isometry p α

theorem helicoidScrew_map (p r θ α : ℝ) :
    helicoidScrew p α (helicoidMap p (r,θ))=helicoidMap p (r,θ+α) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [helicoidScrew,helicoidMap,cos_add,sin_add] <;> ring

theorem helicoidScrew_surface (p α : ℝ) :
    helicoidScrew p α '' helicoidSurface p=helicoidSurface p := by
  ext x
  constructor
  · rintro ⟨_,⟨⟨r,θ⟩,rfl⟩,rfl⟩
    exact ⟨(r,θ+α),(helicoidScrew_map p r θ α).symm⟩
  · rintro ⟨⟨r,θ⟩,rfl⟩
    refine ⟨helicoidMap p (r,θ-α),⟨(r,θ-α),rfl⟩,?_⟩
    rw [helicoidScrew_map,sub_add_cancel]

theorem helicoidMap_half_period (p r θ : ℝ) :
    helicoidMap p (-r,θ+π)=helicoidMap p (r,θ)+(p*π) • e3 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [helicoidMap,e3,cos_add,sin_add,mul_add]

theorem helicoidSurface_half_period (p : ℝ) :
    (fun x : E3 => x+(p*π) • e3) '' helicoidSurface p=helicoidSurface p := by
  ext x
  constructor
  · rintro ⟨_,⟨⟨r,θ⟩,rfl⟩,rfl⟩
    exact ⟨(-r,θ+π),helicoidMap_half_period p r θ⟩
  · rintro ⟨⟨r,θ⟩,rfl⟩
    refine ⟨helicoidMap p (-r,θ-π),⟨(-r,θ-π),rfl⟩,?_⟩
    dsimp only
    rw [← helicoidMap_half_period,neg_neg,sub_add_cancel]

def helicoidPitchReflection (x : E3) : E3 := coordinateToEuclidean ![x 0,-x 1,x 2]
def helicoidVerticalHalfTurn (x : E3) : E3 := coordinateToEuclidean ![-x 0,-x 1,x 2]
def helicoidHorizontalHalfTurn (x : E3) : E3 := coordinateToEuclidean ![x 0,-x 1,-x 2]

theorem helicoidMap_pitch_reflection (p r θ : ℝ) :
    helicoidPitchReflection (helicoidMap p (r,θ))=helicoidMap (-p) (r,-θ) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [helicoidPitchReflection,helicoidMap]

theorem helicoidMap_vertical_half_turn (p r θ : ℝ) :
    helicoidVerticalHalfTurn (helicoidMap p (r,θ))=helicoidMap p (-r,θ) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [helicoidVerticalHalfTurn,helicoidMap]

theorem helicoidMap_horizontal_half_turn (p r θ : ℝ) :
    helicoidHorizontalHalfTurn (helicoidMap p (r,θ))=helicoidMap p (r,-θ) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [helicoidHorizontalHalfTurn,helicoidMap]

theorem helicoidSurface_pitch_reflection (p : ℝ) :
    helicoidPitchReflection '' helicoidSurface p=helicoidSurface (-p) := by
  ext x
  constructor
  · rintro ⟨_,⟨⟨r,θ⟩,rfl⟩,rfl⟩
    exact ⟨(r,-θ),(helicoidMap_pitch_reflection p r θ).symm⟩
  · rintro ⟨⟨r,θ⟩,rfl⟩
    refine ⟨helicoidMap p (r,-θ),⟨(r,-θ),rfl⟩,?_⟩
    rw [helicoidMap_pitch_reflection,neg_neg]

theorem helicoidSurface_vertical_half_turn (p : ℝ) :
    helicoidVerticalHalfTurn '' helicoidSurface p=helicoidSurface p := by
  ext x
  constructor
  · rintro ⟨_,⟨⟨r,θ⟩,rfl⟩,rfl⟩
    exact ⟨(-r,θ),(helicoidMap_vertical_half_turn p r θ).symm⟩
  · rintro ⟨⟨r,θ⟩,rfl⟩
    refine ⟨helicoidMap p (-r,θ),⟨(-r,θ),rfl⟩,?_⟩
    rw [helicoidMap_vertical_half_turn,neg_neg]

theorem helicoidSurface_horizontal_half_turn (p : ℝ) :
    helicoidHorizontalHalfTurn '' helicoidSurface p=helicoidSurface p := by
  ext x
  constructor
  · rintro ⟨_,⟨⟨r,θ⟩,rfl⟩,rfl⟩
    exact ⟨(r,-θ),(helicoidMap_horizontal_half_turn p r θ).symm⟩
  · rintro ⟨⟨r,θ⟩,rfl⟩
    refine ⟨helicoidMap p (r,-θ),⟨(r,-θ),rfl⟩,?_⟩
    rw [helicoidMap_horizontal_half_turn,neg_neg]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.helicoidScrew_isometry
#print axioms TwoAxisHelicoid.Paper.helicoidScrew_surface
#print axioms TwoAxisHelicoid.Paper.helicoidSurface_half_period
#print axioms TwoAxisHelicoid.Paper.helicoidSurface_pitch_reflection
#print axioms TwoAxisHelicoid.Paper.helicoidSurface_vertical_half_turn
#print axioms TwoAxisHelicoid.Paper.helicoidSurface_horizontal_half_turn
