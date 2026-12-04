import TwoAxisHelicoid.PaperSpinParametricIsothermalMetric

noncomputable section
namespace TwoAxisHelicoid.Paper
open DifferentialGeometry.Analysis
open scoped ComplexConjugate ContDiff

theorem spinWirtingerLinear_decompose (L : SpinPlaneEnd) :
    spinWirtingerLinear (complexLinearPart L) (complexAntilinearPart L) = L := by
  ext z
  exact (apply_eq_complexLinearPart_mul_add_complexAntilinearPart_mul_conj L z).symm

def spinMarkedDilatation (L : SpinPlaneEnd) : ℂ := complexAntilinearPart L / complexLinearPart L

theorem spinWirtingerLinear_area (u v : ℂ) :
    (conj (spinWirtingerLinear u v 1) * spinWirtingerLinear u v Complex.I).im =
    Complex.normSq u - Complex.normSq v := by
  simp [spinWirtingerLinear_apply,Complex.mul_im,Complex.mul_re,Complex.normSq_apply]
  ring

theorem spinMarkedDilatation_pos_iff (L : SpinPlaneEnd) :
    0 < (conj (L 1) * L Complex.I).im ↔ ‖complexAntilinearPart L‖ < ‖complexLinearPart L‖ := by
  have h := spinWirtingerLinear_area (complexLinearPart L) (complexAntilinearPart L)
  rw [spinWirtingerLinear_decompose,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at h
  rw [h,sub_pos,sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]

theorem spinMarkedDilatation_norm_lt_one {L : SpinPlaneEnd} (hp : 0<(conj (L 1)*L Complex.I).im) :
    ‖spinMarkedDilatation L‖<1 := by
  have h := (spinMarkedDilatation_pos_iff L).mp hp
  rw [spinMarkedDilatation,norm_div,div_lt_one ((norm_nonneg _).trans_lt h)]
  exact h

theorem spinMarked_linear_ne {L : SpinPlaneEnd} (hp : 0<(conj (L 1)*L Complex.I).im) : complexLinearPart L ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt ((spinMarkedDilatation_pos_iff L).mp hp))

def spinComplexScalar (u : ℂ) : SpinPlaneEnd := u • ContinuousLinearMap.id ℝ ℂ

theorem spinMarked_linear_comp_scalar (L : SpinPlaneEnd) (u : ℂ) :
    complexLinearPart (L.comp (spinComplexScalar u)) = complexLinearPart L*u ∧
    complexAntilinearPart (L.comp (spinComplexScalar u)) = complexAntilinearPart L*conj u := by
  have h : L.comp (spinComplexScalar u) =
      spinWirtingerLinear (complexLinearPart L*u) (complexAntilinearPart L*conj u) := by
    ext z
    change L (u*z)=_
    rw [apply_eq_complexLinearPart_mul_add_complexAntilinearPart_mul_conj L (u*z),spinWirtingerLinear_apply,map_mul]
    ring
  rw [h]
  exact spinWirtingerLinear_parts _ _

theorem spinMarked_coordinate_covariance (L : SpinPlaneEnd) {u v : ℂ} (hv : v≠0) :
    u*spinMarkedDilatation ((spinComplexScalar v).comp (L.comp (spinComplexScalar u))) =
    conj u * spinMarkedDilatation L := by
  have heq : (spinComplexScalar v).comp (L.comp (spinComplexScalar u)) = v • (L.comp (spinComplexScalar u)) := by ext z; rfl
  rw [heq,spinMarkedDilatation,complexLinearPart_smul,complexAntilinearPart_smul,
    (spinMarked_linear_comp_scalar L u).1,(spinMarked_linear_comp_scalar L u).2,spinMarkedDilatation]
  by_cases hu : u=0
  · simp [hu]
  by_cases hl : complexLinearPart L=0
  · simp [hl]
  field_simp

theorem spinMarkedDilatation_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {L : X → SpinPlaneEnd} (hL : ContDiffOn ℝ ∞ L U)
    (hp : ∀ x∈U,0<(conj (L x 1)*L x Complex.I).im) : ContDiffOn ℝ ∞ (fun x=> spinMarkedDilatation (L x)) U := by
  have h1 := hL.clm_apply (contDiffOn_const (c:=(1:ℂ)))
  have hI := hL.clm_apply (contDiffOn_const (c:=Complex.I))
  have hlin : ContDiffOn ℝ ∞ (fun x=> complexLinearPart (L x)) U :=
    (h1.sub (contDiffOn_const.mul hI)).div_const _
  have hanti : ContDiffOn ℝ ∞ (fun x=> complexAntilinearPart (L x)) U :=
    (h1.add (contDiffOn_const.mul hI)).div_const _
  exact hanti.mul (hlin.inv (fun x hx=>spinMarked_linear_ne (hp x hx)))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMarked_coordinate_covariance
#print axioms TwoAxisHelicoid.Paper.spinMarkedDilatation_smooth
