import TwoAxisHelicoid.PaperAnOrderedPairOfActualMinimalGraphsOnALogarithmicRectangleControlsConsecutiveSeparationUniformlyUpToItsOuterAngularCollar
noncomputable section
namespace TwoAxisHelicoid
open Complex Function Set
def cmAngularTranslate (a : ℝ) (f : ℂ→ℝ) (z : ℂ) := f (z+⟨0,a⟩)
def cmSignedReflect (f : ℂ→ℝ) (z : ℂ) := -f (conjCLE z)

/-- The log-polar flux has the expected two reflection signs; this follows directly from the two derivatives and the nonlinear area weight. -/
theorem cm_signed_reflection_flux (f : ℂ→ℝ) :
    sublinearSepLogFluxX (cmSignedReflect f) = (fun z => -sublinearSepLogFluxX f (conjCLE z)) ∧
    sublinearSepLogFluxY (cmSignedReflect f) = fun z => sublinearSepLogFluxY f (conjCLE z) := by
  have d (z k : ℂ) : fderiv ℝ (cmSignedReflect f) z k = - fderiv ℝ f (conjCLE z) (conjCLE k) := by
    unfold cmSignedReflect
    rw [fderiv_fun_neg,show (fun z => f (conjCLE z))=f ∘ conjCLE from rfl,conjCLE.comp_right_fderiv]
    rfl
  have dx (z:ℂ) : fderiv ℝ (cmSignedReflect f) z 1 = -fderiv ℝ f (conjCLE z) 1 := by simp [d]
  have dy (z:ℂ) : fderiv ℝ (cmSignedReflect f) z I = fderiv ℝ f (conjCLE z) I := by simp [d]
  have weight (z:ℂ) : sublinearSepLogWeight (cmSignedReflect f) z=sublinearSepLogWeight f (conjCLE z) := by
    simp [sublinearSepLogWeight,dx,dy,graphAreaWeight]
  constructor <;> funext z
  · rw [sublinearSepLogFluxX,dx,weight,neg_div];rfl
  · rw [sublinearSepLogFluxY,dy,weight];rfl

/-- The log-polar nonlinear PDE and squared Cartesian slope survive either change of angular coordinates, for a single original height function. -/
theorem signed_angular_reflection_and_true_sheet_translation_preserve_both_the_logarithmic_minimal_graph_equation_and_its_physical_slope
    (f : ℂ→ℝ) (a : ℝ) (z : ℂ) :
    (SublinearSepLogMinimal (cmAngularTranslate a f) z ↔ SublinearSepLogMinimal f (z+⟨0,a⟩)) ∧
    (SublinearSepLogMinimal (cmSignedReflect f) z ↔ SublinearSepLogMinimal f (conjCLE z)) ∧
    (fderiv ℝ (cmAngularTranslate a f) z 1 ^2 + fderiv ℝ (cmAngularTranslate a f) z I ^2 =
      fderiv ℝ f (z+⟨0,a⟩) 1 ^2 + fderiv ℝ f (z+⟨0,a⟩) I ^2) ∧
    (fderiv ℝ (cmSignedReflect f) z 1 ^2 + fderiv ℝ (cmSignedReflect f) z I ^2 =
      fderiv ℝ f (conjCLE z) 1 ^2 + fderiv ℝ f (conjCLE z) I ^2) := by
  have dt (g : ℂ→ℝ) (y:ℂ) : fderiv ℝ (cmAngularTranslate a g) y=fderiv ℝ g (y+⟨0,a⟩) := fderiv_comp_add_right _
  have wt (y:ℂ) : sublinearSepLogWeight (cmAngularTranslate a f) y = sublinearSepLogWeight f (y+⟨0,a⟩) := by simp [sublinearSepLogWeight,dt]
  have fx : sublinearSepLogFluxX (cmAngularTranslate a f)=cmAngularTranslate a (sublinearSepLogFluxX f) := by funext y;rw [sublinearSepLogFluxX,dt,wt];rfl
  have fy : sublinearSepLogFluxY (cmAngularTranslate a f)=cmAngularTranslate a (sublinearSepLogFluxY f) := by funext y;rw [sublinearSepLogFluxY,dt,wt];rfl
  have dr (g:ℂ→ℝ) (k:ℂ) : fderiv ℝ (cmSignedReflect g) z k = -fderiv ℝ g (conjCLE z) (conjCLE k) := by
    unfold cmSignedReflect
    rw [fderiv_fun_neg,show (fun z => g (conjCLE z))=g ∘ conjCLE from rfl,conjCLE.comp_right_fderiv]
    rfl
  obtain ⟨frx,fry⟩ := cm_signed_reflection_flux f
  refine ⟨by simp only [SublinearSepLogMinimal,fx,fy,dt],?_,by rw [dt],?_⟩
  · unfold SublinearSepLogMinimal
    rw [frx,fry,show (fun z=> -sublinearSepLogFluxX f (conjCLE z))=cmSignedReflect (sublinearSepLogFluxX f) from rfl,dr,
      show (fun z=>sublinearSepLogFluxY f (conjCLE z))=sublinearSepLogFluxY f ∘ conjCLE from rfl,conjCLE.comp_right_fderiv]
    simp [ContinuousLinearMap.comp_apply]
    constructor <;> intro h <;> linarith
  · simp [dr]
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.signed_angular_reflection_and_true_sheet_translation_preserve_both_the_logarithmic_minimal_graph_equation_and_its_physical_slope
