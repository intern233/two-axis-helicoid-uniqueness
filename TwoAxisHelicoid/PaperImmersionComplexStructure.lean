import TwoAxisHelicoid.PaperConjugateComplexAtlas
import TwoAxisHelicoid.PaperOrientedTangentComplex

/-! The induced complex structure for the immersion formulation of
Definition 2.4. On a subset with its inclusion this is definitionally the
frozen IsComplexStructureOf predicate. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set
open scoped ContDiff Manifold ComplexConjugate RealInnerProductSpace
set_option maxHeartbeats 1200000

def IsImmersionComplexStructure {Y : Type*} [TopologicalSpace Y]
    (F N : Y → E3) (S : ChartedSpace ℂ Y) : Prop :=
  letI := S
  IsManifold 𝓘(ℂ,ℂ) ω Y ∧ ∀ φ∈atlas ℂ Y,∀ w∈φ.target,∃ D : ℂ →L[ℝ] E3,
    HasFDerivAt (F ∘ φ.symm) D w ∧ D 1≠0 ∧ ⟪D 1,D I⟫=0 ∧ ‖D 1‖=‖D I‖ ∧
      ∃ c : ℝ,0<c ∧ cross3 (D 1) (D I)=c • N (φ.symm w)

theorem isComplexStructureOf_iff_immersion (M : Set E3) (N : E3 → E3) (S : ChartedSpace ℂ M) :
    IsComplexStructureOf M N S ↔ IsImmersionComplexStructure (Subtype.val : M → E3)
      (fun x => N x) S := Iff.rfl

/-- Reversing the actual normal induces the actual conjugate analytic atlas. -/
theorem immersionComplexStructure_opposite {Y : Type*} [TopologicalSpace Y]
    {F N : Y → E3} {S : ChartedSpace ℂ Y} (hS : IsImmersionComplexStructure F N S) :
    IsImmersionComplexStructure F (fun x => -N x) (paperConjugateAtlas S) := by
  refine ⟨paperConjugateAtlas_isManifold S hS.1,?_⟩
  rintro _ ⟨φ,hφ,rfl⟩ w hw
  have hw' : conj w∈φ.target := hw
  obtain ⟨D,hD,h1,horth,hlen,c,hc,hor⟩ := hS.2 φ hφ (conj w) hw'
  let D' := D.comp conjCLE.toContinuousLinearMap
  have h1' : D' 1=D 1 := by simp [D']
  have hI' : D' I= -D I := by simp [D']
  refine ⟨D',hD.comp w conjCLE.hasFDerivAt,?_,?_,?_,c,hc,?_⟩
  · rw [h1'];exact h1
  · rw [h1',hI',inner_neg_right,horth,neg_zero]
  · rw [h1',hI',norm_neg];exact hlen
  · change cross3 (D' 1) (D' I)=c • (-N (φ.symm (conj w)))
    rw [h1',hI']
    have hn : cross3 (D 1) (-D I)= -cross3 (D 1) (D I) := by
      simpa only [neg_one_smul] using cross3_smul_right (-1) (D 1) (D I)
    rw [hn,hor,smul_neg]

/-- Embedded-surface version, preserving the original carrier and normal. -/
theorem isComplexStructureOf_opposite {M : Set E3} {N : E3 → E3} {S : ChartedSpace ℂ M}
    (hS : IsComplexStructureOf M N S) :
    IsComplexStructureOf M (fun x => -N x) (paperConjugateAtlas S) := by
  apply (isComplexStructureOf_iff_immersion M (fun x => -N x) (paperConjugateAtlas S)).mpr
  exact immersionComplexStructure_opposite ((isComplexStructureOf_iff_immersion M N S).mp hS)

/-- Positive homothety preserves the full induced analytic structure. -/
theorem immersionComplexStructure_scale {Y : Type*} [TopologicalSpace Y]
    {F N : Y → E3} {S : ChartedSpace ℂ Y} (hS : IsImmersionComplexStructure F N S)
    {aScale : ℝ} (haScale : 0<aScale) : IsImmersionComplexStructure (fun x => aScale • F x) N S := by
  refine ⟨hS.1,?_⟩
  intro φ hφ w hw
  obtain ⟨D,hD,h1,horth,hlen,c,hc,hor⟩ := hS.2 φ hφ w hw
  refine ⟨aScale • D,hD.const_smul aScale,?_,?_,?_,aScale^2*c,mul_pos (sq_pos_of_ne_zero haScale.ne') hc,?_⟩
  · exact smul_ne_zero haScale.ne' h1
  · change ⟪aScale • D 1,aScale • D I⟫=0
    rw [real_inner_smul_left,real_inner_smul_right,horth,mul_zero,mul_zero]
  · change ‖aScale • D 1‖=‖aScale • D I‖
    rw [norm_smul,norm_smul,hlen]
  · change cross3 (aScale • D 1) (aScale • D I)=(aScale^2*c) • N (φ.symm w)
    rw [cross3_smul_left,cross3_smul_right,hor,smul_smul,smul_smul]
    congr 1
    ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.isComplexStructureOf_opposite
#print axioms TwoAxisHelicoid.Paper.immersionComplexStructure_scale
