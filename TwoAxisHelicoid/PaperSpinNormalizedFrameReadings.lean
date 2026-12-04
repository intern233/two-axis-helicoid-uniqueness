import TwoAxisHelicoid.PaperSpinReferenceFrameCoefficient

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology Manifold ContDiff

variable {V:Type*} [AddCommGroup V] [Module ℂ V]

/-- Read a line fiber in the unit frame obtained by multiplying its reference
frame by a nonzero square-root factor. -/
def spinNormalizedReading (L:V≃ₗ[ℂ]ℂ) (a:ℂ) (nz:a≠0) : V≃ₗ[ℂ]ℂ where
  toFun v:=L v/a
  invFun w:=L.symm (w*a)
  left_inv v:=by dsimp only; rw [div_mul_cancel₀ _ nz,L.symm_apply_apply]
  right_inv w:=by dsimp only; rw [L.apply_symm_apply,mul_div_cancel_right₀ _ nz]
  map_add' x y:=by rw [map_add,add_div]
  map_smul' c x:=by simp only [map_smul,smul_eq_mul,RingHom.id_apply];ring

theorem spinNormalizedReading_frame (L:V≃ₗ[ℂ]ℂ) {a:ℂ} (nz:a≠0) :
    (spinNormalizedReading L a nz).symm (1:ℂ)=a • L.symm 1 := by
  change L.symm (1*a)=_
  rw [←map_smul,smul_eq_mul,mul_one,one_mul]

theorem spinNormalizedReading_transition (L M:V≃ₗ[ℂ]ℂ) {a b:ℂ} (na:a≠0) (nb:b≠0) :
    spinNormalizedReading L a na ((spinNormalizedReading M b nb).symm 1)=b/a*L (M.symm 1) := by
  rw [spinNormalizedReading_frame]
  change L (b • M.symm 1)/a=_
  rw [map_smul,smul_eq_mul]
  ring

variable {X:Type*} [TopologicalSpace X] (E:X→Type*) [∀ x,TopologicalSpace (E x)]
    [∀ x,AddCommGroup (E x)] [∀ x,Module ℂ (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]

/-- A linear coordinate in every fiber, equal to the specified trivialization
on its domain. Its values off that open domain are irrelevant to the section. -/
def spinReferenceReading (p x:X) : E x≃ₗ[ℂ]ℂ := by
  classical
  let e:=trivializationAt ℂ E p
  exact if hx:x∈e.baseSet then e.linearEquivAt ℂ x hx else
    (trivializationAt ℂ E x).linearEquivAt ℂ x (mem_baseSet_trivializationAt _ _ _)

theorem spinReferenceReading_at {p x:X} (hx:x∈(trivializationAt ℂ E p).baseSet) :
    spinReferenceReading E p x=(trivializationAt ℂ E p).linearEquivAt ℂ x hx := by
  classical
  simp [spinReferenceReading,hx]

theorem spinReferenceReading_frame {p x:X} (hx:x∈(trivializationAt ℂ E p).baseSet) :
    (spinReferenceReading E p x).symm 1=bundleUnitFrame E p x := by
  rw [spinReferenceReading_at E hx]
  rfl

variable [ChartedSpace ℂ X] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]

theorem spin_reference_transition_continuous (p q:X) :
    ContinuousOn (fun x=>spinReferenceReading E p x ((spinReferenceReading E q x).symm 1))
      ((trivializationAt ℂ E p).baseSet∩(trivializationAt ℂ E q).baseSet) := by
  intro x hx
  let e:=trivializationAt ℂ E p
  let t:=trivializationAt ℂ E q
  have hol:=bundleUnitFrame_holomorphic E q x hx.2
  have read := (e.contMDiffAt_section_iff hx.1).mp hol
  apply read.continuousAt.continuousWithinAt.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin] with y hy
    rw [spinReferenceReading_frame E hy.2,spinReferenceReading_at E hy.1]
    rfl
  · rw [spinReferenceReading_frame E hx.2,spinReferenceReading_at E hx.1]
    rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinNormalizedReading_transition
#print axioms TwoAxisHelicoid.Paper.spin_reference_transition_continuous
