import TwoAxisHelicoid.PaperSpinDbarCoefficientTransition

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Bundle
open scoped Topology Manifold ContDiff

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable {E : Y → Type*} [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
variable (P : SpinDbarPatchCover E)

abbrev SpinDbarPatch (i : P.points) := ↥(tsupport (P.weight i))

instance spinDbarPatchCompact (i : P.points) : CompactSpace (SpinDbarPatch P i) :=
  isCompact_iff_compactSpace.mp (isClosed_tsupport (P.weight i)).isCompact

abbrev SpinDbarPatchArrays := (i : P.points) → C(SpinDbarPatch P i,ℂ)

omit [∀ b, AddCommGroup (E b)] [∀ b,Module ℂ (E b)] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] [T2Space Y] [CompactSpace Y] [IsManifold 𝓘(ℂ) ω Y] in
theorem spinDbarPatchInteriors_cover (y : Y) : ∃ i : P.points,y∈interior (tsupport (P.weight i)) := by
  classical
  by_contra! empty
  have zero (i : P.points) : P.weight i y=0 := by
    by_contra nz
    apply empty i
    have op : IsOpen (Function.support (P.weight i)) := (P.smooth i).continuous.isOpen_support
    exact interior_mono subset_closure (op.interior_eq.symm ▸ nz)
  have bad := P.sum_one y
  simp [zero] at bad

/-- The Banach space of line-valued (0,1)-coefficients on the compact surface
in its actual finite charts. Only the true overlap transformation is imposed. -/
def spinDbarBanachSections : Submodule ℂ (SpinDbarPatchArrays P) where
  carrier := {f | ∀ (i j : P.points) (y : Y) (hi : y∈tsupport (P.weight i)) (hj : y∈tsupport (P.weight j)),
    f i ⟨y,hi⟩ = spinDbarCoefficientTransition E i.val j.val y * f j ⟨y,hj⟩}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg i j y hi hj
    change f i ⟨y,hi⟩ + g i ⟨y,hi⟩ = _ * (f j ⟨y,hj⟩ + g j ⟨y,hj⟩)
    rw [hf i j y hi hj,hg i j y hi hj,mul_add]
  smul_mem' := by
    intro a f hf i j y hi hj
    change a*f i ⟨y,hi⟩ = _ * (a*f j ⟨y,hj⟩)
    rw [hf i j y hi hj]
    ring

omit [T2Space Y] [CompactSpace Y] [∀ b,Module ℂ (E b)] [VectorBundle ℂ ℂ E] [IsManifold 𝓘(ℂ) ω Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] in
theorem spinDbarBanachSections_isClosed : IsClosed (spinDbarBanachSections P : Set (SpinDbarPatchArrays P)) := by
  change IsClosed {f : SpinDbarPatchArrays P | ∀ i j y hi hj, f i ⟨y,hi⟩ =
    spinDbarCoefficientTransition E i.val j.val y*f j ⟨y,hj⟩}
  simp only [ofPred_forall]
  apply isClosed_iInter; intro i
  apply isClosed_iInter; intro j
  apply isClosed_iInter; intro y
  apply isClosed_iInter; intro hi
  apply isClosed_iInter; intro hj
  apply isClosed_eq
  · exact (continuous_eval_const _).comp (continuous_apply _)
  · exact continuous_const.mul ((continuous_eval_const _).comp (continuous_apply _))

instance spinDbarBanachSections_complete : CompleteSpace (spinDbarBanachSections P) :=
  (spinDbarBanachSections_isClosed P).completeSpace_coe

/-- Extend a compatible compact-chart array to the coefficient in any surface
and bundle chart. Interior subpatches cover the surface by the partition identity. -/
def spinDbarRead (f : spinDbarBanachSections P) (p y : Y) : ℂ :=
  let i := (spinDbarPatchInteriors_cover P y).choose
  spinDbarCoefficientTransition E p i.val y * f.val i
    ⟨y,interior_subset (spinDbarPatchInteriors_cover P y).choose_spec⟩

omit [T2Space Y] [CompactSpace Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] in
theorem spinDbarRead_eq (f : spinDbarBanachSections P) (p y : Y) (hp : y∈spinLocalChartDomain E p)
    (j : P.points) (hj : y∈tsupport (P.weight j)) :
    spinDbarRead P f p y = spinDbarCoefficientTransition E p j.val y * f.val j ⟨y,hj⟩ := by
  let i := (spinDbarPatchInteriors_cover P y).choose
  have hi : y∈tsupport (P.weight i) := interior_subset (spinDbarPatchInteriors_cover P y).choose_spec
  change spinDbarCoefficientTransition E p i.val y * f.val i ⟨y,hi⟩=_
  rw [f.property i j y hi hj,←mul_assoc,spinDbarCoefficientTransition_comp E p i.val j.val y hp (P.inside i hi) (P.inside j hj)]

omit [T2Space Y] [CompactSpace Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] in
theorem spinDbarRead_overlap (f : spinDbarBanachSections P) (p q y : Y)
    (hp : y∈spinLocalChartDomain E p) (hq : y∈spinLocalChartDomain E q) :
    spinDbarRead P f p y = spinDbarCoefficientTransition E p q y * spinDbarRead P f q y := by
  obtain ⟨i,hi'⟩ := spinDbarPatchInteriors_cover P y
  have hi := interior_subset hi'
  rw [spinDbarRead_eq P f p y hp i hi,spinDbarRead_eq P f q y hq i hi,← mul_assoc,
    spinDbarCoefficientTransition_comp E p q i.val y hp hq (P.inside i hi)]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinDbarBanachSections_complete
#print axioms TwoAxisHelicoid.Paper.spinDbarRead_overlap
