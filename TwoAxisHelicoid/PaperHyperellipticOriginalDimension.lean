import TwoAxisHelicoid.PaperSpinBranchScalarGerms

set_option maxHeartbeats 1200000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Bundle Module
open scoped Topology OnePoint ContDiff Manifold
namespace SpinOddBranchModel
variable (B : SpinOddBranchModel)

theorem restrict_scalar_germs {D : Finset ℂ} (sub : D⊆B.S) (f : ℂ→ℂ→ℂ)
    (fin : SpinBranchFiniteSection B.S D f) (inf : SpinBranchInfinitySection B.S D B.g f) :
    SpinDivisorScalarGerms (B.evenDifferential sub) (fun p=>f (B.xy p).1 (B.xy p).2) := by
  let r := fun p=>f (B.xy p).1 (B.xy p).2
  have read (x y : ℂ) (curve : (x,y)∈spinBranchAffineCurve B.S) : B.affineScalar r x y=f x y :=
    B.affineScalar_read r ⟨_,curve⟩
  apply (B.scalar_germs_iff sub r).mpr
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x hx y curve
    have eq := funext fun z=>read z _ (spinBranchLocalSquareRoot_square hx curve z)
    exact eq.symm ▸ fin.1 x hx y curve
  · intro e he
    obtain ⟨h,hol,ord⟩ := fin.2 e he
    refine ⟨h,hol,?_⟩
    filter_upwards [ord] with w hw
    exact (read _ _ (spinBranchRamificationParam_on_curve B.S he w)).trans hw
  · obtain ⟨h,hol,ord⟩ := inf
    refine ⟨h,hol,?_⟩
    filter_upwards [ord,self_mem_nhdsWithin] with w hw nw
    exact (congrArg (·*w^B.g) (read _ _ (spinBranchInfinityParam_curve B.S B.g B.size w nw))).trans hw

variable {D : Finset ℂ} (sub : D⊆B.S)
variable (N : SpinDivisorNeighborhoods B.marks (B.evenDifferential sub).c)


variable (K : SpinDivisorCanonicalForms (N.overlap (B.evenDifferential sub).k (B.evenDifferential sub).chart (B.evenDifferential sub).zero))


/-- Restrict the actual original H⁰ of a holomorphic square root to the
unramified affine sheets. -/
def originalRestriction : (surfaceOriginalSpinH0 (N.overlap (B.evenDifferential sub).k (B.evenDifferential sub).chart (B.evenDifferential sub).zero).Line K.square K.original_square) →ₗ[ℂ] (spinRegularBranchLocus B.S→ℂ) where
  toFun s q := (N.overlap (B.evenDifferential sub).k (B.evenDifferential sub).chart (B.evenDifferential sub).zero).readSection false s.val (B.incl ⟨q.val,q.property.2⟩)
  map_add' s t := funext fun q=>congrFun (((N.overlap (B.evenDifferential sub).k (B.evenDifferential sub).chart (B.evenDifferential sub).zero).readSection false).map_add s.val t.val) (B.incl ⟨q.val,q.property.2⟩)
  map_smul' c s := funext fun q=>congrFun (((N.overlap (B.evenDifferential sub).k (B.evenDifferential sub).chart (B.evenDifferential sub).zero).readSection false).map_smul c s.val) (B.incl ⟨q.val,q.property.2⟩)

theorem originalRestriction_injective : Injective (B.originalRestriction sub N K) := by
  classical
  intro s t eq
  apply Subtype.ext
  apply spinDivisor_original_read_injective (B.evenDifferential sub) N K s.property t.property
  intro x hx
  cases x using OnePoint.rec with
  | infty => exact False.elim (hx (Finset.mem_insert_self _ _))
  | coe q => exact congrFun eq ⟨q.val,fun h=>hx ((B.belongs_marks q).mpr h),q.property⟩

theorem originalRestriction_range (small : D.card≤B.g) :
    LinearMap.range (B.originalRestriction sub N K) = spinBranchDivisorSections B.S D B.g sub B.size small := by
  ext f
  change (∃ s : (surfaceOriginalSpinH0 (N.overlap (B.evenDifferential sub).k (B.evenDifferential sub).chart (B.evenDifferential sub).zero).Line K.square K.original_square),B.originalRestriction sub N K s=f) ↔
    ∃ g : ℂ→ℂ→ℂ,SpinBranchFiniteSection B.S D g ∧ SpinBranchInfinitySection B.S D B.g g ∧ ∀ x : spinRegularBranchLocus B.S,f x=g x.val.1 x.val.2
  constructor
  · rintro ⟨s,rfl⟩
    let r := (N.overlap (B.evenDifferential sub).k (B.evenDifferential sub).chart (B.evenDifferential sub).zero).readSection false s.val
    have germs := spinDivisor_original_read_germs (B.evenDifferential sub) N K s.property
    obtain ⟨fin,inf⟩ := (B.scalar_germs_iff sub r).mp germs
    exact ⟨B.affineScalar r,fin,inf,fun q=>(B.affineScalar_read r ⟨q.val,q.property.2⟩).symm⟩
  · rintro ⟨g,fin,inf,eq⟩
    let r := fun p=>g (B.xy p).1 (B.xy p).2
    obtain ⟨s,hs,hsr⟩ := spinDivisor_original_of_germs (B.evenDifferential sub) N K r (B.restrict_scalar_germs sub g fin inf)
    refine ⟨⟨s,hs⟩,funext fun q=>?_⟩
    exact (hsr (B.incl ⟨q.val,q.property.2⟩) (fun h=>q.property.1 ((B.belongs_marks _).mp h))).trans (eq q).symm

/-- Exact analytic dimension of the originally defined spin space on the
genuine compact odd-degree curve, using the original geometric spin square. -/
theorem originalH0_exact_dimension (small : D.card≤B.g) :
    finrank ℂ (surfaceOriginalSpinH0 (N.overlap (B.evenDifferential sub).k (B.evenDifferential sub).chart (B.evenDifferential sub).zero).Line K.square K.original_square)=(B.g+1-D.card)/2 := by
  rw [(LinearEquiv.ofInjective (B.originalRestriction sub N K) (B.originalRestriction_injective sub N K)).finrank_eq,
    B.originalRestriction_range sub N K small]
  exact spinBranchDivisorSections_exact_dimension B.S D B.g sub B.size small

theorem originalH0_normalized_branch_sum (small : D.card≤B.g) :
    ∑ X∈B.S.powerset.filter (fun X=>Even X.card),spinBranchCharacter D X=
      (2:ℝ)^B.g*(-1:ℝ)^finrank ℂ (surfaceOriginalSpinH0 (N.overlap (B.evenDifferential sub).k (B.evenDifferential sub).chart (B.evenDifferential sub).zero).Line K.square K.original_square) := by
  rw [B.originalH0_exact_dimension sub N K small]
  exact spinBranchModel_normalized_gauss_sum B.S D B.g B.size sub small

/-- Unconditional existence of actual spin roots achieving the exact
dimension and combinatorial branch sum for every reduced branch divisor. -/
theorem exists_originalH0_calibration (small : D.card≤B.g) :
    ∃ N : SpinDivisorNeighborhoods B.marks (B.evenDifferential sub).c,∃ K : SpinDivisorCanonicalForms (N.overlap (B.evenDifferential sub).k (B.evenDifferential sub).chart (B.evenDifferential sub).zero),
      K.form false=B.differential D ∧ IsSurfaceSpinSquare (N.overlap (B.evenDifferential sub).k (B.evenDifferential sub).chart (B.evenDifferential sub).zero).Line K.square ∧
      finrank ℂ (surfaceOriginalSpinH0 (N.overlap (B.evenDifferential sub).k (B.evenDifferential sub).chart (B.evenDifferential sub).zero).Line K.square K.original_square)=(B.g+1-D.card)/2 ∧
      ∑ X∈B.S.powerset.filter (fun X=>Even X.card),spinBranchCharacter D X=
        (2:ℝ)^B.g*(-1:ℝ)^finrank ℂ (surfaceOriginalSpinH0 (N.overlap (B.evenDifferential sub).k (B.evenDifferential sub).chart (B.evenDifferential sub).zero).Line K.square K.original_square) := by
  obtain ⟨V,L,form,_,sq⟩ := B.genuine_compact_spin sub
  exact ⟨V,L,form,sq,B.originalH0_exact_dimension sub V L small,B.originalH0_normalized_branch_sum sub V L small⟩

end SpinOddBranchModel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.originalRestriction_range
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.originalH0_exact_dimension
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.exists_originalH0_calibration
