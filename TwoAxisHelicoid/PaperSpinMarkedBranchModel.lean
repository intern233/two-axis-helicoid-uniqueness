import TwoAxisHelicoid.PaperSpinEvenDifferentialRoot

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Bundle
open scoped Topology OnePoint ContDiff Manifold

/-- The compact branch curve depends only on the specified finite odd
branch locus. Its complex analytic atlas and its parameter at infinity
are constructed from the explicit odd-degree equation. -/
structure SpinOddBranchModel where
  S : Finset ℂ
  g : ℕ
  size : S.card=2*g+1

namespace SpinOddBranchModel
variable (B : SpinOddBranchModel)

def E := (spinBranch_punctured_complex_end B.S B.g B.size).choose

theorem end_in_atlas :
    letI := spinAffineComplexAtlas B.S
    B.E.coord∈atlas ℂ (SpinAffineSheet B.S) :=
  (spinBranch_punctured_complex_end B.S B.g B.size).choose_spec.1

theorem end_inverse (w : ℂ) : B.E.coord.symm w=spinBranchInfinityInverse B.S B.g B.size w :=
  (spinBranch_punctured_complex_end B.S B.g B.size).choose_spec.2.2 w

def Curve := OnePoint (SpinAffineSheet B.S)
instance topology : TopologicalSpace B.Curve := inferInstanceAs (TopologicalSpace (OnePoint (SpinAffineSheet B.S)))
instance compact : CompactSpace B.Curve := inferInstanceAs (CompactSpace (OnePoint (SpinAffineSheet B.S)))
instance hausdorff : T2Space B.Curve :=
  have := (spinAffineSheet_closed B.S).locallyCompactSpace
  inferInstanceAs (T2Space (OnePoint (SpinAffineSheet B.S)))
instance connected : ConnectedSpace B.Curve :=
  (spinCompactBranchCurve_topology B.S (Finset.card_pos.mp (by rw [B.size]; omega))).2.2
instance curveAtlas : ChartedSpace ℂ B.Curve :=
  letI := spinAffineComplexAtlas B.S
  compactifiedEndAtlas B.E
instance smooth : IsManifold 𝓘(ℂ) ω B.Curve :=
  letI := spinAffineComplexAtlas B.S
  have := spinAffineComplexAtlas_isManifold B.S
  compactifiedEndAtlas_isManifold B.E (IsManifold.subset_maximalAtlas B.end_in_atlas)

def incl (q : SpinAffineSheet B.S) : B.Curve := OnePoint.some q
def infinity : B.Curve := OnePoint.infty
def xy (q : B.Curve) : ℂ × ℂ := (show OnePoint (SpinAffineSheet B.S) from q).elim (0,0) Subtype.val

def finiteMark (e : B.S) : B.Curve := B.incl
    ⟨(e,0),by
      change (0:ℂ)^2=spinBranchPolynomial B.S e
      have zero := not_ne_iff.mp fun nz=>(spinBranchPolynomial_ne_zero B.S e).mp nz e.property
      simp [zero]⟩

def marks : Finset B.Curve := open Classical in insert B.infinity (B.S.attach.image B.finiteMark)

theorem belongs_marks (q : SpinAffineSheet B.S) : B.incl q∈B.marks ↔ q.val.1∈B.S := by
  classical
  constructor
  · intro h
    rcases Finset.mem_insert.mp h with inf|im
    · exact False.elim (OnePoint.coe_ne_infty q inf)
    · obtain ⟨e,_,he⟩ := Finset.mem_image.mp im
      have h := congrArg (fun z=>(B.xy z).1) he
      change (e:ℂ)=q.val.1 at h
      exact h ▸ e.property
  · intro he
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨q.val.1,he⟩,Finset.mem_attach _ _,?_⟩)
    have z : q.val.2^2=0 := q.property.trans (not_ne_iff.mp (fun nz=>(spinBranchPolynomial_ne_zero B.S _).mp nz he))
    exact congrArg B.incl (Subtype.ext (Prod.ext rfl (sq_eq_zero_iff.mp z).symm))

def finiteChart (a : SpinAffineChart B.S) : OpenPartialHomeomorph B.Curve ℂ := finiteOnePointChart a.chart

theorem finiteChart_maximal (a : SpinAffineChart B.S) :
    B.finiteChart a∈IsManifold.maximalAtlas 𝓘(ℂ) ω B.Curve :=
  IsManifold.subset_maximalAtlas (Or.inl ⟨a.chart,⟨a,rfl⟩,rfl⟩ :
    B.finiteChart a∈atlas ℂ B.Curve)

def atInfinity : OpenPartialHomeomorph B.Curve ℂ := B.E.filledChart

theorem infinityChart_maximal : B.atInfinity∈IsManifold.maximalAtlas 𝓘(ℂ) ω B.Curve :=
  IsManifold.subset_maximalAtlas (Or.inr rfl : B.atInfinity∈atlas ℂ B.Curve)

theorem infinity_inverse {w : ℂ} (nw : w≠0) :
    B.xy (B.atInfinity.symm w)=spinBranchInfinityParam B.S B.g w := by
  change B.xy (B.E.filledInverse w)=_
  simp only [PuncturedComplexEnd.filledInverse,ite_eq_right nw]
  change (B.E.coord.symm w).val=_
  rw [B.end_inverse,spinBranchInfinityInverse_val _ _ _ _ nw]

end SpinOddBranchModel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.smooth
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.belongs_marks
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.infinity_inverse
