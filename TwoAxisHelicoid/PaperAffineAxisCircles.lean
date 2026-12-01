import TwoAxisHelicoid.ProperLineCompactification
import TwoAxisHelicoid.PaperTwoLinesMeet
import TwoAxisHelicoid.CompactPunctureHomeomorphism

/-!
Actual affine axes in the paper's topological compactification. This uses
only the supplied punctured-torus homeomorphism; the induced complex atlas
is not asserted to extend across the added point.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Matrix Function

/-- The actual one-point compactification agrees with the compact torus
in the topological hypothesis. -/
def PaperSurface.topologicalCompactification (s : PaperSurface) :
    OnePoint s.carrier ≃ₜ PeriodTorus s.modelTorus := by
  let : T1Space (PeriodTorus s.modelTorus) :=
    QuotientAddGroup.t1Space_iff.mpr s.modelTorus.isClosed_lattice
  let := periodTorus_compactSpace s.modelTorus
  exact s.topologicalType.onePointCongr.trans (punctureCompactification 0)

@[simp] theorem PaperSurface.topologicalCompactification_infty (s : PaperSurface) :
    s.topologicalCompactification OnePoint.infty=0 := rfl

@[simp] theorem PaperSurface.topologicalCompactification_coe (s : PaperSurface)
    (p : s.carrier) : s.topologicalCompactification (p : OnePoint s.carrier)=
      (s.topologicalType p).1 := rfl

/-- Each actual complete affine axis is a proper line in the surface. The
two embedded compactified circles meet at exactly the finite line
intersection and the added point. Both signs of each line approach that
same added point by the actual one-point extension. -/
theorem paper_affine_axis_circles (s : PaperSurface)
    (P Q V W : Fin 3 → ℝ) (vne : V ≠ 0) (wne : W ≠ 0)
    (orth : V ⬝ᵥ W=0)
    (lv : ∀ r : ℝ, P+r • V∈range s.position)
    (lw : ∀ r : ℝ, Q+r • W∈range s.position) :
    ∃ (a b : ℝ) (o : s.carrier) (γV γW : ℝ → s.carrier),
      IsClosedEmbedding γV ∧ IsClosedEmbedding γW ∧
      (∀ r, s.position (γV r)=P+r • V) ∧
      (∀ r, s.position (γW r)=Q+r • W) ∧
      γV a=o ∧ γW b=o ∧
      IsEmbedding (OnePoint.map γV) ∧ IsEmbedding (OnePoint.map γW) ∧
      ∀ p : OnePoint s.carrier,
        (p∈range (OnePoint.map γV) ∧ p∈range (OnePoint.map γW)) ↔
          p=(o : OnePoint s.carrier) ∨ p=OnePoint.infty := by
  let : LocallyCompactSpace s.carrier := ChartedSpace.locallyCompactSpace ℂ _
  obtain ⟨a,b,meet⟩ := s.orthogonal_lines_meet P Q V W vne wne orth lv lw
  obtain ⟨γV,clV,eqV⟩ := embedded_straight_line_parameter
    s.closedEmbedding.isEmbedding P V vne lv
  obtain ⟨γW,clW,eqW⟩ := embedded_straight_line_parameter
    s.closedEmbedding.isEmbedding Q W wne lw
  let o := γV a
  have originW : γW b=o := s.closedEmbedding.injective
    ((eqW b).trans (meet.symm.trans (eqV a).symm))
  have unique {r t : ℝ} (same : P+r • V=Q+t • W) : r=a := by
    have delta : (r-a) • V=(t-b) • W := by
      calc
        (r-a) • V=(P+r • V)-(P+a • V) := by rw [sub_smul]; abel
        _=(Q+t • W)-(Q+b • W) := by rw [same,meet]
        _=(t-b) • W := by rw [sub_smul]; abel
    have scalar := congrArg (fun x => x ⬝ᵥ V) delta
    have reverse : W ⬝ᵥ V=0 := (dotProduct_comm W V).trans orth
    rw [smul_dotProduct,smul_dotProduct,reverse,smul_zero,smul_eq_mul] at scalar
    have nonzero : V ⬝ᵥ V≠0 := fun h => vne (dotProduct_self_eq_zero.mp h)
    exact sub_eq_zero.mp ((mul_eq_zero.mp scalar).resolve_right nonzero)
  refine ⟨a,b,o,γV,γW,clV,clW,eqV,eqW,rfl,originW,
    closed_embedding_onePoint_map clV,closed_embedding_onePoint_map clW,?_⟩
  intro p
  induction p using OnePoint.rec with
  | infty =>
    exact ⟨fun _ => Or.inr rfl,fun _ =>
      ⟨⟨OnePoint.infty,rfl⟩,⟨OnePoint.infty,rfl⟩⟩⟩
  | coe p =>
    constructor
    · rintro ⟨⟨r,hr⟩,⟨t,ht⟩⟩
      induction r using OnePoint.rec with
      | infty => simp at hr
      | coe r =>
        induction t using OnePoint.rec with
        | infty => simp at ht
        | coe t =>
          have rp : γV r=p := OnePoint.coe_eq_coe.mp hr
          have tp : γW t=p := OnePoint.coe_eq_coe.mp ht
          have ra : r=a := unique ((eqV r).symm.trans
            ((congrArg s.position (rp.trans tp.symm)).trans (eqW t)))
          have po : p=o := rp.symm.trans (congrArg γV ra)
          exact Or.inl (congrArg (OnePoint.some : s.carrier → OnePoint s.carrier) po)
    · rintro (equal|equal)
      · have po : p=o := OnePoint.coe_eq_coe.mp equal
        subst p
        exact ⟨⟨(a : OnePoint ℝ),rfl⟩,
          ⟨(b : OnePoint ℝ),congrArg (OnePoint.some : s.carrier → OnePoint s.carrier) originW⟩⟩
      · simp at equal

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PaperSurface.topologicalCompactification
#print axioms TwoAxisHelicoid.Paper.paper_affine_axis_circles
