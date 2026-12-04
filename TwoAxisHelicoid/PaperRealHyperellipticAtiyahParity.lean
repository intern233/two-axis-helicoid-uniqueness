import TwoAxisHelicoid.PaperSpinEvenSubsetHomologyEquivalence
import TwoAxisHelicoid.PaperHyperellipticOriginalDimension
import TwoAxisHelicoid.PaperActualCompactGeometricArf

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Module
open scoped Topology Manifold BigOperators

theorem spinBranchIndexValue_sign (D A:Finset ℂ) :
    (-1:ℝ)^(spinBranchIndexValue D A).val=spinBranchCharacter D A := by
  have num : (A.card:ℤ)/2=(A.card/2:ℕ) := by omega
  have eq : spinBranchIndexValue D A=((A.card/2+(A∩D).card:ℕ):ZMod 2) := by
    simp only [spinBranchIndexValue,num,Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_one,Nat.cast_add,Finset.inter_comm D A]
    rw [sub_eq_add_neg,ZMod.neg_eq_self_mod_two]
    have two : (1:ZMod 2)+1=0:=by decide
    linear_combination (norm:=abel) two
  rw [eq,ZMod.val_natCast,spinBranchCharacter,←neg_one_pow_eq_pow_mod_two]

namespace SpinOddBranchModel
variable (B:SpinOddBranchModel) (rs:∀ e∈B.S,e.im=0) {D:Finset ℂ} (ds:D⊆B.S)
variable (N : SpinDivisorNeighborhoods B.marks (B.evenDifferential ds).c)
variable (K : SpinDivisorCanonicalForms (N.overlap (B.evenDifferential ds).k (B.evenDifferential ds).chart (B.evenDifferential ds).zero))
include rs in
/-- Analytic parity of the original holomorphic spin line equals the geometric
Arf sign on the full genuine singular homology of the compact hyperelliptic surface. -/
theorem originalH0_geometric_Arf_parity (small:D.card≤B.g) (form : K.form false=B.differential D) :
    (-1:ℝ)^finrank ℂ (surfaceOriginalSpinH0 _ K.square K.original_square)=compactSurfaceSpinArf _ K.square K.original_square := by
  classical
  let _:=compact_riemann_surface_singular_H1_finite (X:=B.Curve)
  let _ : Fintype (geometricSingularH1 B.Curve):=Fintype.ofFinite _
  let E:=B.branchHomologyEquiv rs
  let q:=surfaceSpinHomologyQuadratic _ K.square K.original_square
  let s:=B.S.powerset.filter (fun A=>Even A.card)
  have ev (A:B.EvenSets) : (-1:ℝ)^(q (E A)).val=spinBranchCharacter D A.val := by
    change (-1:ℝ)^(surfaceSpinHomologyQuadratic _ _ _ (B.evenCircle rs A).homology).val=_
    rw [B.evenCircle_q rs A D ds N K form,spinBranchIndexValue_sign]
  have sum : (∑ x,(-1:ℝ)^(q x).val)=∑ A∈s,spinBranchCharacter D A := by
    rw [←E.sum_comp (fun x=>(-1:ℝ)^(q x).val)]
    simp only [ev]
    exact Finset.sum_attach s (spinBranchCharacter D)
  have root : Real.sqrt (Fintype.card (geometricSingularH1 B.Curve))=(2:ℝ)^B.g := by
    rw [←Nat.card_eq_fintype_card,B.real_compact_singular_homology_card rs,Nat.cast_pow,Nat.cast_ofNat,
        mul_comm 2 B.g,pow_mul,Real.sqrt_sq (by positivity)]
  change _=(Real.sqrt (Fintype.card (geometricSingularH1 B.Curve)))⁻¹*(∑ x,(-1:ℝ)^(q x).val)
  rw [root,sum,B.originalH0_normalized_branch_sum ds N K small,inv_mul_cancel_left₀ (by positivity)]

end SpinOddBranchModel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.originalH0_geometric_Arf_parity
