import TwoAxisHelicoid.PaperSpinPunctureCircleMove
import TwoAxisHelicoid.PaperSpinBranchSubsetHomology
import TwoAxisHelicoid.PaperRealBranchAffineRetraction

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle
open scoped Topology BigOperators Manifold
namespace SpinOddBranchModel
variable (B : SpinOddBranchModel)

def affineInclusion : C(SpinAffineSheet B.S,B.Curve) := ⟨B.incl,OnePoint.continuous_coe⟩

theorem circle_homology_from_affine (u : SpinEmbeddedCircle B.Curve) :
    ∃ c : C(OrientationCircle,SpinAffineSheet B.S),
        geometricSingularH1Map B.affineInclusion (geometricCircleHomologyClass c)=u.homology := by
  obtain ⟨v,hv,eq⟩:=spin_embedded_circle_move_off_point u.curve u.smooth u.injective B.infinity
  have lift (t:OrientationCircle) : ∃ x : SpinAffineSheet B.S,B.incl x=v t := by
    apply Classical.byContradiction
    intro h
    apply hv
    exact ⟨t,OnePoint.notMem_range_coe_iff.mp h⟩
  choose f hf using lift
  have eqf : B.incl ∘ f=v := funext hf
  let c : C(OrientationCircle,SpinAffineSheet B.S):=⟨f,
    OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.mpr (show Continuous (B.incl ∘ f) by rw [eqf];exact v.continuous)⟩
  refine ⟨c,?_⟩
  rw [geometricCircleHomologyClass_map]
  exact (congrArg geometricCircleHomologyClass (show B.affineInclusion.comp c=v by ext t;exact hf t)).trans eq

theorem affine_inclusion_homology_surjective : Surjective (geometricSingularH1Map B.affineInclusion) := by
  classical
  obtain ⟨N,K,_,_,_⟩:=B.genuine_compact_spin (Finset.empty_subset B.S)
  intro x
  obtain ⟨J,inst,u,_,eq⟩:=every_class_is_disjoint_embedded_sum _ K.square K.original_square x
  choose c hc using fun j=>B.circle_homology_from_affine (u j)
  refine ⟨∑ j,geometricCircleHomologyClass (c j),?_⟩
  rw [←eq,spinEmbeddedTotalH1]
  change (geometricSingularH1Map B.affineInclusion).hom (∑ j,geometricCircleHomologyClass (c j))=_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _=>hc j

end SpinOddBranchModel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.affine_inclusion_homology_surjective
