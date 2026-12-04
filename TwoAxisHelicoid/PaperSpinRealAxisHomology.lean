import TwoAxisHelicoid.PaperSpinCompactHomologyFromAffine
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function
open scoped Topology BigOperators

abbrev SpinRealBranchGraph (S : Finset ℂ) := {q : SpinAffineSheet S // q.val.1.im=0}

namespace SpinOddBranchModel
variable (B : SpinOddBranchModel)

def realGraphInclusion : C(SpinRealBranchGraph B.S,B.Curve) :=
  B.affineInclusion.comp ⟨Subtype.val,continuous_subtype_val⟩

theorem circle_homology_from_real_graph (rs : ∀ e∈B.S,e.im=0) (u:SpinEmbeddedCircle B.Curve) :
    ∃ f : C(OrientationCircle,SpinRealBranchGraph B.S),
        geometricSingularH1Map B.realGraphInclusion (geometricCircleHomologyClass f)=u.homology := by
  obtain ⟨c,eq⟩:=B.circle_homology_from_affine u
  obtain ⟨H,h1,h0,_⟩:=spinAffine_real_axis_retraction B.S rs
  let R : C(unitInterval × OrientationCircle,SpinAffineSheet B.S):=
    H.comp ⟨fun a=>(a.1,c a.2),continuous_fst.prodMk (c.continuous.comp continuous_snd)⟩
  let f : C(OrientationCircle,SpinRealBranchGraph B.S):=⟨fun s=>⟨R (0,s),h0 _⟩,
    (R.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨f,?_⟩
  rw [geometricCircleHomologyClass_map] at eq ⊢
  apply Eq.trans _ eq
  apply geometricCircleHomologyClass_of_free_homotopy
  exact ⟨{toContinuousMap:=B.affineInclusion.comp R
          map_zero_left:=fun _=>rfl
          map_one_left:=fun s=>congrArg B.incl (h1 (c s))}⟩

theorem real_graph_inclusion_homology_surjective (rs : ∀ e∈B.S,e.im=0) :
    Surjective (geometricSingularH1Map B.realGraphInclusion) := by
  classical
  obtain ⟨N,K,_,_,_⟩:=B.genuine_compact_spin (Finset.empty_subset B.S)
  intro x
  obtain ⟨J,inst,u,_,eq⟩:=every_class_is_disjoint_embedded_sum _ K.square K.original_square x
  choose c hc using fun j=>B.circle_homology_from_real_graph rs (u j)
  refine ⟨∑ j,geometricCircleHomologyClass (c j),?_⟩
  rw [←eq,spinEmbeddedTotalH1]
  change (geometricSingularH1Map B.realGraphInclusion).hom (∑ j,geometricCircleHomologyClass (c j))=_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _=>hc j

end SpinOddBranchModel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.real_graph_inclusion_homology_surjective
