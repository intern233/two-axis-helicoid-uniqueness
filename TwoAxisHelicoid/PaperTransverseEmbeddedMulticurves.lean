import TwoAxisHelicoid.PaperGeometricSpinIntersectionLaw
import TwoAxisHelicoid.PaperUniqueGeometricIntersectionForm
import Mathlib.Data.Set.Card.Arithmetic

/-! The union of a transverse pair of embedded multicurves has exactly the
geometric pairwise intersections as ordinary double points, counted once. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Bundle
open scoped Topology ContDiff Manifold BigOperators
variable {Y I J : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

def spinEmbeddedFamilyMap (u : I→SpinEmbeddedCircle Y) := spinFamilyMap (fun i=>(u i).curve)
def spinEmbeddedFamilyApart (u : I→SpinEmbeddedCircle Y) := Pairwise (fun i j=>Disjoint (range (u i).curve.map) (range (u j).curve.map))

theorem spinEmbeddedFamilyApart.injective {u : I→SpinEmbeddedCircle Y} (au : spinEmbeddedFamilyApart u) :
    Function.Injective (spinEmbeddedFamilyMap u) := by
  rintro ⟨i,t⟩ ⟨j,s⟩ e
  by_cases ij : i=j
  · subst j
    exact congrArg (Sigma.mk i) ((u i).injective e)
  · exact (Set.disjoint_left.mp (au ij) (mem_range_self t) ⟨s,e.symm⟩).elim

def spinEmbeddedSumFamily (u : I→SpinEmbeddedCircle Y) (v : J→SpinEmbeddedCircle Y) : I⊕J→RegularSpinCurve Y :=
  Sum.elim (fun i=>(u i).curve) (fun j=>(v j).curve)

theorem spinEmbeddedSumFamily_params (u : I→SpinEmbeddedCircle Y) (v : J→SpinEmbeddedCircle Y) :
    SpinFiberParam (spinFamilyMap (spinEmbeddedSumFamily u v)) (Sum.elim (spinEmbeddedFamilyMap u) (spinEmbeddedFamilyMap v)) := by
  let e : SpinFamilyDomain (I⊕J) ≃ SpinFamilyDomain I ⊕ SpinFamilyDomain J := {
    toFun := fun s=>match s with | ⟨.inl i,t⟩=>.inl ⟨i,t⟩ | ⟨.inr j,t⟩=>.inr ⟨j,t⟩
    invFun := fun s=>match s with | .inl ⟨i,t⟩=>⟨.inl i,t⟩ | .inr ⟨j,t⟩=>⟨.inr j,t⟩
    left_inv := by rintro ⟨(i|j),t⟩ <;> rfl
    right_inv := by rintro (⟨i,t⟩|⟨j,t⟩) <;> rfl }
  exact ⟨e,by rintro ⟨(i|j),t⟩ <;> rfl⟩

def spinPairIntersections (u : I→SpinEmbeddedCircle Y) (v : J→SpinEmbeddedCircle Y) (p : I×J) : Set Y :=
  range (u p.1).curve.map ∩ range (v p.2).curve.map

theorem spinEmbeddedSumFamily_multiple (u : I→SpinEmbeddedCircle Y) (v : J→SpinEmbeddedCircle Y)
    (au : spinEmbeddedFamilyApart u) (av : spinEmbeddedFamilyApart v) :
    spinCurveMultipleImage (spinFamilyMap (spinEmbeddedSumFamily u v))=⋃ p : I×J,spinPairIntersections u v p := by
  rw [(spinEmbeddedSumFamily_params u v).multipleImage,(paired_injections_intersections _ _ au.injective av.injective).1]
  ext y
  constructor
  · rintro ⟨⟨⟨i,q⟩,ie⟩,⟨⟨j,t⟩,je⟩⟩
    exact mem_iUnion.mpr ⟨(i,j),⟨q,ie⟩,⟨t,je⟩⟩
  · intro h
    obtain ⟨⟨i,j⟩,⟨q,ie⟩,⟨t,je⟩⟩ := mem_iUnion.mp h
    exact ⟨⟨⟨i,q⟩,ie⟩,⟨⟨j,t⟩,je⟩⟩

theorem spinPairIntersections_apart {u : I→SpinEmbeddedCircle Y} {v : J→SpinEmbeddedCircle Y}
    (au : spinEmbeddedFamilyApart u) (av : spinEmbeddedFamilyApart v) :
    Pairwise (fun p q=>Disjoint (spinPairIntersections u v p) (spinPairIntersections u v q)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ ne
  by_cases ik : i=k
  · have jl : j≠l := fun e=>ne (Prod.ext ik e)
    exact (av jl).mono inter_subset_right inter_subset_right
  · exact (au ik).mono inter_subset_left inter_subset_left

variable [T2Space Y] [IsManifold 𝓘(ℂ) ω Y] [Fintype I] [Fintype J]
theorem spinEmbeddedSumFamily_good (u : I→SpinEmbeddedCircle Y) (v : J→SpinEmbeddedCircle Y)
    (au : spinEmbeddedFamilyApart u) (av : spinEmbeddedFamilyApart v)
    (tr : ∀ i j,spinCurvesMutuallyTransverse (u i).curve.map (v j).curve.map) :
    GoodOrdinarySpinFamily (spinEmbeddedSumFamily u v) := by
  have nob := (paired_injections_intersections _ _ au.injective av.injective).2
  have fin (p : I×J) : (spinPairIntersections u v p).Finite := transverse_circle_intersection_finite _ _ (u p.1).smooth (v p.2).smooth (tr p.1 p.2)
  refine ⟨?_,?_,(spinEmbeddedSumFamily_multiple u v au av) ▸ finite_iUnion fin,(spinEmbeddedSumFamily_params u v).noTriple nob⟩
  · rintro (i|j)
    · exact (u i).smooth
    · exact (v j).smooth
  · rintro (i|j) (k|l) s t ne hit
    · have e : (⟨i,(s:OrientationCircle)⟩ : SpinFamilyDomain I)=⟨k,(t:OrientationCircle)⟩ := au.injective hit
      exact (ne (congrArg (fun a : SpinFamilyDomain I=>(⟨Sum.inl a.1,a.2⟩ : SpinFamilyDomain (I⊕J))) e)).elim
    · exact tr i l s t hit
    · exact (tr k j).swap s t hit
    · have e : (⟨j,(s:OrientationCircle)⟩ : SpinFamilyDomain J)=⟨l,(t:OrientationCircle)⟩ := av.injective hit
      exact (ne (congrArg (fun a : SpinFamilyDomain J=>(⟨Sum.inr a.1,a.2⟩ : SpinFamilyDomain (I⊕J))) e)).elim

theorem transverse_family_count_is_homological_intersection (gen : spinEmbeddedCirclesGenerate Y)
    (u : I→SpinEmbeddedCircle Y) (v : J→SpinEmbeddedCircle Y) (au : spinEmbeddedFamilyApart u) (av : spinEmbeddedFamilyApart v)
    (tr : ∀ i j,spinCurvesMutuallyTransverse (u i).curve.map (v j).curve.map) :
    ((spinCurveMultipleImage (spinFamilyMap (spinEmbeddedSumFamily u v))).ncard:ZMod 2)=
      spinSurfaceIntersection gen (∑ i,(u i).homology) (∑ j,(v j).homology) := by
  classical
  have fin (p : I×J) : (spinPairIntersections u v p).Finite := transverse_circle_intersection_finite _ _ (u p.1).smooth (v p.2).smooth (tr p.1 p.2)
  rw [spinEmbeddedSumFamily_multiple u v au av,ncard_iUnion_of_finite fin (spinPairIntersections_apart au av),finsum_eq_sum_of_fintype,Nat.cast_sum,Fintype.sum_prod_type]
  rw [map_sum (spinSurfaceIntersection gen),LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun i _=>?_)
  rw [map_sum]
  exact Finset.sum_congr rfl (fun j _=>(spinSurfaceIntersection_evaluates gen (u i) (v j).curve.map (v j).curve.smooth (v j).injective (tr i j)).symm)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.transverse_family_count_is_homological_intersection
