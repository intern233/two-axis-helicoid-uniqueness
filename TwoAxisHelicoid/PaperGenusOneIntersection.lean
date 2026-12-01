import TwoAxisHelicoid.PaperGeometricLoopHomology
import TwoAxisHelicoid.PaperTorusHomologyNaturality
import TwoAxisHelicoid.PaperTorusDisjointHomology
import TwoAxisHelicoid.PaperTorusIntersectionForm

/-! The alternating form on actual singular H₁ of any topological torus,
independent of the chosen torus marking. Actual continuous disjoint circles
have zero pairing, by functoriality of their singular one-cycles. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology CategoryTheory AlgebraicTopology
open scoped Topology
set_option maxHeartbeats 1600000

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def geometricHomeomorphSingularH1Equiv (h : X ≃ₜ Y) :
    geometricSingularH1 X ≃ₗ[ZMod 2] geometricSingularH1 Y :=
  (((singularHomologyFunctor (ModuleCat (ZMod 2)) 1).obj spinCoefficient).mapIso
    (TopCat.isoOfHomeo h)).toLinearEquiv

theorem geometricHomeomorphSingularH1Equiv_apply (h : X ≃ₜ Y) (a : geometricSingularH1 X) :
    geometricHomeomorphSingularH1Equiv h a=geometricSingularH1Map (⟨h,h.continuous⟩ : C(X,_)) a := rfl

def geometricOrientationCircleLoop (u : C(OrientationCircle,X)) : Path (u 0) (u 0) where
  toFun s := u (s.1 : OrientationCircle)
  continuous_toFun := u.continuous.comp
    (QuotientAddGroup.continuous_mk.comp continuous_subtype_val)
  source' := by simp
  target' := by simp [AddCircle.coe_period]

def geometricCircleHomologyClass (u : C(OrientationCircle,X)) : geometricSingularH1 X :=
  geometricLoopHomologyClass (geometricOrientationCircleLoop u)

theorem geometricCircleHomologyClass_map (f : C(X,Y)) (u : C(OrientationCircle,X)) :
    geometricSingularH1Map f (geometricCircleHomologyClass u)=
      geometricCircleHomologyClass (f.comp u) :=
  geometricLoopHomologyClass_map f (geometricOrientationCircleLoop u)

/-- The pairing uses the actual singular-homology map induced by the
specified topological marking, rather than an abstract coordinate assignment. -/
def markedGenusOneIntersection (L : PeriodPair) (h : X ≃ₜ PeriodTorus L)
    (a b : geometricSingularH1 X) : ZMod 2 :=
  torusHomologyIntersectionCoordinates L
    (geometricHomeomorphSingularH1Equiv h a) (geometricHomeomorphSingularH1Equiv h b)

theorem markedGenusOneIntersection_independent (L K : PeriodPair)
    (h : X ≃ₜ PeriodTorus L) (k : X ≃ₜ PeriodTorus K) (a b : geometricSingularH1 X) :
    markedGenusOneIntersection L h a b=markedGenusOneIntersection K k a b := by
  let e := (geometricHomeomorphSingularH1Equiv h).symm.trans
    (geometricHomeomorphSingularH1Equiv k)
  have hp := torusHomologyIntersection_linearEquiv L K e
    (geometricHomeomorphSingularH1Equiv h a) (geometricHomeomorphSingularH1Equiv h b)
  simpa only [e,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    markedGenusOneIntersection] using hp.symm

theorem markedGenusOneIntersection_eq_one_iff (L : PeriodPair)
    (h : X ≃ₜ PeriodTorus L) (a b : geometricSingularH1 X) :
    markedGenusOneIntersection L h a b=1 ↔ a≠0 ∧ b≠0 ∧ a≠b := by
  unfold markedGenusOneIntersection
  rw [torusHomologyIntersection_eq_one_iff]
  constructor
  · rintro ⟨ha,hb,hab⟩
    exact ⟨fun hz => ha (by rw [hz,map_zero]),fun hz => hb (by rw [hz,map_zero]),
      fun he => hab (congrArg (geometricHomeomorphSingularH1Equiv h) he)⟩
  · rintro ⟨ha,hb,hab⟩
    exact ⟨fun hz => ha ((geometricHomeomorphSingularH1Equiv h).map_eq_zero_iff.mp hz),
      fun hz => hb ((geometricHomeomorphSingularH1Equiv h).map_eq_zero_iff.mp hz),
      fun he => hab ((geometricHomeomorphSingularH1Equiv h).injective he)⟩

theorem markedGenusOneIntersection_disjoint (L : PeriodPair)
    (h : X ≃ₜ PeriodTorus L) (u v : C(OrientationCircle,X))
    (hd : Disjoint (range u) (range v)) :
    markedGenusOneIntersection L h (geometricCircleHomologyClass u)
      (geometricCircleHomologyClass v)=0 := by
  have hh : Disjoint (range ((⟨h,h.continuous⟩ : C(X,_)).comp u))
      (range ((⟨h,h.continuous⟩ : C(X,_)).comp v)) := by
    rw [Set.disjoint_left]
    rintro x ⟨s,rfl⟩ ⟨t,ht⟩
    apply Set.disjoint_left.mp hd ⟨s,rfl⟩
    exact ⟨t,h.injective ht⟩
  unfold markedGenusOneIntersection
  rw [geometricHomeomorphSingularH1Equiv_apply,geometricHomeomorphSingularH1Equiv_apply,
    geometricCircleHomologyClass_map,geometricCircleHomologyClass_map]
  exact disjoint_torus_circles_homology_pairing_zero L _ _ hh

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.markedGenusOneIntersection_independent
#print axioms TwoAxisHelicoid.Paper.markedGenusOneIntersection_disjoint
