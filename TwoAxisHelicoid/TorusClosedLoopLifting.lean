import TwoAxisHelicoid.LoopOrientationCircle
import TwoAxisHelicoid.TorusOrientationCirclePeriods
import Mathlib.Topology.Homotopy.Lifting

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function
open unitInterval

/-- A genuine closed circle lift gives a genuine closed path lift at
any prescribed point of the lattice fiber. -/
theorem torus_closed_circle_lift_gives_based_loop_lift
    (L : PeriodPair) {q : PeriodTorus L} (γ : Path q q)
    (u : OrientationCircle → PeriodTorus L)
    (evaluate : ∀ t : unitInterval, u (t.1 : OrientationCircle)=γ t)
    (F : C(OrientationCircle,ℂ)) (lift : periodTorusProjection L ∘ F=u)
    (e : ℂ) (basepoint : periodTorusProjection L e=q) :
    ∃ Γ : Path e e, ∀ t, periodTorusProjection L (Γ t)=γ t := by
  let δ := e-F 0
  have atZero : periodTorusProjection L (F 0)=q :=
    (congrFun lift 0).trans ((evaluate 0).trans γ.source)
  have member : δ∈L.lattice := (periodTorusProjection_eq_iff L _ _).mp (atZero.trans basepoint.symm)
  let Γ : Path e e := {
    toFun := fun t => F (t.1 : OrientationCircle)+δ
    continuous_toFun := (F.continuous.comp
      (QuotientAddGroup.continuous_mk.comp continuous_subtype_val)).add continuous_const
    source' := by change F 0+(e-F 0)=e; abel
    target' := by
      change F ((1 : ℝ) : OrientationCircle)+(e-F 0)=e
      rw [AddCircle.coe_period]
      abel }
  refine ⟨Γ,?_⟩
  intro t
  change periodTorusProjection L (F (t.1 : OrientationCircle)+δ)=γ t
  rw [periodTorusProjection_add_lattice L _ _ member]
  exact (congrFun lift (t.1 : OrientationCircle)).trans (evaluate t)

/-- The ordinary covering-space lifting criterion, with its hypotheses
discharged by actual closed lifts of arbitrary continuous circle maps. -/
theorem closed_circle_lifts_give_torus_map_lift
    {A : Type*} [TopologicalSpace A] [PathConnectedSpace A] [LocallyPathConnectedSpace A]
    (L : PeriodPair) (f : C(A,PeriodTorus L))
    (circles : ∀ u : C(OrientationCircle,A),
      ∃ F : C(OrientationCircle,ℂ), periodTorusProjection L ∘ F=f ∘ u)
    (a : A) (e : ℂ) (basepoint : periodTorusProjection L e=f a) :
    ∃ F : C(A,ℂ), F a=e ∧ periodTorusProjection L ∘ F=f := by
  have included : (FundamentalGroup.map f a).range ≤
      (FundamentalGroup.mapOfEq ⟨periodTorusProjection L,QuotientAddGroup.continuous_mk⟩ basepoint).range := by
    rintro _ ⟨⟨⟨γ⟩⟩,rfl⟩
    obtain ⟨u,evaluate,_⟩ := loop_as_orientation_circle γ
    obtain ⟨F,lift⟩ := circles u
    obtain ⟨Γ,projection⟩ := torus_closed_circle_lift_gives_based_loop_lift L
      (γ.map f.continuous) (f ∘ u) (fun t => congrArg f (evaluate t)) F lift e basepoint
    refine ⟨FundamentalGroup.fromPath (.mk Γ),?_⟩
    rw [CategoryTheory.End.ext_iff,FundamentalGroup.mapOfEq_apply,FundamentalGroup.map_apply_asHom,
      ← Path.Homotopic.Quotient.mk_map,← Path.Homotopic.Quotient.mk_cast]
    apply congrArg Path.Homotopic.Quotient.mk
    ext t
    exact projection t
  obtain ⟨F,properties,_⟩ :=
    (periodTorusProjection_isCoveringMap L).existsUnique_continuousMap_lifts_of_range_le basepoint included
  exact ⟨F,properties⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.torus_closed_circle_lift_gives_based_loop_lift
#print axioms TwoAxisHelicoid.closed_circle_lifts_give_torus_map_lift
