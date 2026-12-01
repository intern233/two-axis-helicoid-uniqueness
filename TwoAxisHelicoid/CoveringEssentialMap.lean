import Mathlib.Topology.Homotopy.Lifting

/-! Detect actual nontrivial homotopy and fundamental-group classes by the
absence of a continuous lift through an actual covering. -/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function
open unitInterval

theorem nullhomotopic_map_has_cover_lift
    {A E X : Type*} [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (cover : IsCoveringMap p) (u : C(A,X)) (e : E)
    (null : ContinuousMap.Homotopic u (.const A (p e))) :
    ∃ F : C(A,E), p ∘ F=u := by
  obtain ⟨H⟩ := null.symm
  have start (a : A) : H.toContinuousMap (0,a)=p ((ContinuousMap.const A e) a) :=
    H.apply_zero a
  let lifted := cover.liftHomotopy H.toContinuousMap (.const A e) start
  refine ⟨⟨fun a => lifted (1,a),lifted.continuous.comp (continuous_const.prodMk continuous_id)⟩,?_⟩
  funext a
  exact (congrFun (cover.liftHomotopy_lifts H.toContinuousMap (.const A e) start) (1,a)).trans
    (H.apply_one a)

theorem no_cover_lift_nontrivial_fundamental_group_image
    {A E X : Type*} [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace X]
    [PathConnectedSpace A] [LocallyPathConnectedSpace A]
    {p : E → X} (cover : IsCoveringMap p) (u : C(A,X))
    (a : A) (e : E) (basepoint : p e=u a)
    (noLift : ¬∃ F : C(A,E), p ∘ F=u) :
    ∃ c : FundamentalGroup A a, FundamentalGroup.map u a c≠1 := by
  by_contra trivial
  push Not at trivial
  have included : (FundamentalGroup.map u a).range ≤
      (FundamentalGroup.mapOfEq ⟨p,cover.continuous⟩ basepoint).range := by
    rintro _ ⟨c,rfl⟩
    rw [trivial c]
    exact Subgroup.one_mem _
  obtain ⟨F,⟨_,lift⟩,_⟩ := cover.existsUnique_continuousMap_lifts_of_range_le basepoint included
  exact noLift ⟨F,lift⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.nullhomotopic_map_has_cover_lift
#print axioms TwoAxisHelicoid.no_cover_lift_nontrivial_fundamental_group_image
