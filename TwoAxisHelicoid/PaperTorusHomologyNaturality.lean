import TwoAxisHelicoid.PaperTorusHomologyQuadratic

/-! The alternating pairing on genuine torus singular H₁ is independent
of all period coordinates and is preserved by the actual singular-homology
map induced by every homeomorphism of quotient tori. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology CategoryTheory AlgebraicTopology
open scoped Topology
set_option maxHeartbeats 1500000

private theorem torusIntersectionModTwo_eq_one_iff (v w : ZMod 2 × ZMod 2) :
    torusIntersectionModTwo v w=1 ↔ v≠0 ∧ w≠0 ∧ v≠w := by
  rcases v with ⟨x,y⟩
  rcases w with ⟨z,t⟩
  rcases zmod_two_cases x with rfl | rfl <;> rcases zmod_two_cases y with rfl | rfl <;>
    rcases zmod_two_cases z with rfl | rfl <;> rcases zmod_two_cases t with rfl | rfl <;> decide

theorem torusHomologyIntersection_eq_one_iff (L : PeriodPair) (a b : torusSingularH1 L) :
    torusHomologyIntersectionCoordinates L a b=1 ↔ a≠0 ∧ b≠0 ∧ a≠b := by
  unfold torusHomologyIntersectionCoordinates
  rw [torusIntersectionModTwo_eq_one_iff]
  constructor
  · rintro ⟨ha,hb,hab⟩
    exact ⟨fun h => ha (by rw [h,map_zero]),fun h => hb (by rw [h,map_zero]),
      fun h => hab (congrArg (torusSingularH1Equiv L) h)⟩
  · rintro ⟨ha,hb,hab⟩
    exact ⟨fun h => ha ((torusSingularH1Equiv L).map_eq_zero_iff.mp h),
      fun h => hb ((torusSingularH1Equiv L).map_eq_zero_iff.mp h),
      fun h => hab ((torusSingularH1Equiv L).injective h)⟩

theorem torusHomologyIntersection_linearEquiv (L K : PeriodPair)
    (e : torusSingularH1 L ≃ₗ[ZMod 2] torusSingularH1 K) (a b : torusSingularH1 L) :
    torusHomologyIntersectionCoordinates K (e a) (e b)=torusHomologyIntersectionCoordinates L a b := by
  have h : torusHomologyIntersectionCoordinates K (e a) (e b)=1 ↔
      torusHomologyIntersectionCoordinates L a b=1 := by
    rw [torusHomologyIntersection_eq_one_iff,torusHomologyIntersection_eq_one_iff]
    constructor
    · rintro ⟨ha,hb,hab⟩
      exact ⟨fun h => ha (by rw [h,map_zero]),fun h => hb (by rw [h,map_zero]),
        fun h => hab (congrArg e h)⟩
    · rintro ⟨ha,hb,hab⟩
      exact ⟨fun h => ha (e.map_eq_zero_iff.mp h),
        fun h => hb (e.map_eq_zero_iff.mp h),fun h => hab (e.injective h)⟩
  rcases zmod_two_cases (torusHomologyIntersectionCoordinates K (e a) (e b)) with h1 | h1 <;>
    rcases zmod_two_cases (torusHomologyIntersectionCoordinates L a b) with h2 | h2 <;> simp_all

/-- The actual functorial H₁ isomorphism, not a chosen coordinate map. -/
def torusHomeomorphSingularH1Equiv (L K : PeriodPair) (h : PeriodTorus L ≃ₜ PeriodTorus K) :
    torusSingularH1 L ≃ₗ[ZMod 2] torusSingularH1 K :=
  (((singularHomologyFunctor (ModuleCat (ZMod 2)) 1).obj spinCoefficient).mapIso
    (TopCat.isoOfHomeo h)).toLinearEquiv

theorem torusHomologyIntersection_homeomorph (L K : PeriodPair)
    (h : PeriodTorus L ≃ₜ PeriodTorus K) (a b : torusSingularH1 L) :
    torusHomologyIntersectionCoordinates K
      (torusHomeomorphSingularH1Equiv L K h a) (torusHomeomorphSingularH1Equiv L K h b)=
        torusHomologyIntersectionCoordinates L a b :=
  torusHomologyIntersection_linearEquiv L K (torusHomeomorphSingularH1Equiv L K h) a b

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.torusHomologyIntersection_linearEquiv
#print axioms TwoAxisHelicoid.Paper.torusHomologyIntersection_homeomorph
