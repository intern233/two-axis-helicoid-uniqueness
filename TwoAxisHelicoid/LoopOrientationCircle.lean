import TwoAxisHelicoid.PlaneOrientationCircleDegree
import Mathlib.Topology.Path

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function
open unitInterval

/-- An arbitrary genuine based loop descends to the ordinary circle,
with exactly its actual image and parametrization on the unit interval. -/
theorem loop_as_orientation_circle {X : Type*} [TopologicalSpace X]
    {x : X} (γ : Path x x) :
    ∃ u : C(OrientationCircle,X),
      (∀ t : unitInterval, u (t.1 : OrientationCircle)=γ t) ∧ range u=range γ := by
  let u : C(OrientationCircle,X) := ⟨AddCircle.liftIco (1 : ℝ) 0 γ.extend,
    AddCircle.liftIco_zero_continuous (by rw [γ.extend_zero,γ.extend_one]) γ.extend.continuous.continuousOn⟩
  have evaluate (t : unitInterval) : u (t.1 : OrientationCircle)=γ t := by
    by_cases lt : t.1<1
    · exact (AddCircle.liftIco_zero_coe_apply ⟨t.2.1,lt⟩).trans (γ.extend_extends' t)
    · have eq : t=1 := Subtype.ext (le_antisymm t.2.2 (le_of_not_gt lt))
      subst t
      change AddCircle.liftIco (1 : ℝ) 0 γ.extend ((1 : ℝ) : OrientationCircle)=γ 1
      rw [show ((1 : ℝ) : OrientationCircle)=0 by simp]
      have atZero := AddCircle.liftIco_zero_coe_apply (f := γ.extend)
        (show (0 : ℝ)∈Ico 0 1 from ⟨le_rfl,zero_lt_one⟩)
      exact atZero.trans (γ.extend_zero.trans γ.target.symm)
  refine ⟨u,evaluate,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨c,rfl⟩
    rw [← γ.extend_range]
    exact ⟨(AddCircle.equivIco (1 : ℝ) 0 c).1,rfl⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨(t.1 : OrientationCircle),evaluate t⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.loop_as_orientation_circle
