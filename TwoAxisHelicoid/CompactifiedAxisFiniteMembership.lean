import TwoAxisHelicoid.CompactifiedAxisReflection

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function

theorem compactified_axis_circle_finite_membership
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (T : OnePoint M ≃ₜ N) (γ : ℝ → M) (p : M) :
    T (p : OnePoint M)∈range (T ∘ OnePoint.map γ ∘ onePointRealOrientationCircle.symm) ↔ p∈range γ := by
  constructor
  · rintro ⟨c,hc⟩
    have equal : OnePoint.map γ (onePointRealOrientationCircle.symm c)=(p : OnePoint M) := T.injective hc
    generalize hr : onePointRealOrientationCircle.symm c=r at equal
    induction r using OnePoint.rec with
    | infty => simp at equal
    | coe r => exact ⟨r,OnePoint.coe_eq_coe.mp equal⟩
  · rintro ⟨t,rfl⟩
    refine ⟨onePointRealOrientationCircle (t : OnePoint ℝ),?_⟩
    change T (OnePoint.map γ (onePointRealOrientationCircle.symm
      (onePointRealOrientationCircle (t : OnePoint ℝ))))=T (γ t : OnePoint M)
    rw [Homeomorph.symm_apply_apply]
    rfl

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.compactified_axis_circle_finite_membership
