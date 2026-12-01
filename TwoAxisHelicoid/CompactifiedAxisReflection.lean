import TwoAxisHelicoid.OrientationCircleInvolution

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function

theorem onePoint_conjugated_axis_reflection
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (T : OnePoint M ≃ₜ N) (f : M ≃ₜ M) (involutive : Involutive f)
    (γ : ℝ → M) (fixed : ∀ p, f p=p ↔ p∈range γ) :
    Involutive (T.symm.trans (f.onePointCongr.trans T)) ∧
      ∀ q, (T.symm.trans (f.onePointCongr.trans T)) q=q ↔
        q∈range (T ∘ OnePoint.map γ ∘ onePointRealOrientationCircle.symm) := by
  have square (p : OnePoint M) : f.onePointCongr (f.onePointCongr p)=p := by
    induction p using OnePoint.rec with
    | infty => rfl
    | coe p => exact congrArg (OnePoint.some : M → OnePoint M) (involutive p)
  have fixedBar (p : OnePoint M) : f.onePointCongr p=p ↔ p∈range (OnePoint.map γ) := by
    induction p using OnePoint.rec with
    | infty => exact ⟨fun _ => ⟨OnePoint.infty,rfl⟩,fun _ => rfl⟩
    | coe p =>
      constructor
      · intro hp
        obtain ⟨t,ht⟩ := (fixed p).mp (OnePoint.coe_eq_coe.mp hp)
        exact ⟨(t : OnePoint ℝ),congrArg (OnePoint.some : M → OnePoint M) ht⟩
      · rintro ⟨t,ht⟩
        induction t using OnePoint.rec with
        | infty => simp at ht
        | coe t =>
          exact congrArg (OnePoint.some : M → OnePoint M)
            ((fixed p).mpr ⟨t,OnePoint.coe_eq_coe.mp ht⟩)
  constructor
  · intro q
    change T (f.onePointCongr (T.symm (T (f.onePointCongr (T.symm q)))) )=q
    rw [T.symm_apply_apply,square,T.apply_symm_apply]
  · intro q
    constructor
    · intro hq
      have h : f.onePointCongr (T.symm q)=T.symm q := by
        exact T.injective (hq.trans (T.apply_symm_apply q).symm)
      obtain ⟨c,hc⟩ := (fixedBar _).mp h
      refine ⟨onePointRealOrientationCircle c,?_⟩
      change T (OnePoint.map γ (onePointRealOrientationCircle.symm
        (onePointRealOrientationCircle c)))=q
      rw [Homeomorph.symm_apply_apply,hc,T.apply_symm_apply]
    · rintro ⟨c,rfl⟩
      change T (f.onePointCongr (T.symm (T (OnePoint.map γ
        (onePointRealOrientationCircle.symm c)))) )=T (OnePoint.map γ
        (onePointRealOrientationCircle.symm c))
      rw [T.symm_apply_apply,(fixedBar _).mpr (mem_range_self _)]

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.onePoint_conjugated_axis_reflection
