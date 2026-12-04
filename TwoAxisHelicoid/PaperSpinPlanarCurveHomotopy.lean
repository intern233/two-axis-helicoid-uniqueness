import TwoAxisHelicoid.PaperSpinRoundCircleIndices
import Mathlib.Topology.Maps.Proper.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex SpinClosedScalarLoops
open scoped Topology

/-- Integer winding is unchanged in any connected continuous family of
closed nonzero scalars. The uniform perturbation neighborhood comes from
compactness of the parameter circle. -/
theorem spin_family_winding_constant {P : Type*} [TopologicalSpace P] [PreconnectedSpace P]
    (s : P → W) (cont : Continuous (fun (p : P × unitInterval) => (s p.1).val p.2)) (a b : P) :
    wind (s a)=wind (s b) := by
  have lc : IsLocallyConstant (fun p => wind (s p)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    let bad := {p : P × unitInterval | ‖(s t).val p.2‖ ≤ ‖(s p.1).val p.2-(s t).val p.2‖}
    have ct : Continuous (fun p : P × unitInterval => (s t).val p.2) := (s t).val.continuous.comp continuous_snd
    have closed : IsClosed bad := isClosed_le ct.norm ((cont.sub ct).norm)
    have absent : t ∉ Prod.fst '' bad := by
      rintro ⟨⟨v,u⟩,h,eq⟩
      change v=t at eq
      subst v
      change ‖(s t).val u‖ ≤ ‖(s t).val u-(s t).val u‖ at h
      simp only [sub_self,norm_zero] at h
      exact (not_le_of_gt (norm_pos_iff.mpr ((s t).property.1 u))) h
    filter_upwards [(isClosedMap_fst_of_compactSpace _ closed).isOpen_compl.mem_nhds absent] with v hv
    apply spin_wind_of_close
    intro u
    apply lt_of_not_ge
    intro ge
    exact hv ⟨(v,u),ge,rfl⟩
  exact IsLocallyConstant.iff_is_const.mp lc a b
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_family_winding_constant
