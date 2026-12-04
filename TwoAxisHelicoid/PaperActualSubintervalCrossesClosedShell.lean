import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
/-- Without monotonicity, a continuous function crossing an entire
band does so once on a genuine closed subinterval that stays in the
band: first reach the upper edge and last reach the lower edge before it. -/
theorem actual_subinterval_crosses_closed_band {f:ℝ→ℝ} {x y a b:ℝ} (xy:x≤y) (ab:a≤b)
    (cf:ContinuousOn f (Icc x y)) (lo:f x≤a) (hi:b≤f y) :
    ∃u v:ℝ,x≤u ∧ u≤v ∧ v≤y ∧ f u=a ∧ f v=b ∧ ∀z∈Icc u v,f z∈Icc a b := by
  let B:={z∈Icc x y|f z=b}
  have cb:IsClosed B:=cf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  obtain ⟨z,zxy,eq⟩:=intermediate_value_Icc xy cf (show b∈Icc (f x) (f y) from ⟨lo.trans ab,hi⟩)
  obtain ⟨v,hv,minV⟩:=(isCompact_Icc.of_isClosed_subset cb (fun _ h=>h.1)).exists_isMinOn
    (show B.Nonempty from ⟨z,zxy,eq⟩) continuous_id.continuousOn
  have sub:Icc x v⊆Icc x y:=Icc_subset_Icc le_rfl hv.1.2
  let A:={z∈Icc x v|f z=a}
  have ca:IsClosed A:=(cf.mono sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  obtain ⟨z,zxv,eq⟩:=intermediate_value_Icc hv.1.1 (cf.mono sub) (show a∈Icc (f x) (f v) from ⟨lo,hv.2.symm ▸ ab⟩)
  obtain ⟨u,hu,maxU⟩:=(isCompact_Icc.of_isClosed_subset ca (fun _ h=>h.1)).exists_isMaxOn
    (show A.Nonempty from ⟨z,zxv,eq⟩) continuous_id.continuousOn
  refine ⟨u,v,hu.1.1,hu.1.2,hv.1.2,hu.2,hv.2,?_⟩
  intro z hz
  have xz:=hu.1.1.trans hz.1
  have zy:=hz.2.trans hv.1.2
  constructor
  · by_contra! low
    obtain ⟨w,zw,aw⟩:=intermediate_value_Icc hz.2 (cf.mono (Icc_subset_Icc xz hv.1.2))
      (show a∈Icc (f z) (f v) from ⟨low.le,hv.2.symm ▸ ab⟩)
    have wu:w≤u:=isMaxOn_iff.mp maxU w ⟨⟨xz.trans zw.1,zw.2⟩,aw⟩
    have eq:z=u:=hz.1.antisymm' (zw.1.trans wu)
    exact low.ne (eq ▸ hu.2)
  · by_contra! high
    obtain ⟨w,zw,bw⟩:=intermediate_value_Icc xz (cf.mono (Icc_subset_Icc le_rfl zy))
      (show b∈Icc (f x) (f z) from ⟨lo.trans ab,high.le⟩)
    have vw:v≤w:=isMinOn_iff.mp minV w ⟨⟨zw.1,zw.2.trans zy⟩,bw⟩
    have eq:z=v:=hz.2.antisymm (vw.trans zw.2)
    exact high.ne (eq ▸ hv.2.symm)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_subinterval_crosses_closed_band

