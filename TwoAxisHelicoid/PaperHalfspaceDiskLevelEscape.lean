import TwoAxisHelicoid.PaperOpenHalfspaceCompactSlices
import TwoAxisHelicoid.HolomorphicDiskCover
import TwoAxisHelicoid.ComplexExteriorConnected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- A continuous positive height on the open disk which takes every
positive value still takes every one of them after an arbitrary compact
set is removed. This uses the one end of the disk. -/
theorem disk_positive_height_surjective_after_compact_deletion
    {h:RiemannUnitDisk→ℝ} (ch:Continuous h) (pos:∀ w,0<h w)
    (surj:∀ t:ℝ,0<t → ∃ w,h w=t) (K:Set RiemannUnitDisk) (kc:IsCompact K)
    (t:ℝ) (ht:0<t) : ∃ w∉K,h w=t := by
  let e:ℂ ≃ₜ RiemannUnitDisk := Homeomorph.unitBall
  let f:=h ∘ e
  have cf:Continuous f:=ch.comp e.continuous
  obtain ⟨R,hr,cover⟩ := (kc.image e.symm.continuous).isBounded.subset_closedBall_lt 0 (0:ℂ)
  let C:=closedBall (0:ℂ) R
  have kc':IsCompact C:=isCompact_closedBall _ _
  have ne:C.Nonempty:=⟨0,mem_closedBall_self hr.le⟩
  obtain ⟨u,_,lu⟩:=kc'.exists_isMinOn ne cf.continuousOn
  obtain ⟨v,_,lv⟩:=kc'.exists_isMaxOn ne cf.continuousOn
  let a:=min t (f u)/2
  let b:=max t (f v)+1
  have amin : 0<min t (f u) := lt_min ht (pos (e u))
  obtain ⟨w,wa⟩:=surj a (half_pos amin)
  have ap : a < f u := (half_lt_self amin).trans_le (min_le_right _ _)
  have at' : a ≤ t := (half_lt_self amin).le.trans (min_le_left _ _)
  have top : t < b := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have bp : f v < b := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  obtain ⟨z,zb⟩:=surj b (ht.trans top)
  have wa': f (e.symm w)=a := by simpa only [f,comp_apply,Homeomorph.apply_symm_apply] using wa
  have zb': f (e.symm z)=b := by simpa only [f,comp_apply,Homeomorph.apply_symm_apply] using zb
  have outw:R<‖e.symm w‖ := by
    by_contra! no
    have this : f u ≤ f (e.symm w) := lu (mem_closedBall_zero_iff.mpr no)
    rw [wa'] at this
    exact ap.not_ge this
  have outz:R<‖e.symm z‖ := by
    by_contra! no
    have this : f (e.symm z) ≤ f v := lv (mem_closedBall_zero_iff.mpr no)
    rw [zb'] at this
    exact bp.not_ge this
  obtain ⟨s,ext,eq⟩ := (complex_norm_exterior_isPreconnected hr.le).intermediate_value₂
    (a:=e.symm w) (b:=e.symm z) outw outz cf.continuousOn (continuousOn_const (c:=t))
    (wa' ▸ at') (zb' ▸ top.le)
  refine ⟨e s,fun ins=>?_,eq⟩
  have back:=cover (mem_image_of_mem e.symm ins)
  rw [Homeomorph.symm_apply_apply] at back
  exact (show R<‖s‖ from ext).not_ge (mem_closedBall_zero_iff.mp back)

/-- Every positive planar slice of a disk proper in its open halfspace
is spatially unbounded if the height ranges over the entire positive ray. -/
theorem proper_open_halfspace_disk_each_positive_level_unbounded
    {X:RiemannUnitDisk→E3} (m:E3) (pos:∀ q,0 < inner ℝ (X q) m)
    (proper:IsProperMap (({v:E3|0 < inner ℝ v m}:Set E3).codRestrict X pos))
    (surj:∀ t:ℝ,0<t → ∃ q,inner ℝ (X q) m=t) (t:ℝ) (ht:0<t) (R:ℝ) :
    ∃ w:RiemannUnitDisk, inner ℝ (X w) m=t ∧ R<‖X w‖ := by
  have cx : Continuous X := continuous_subtype_val.comp proper.continuous
  let K:={q:RiemannUnitDisk|t ≤ inner ℝ (X q) m ∧ X q∈closedBall (0:E3) R}
  have kc : IsCompact K := open_halfspace_compact_closed_slices m pos proper ht (isCompact_closedBall 0 R)
  obtain ⟨w,out,eq⟩:=disk_positive_height_surjective_after_compact_deletion
    (cx.inner continuous_const) pos surj K kc t ht
  refine ⟨w,eq,?_⟩
  by_contra! bounded
  exact out ⟨eq.ge,mem_closedBall_zero_iff.mpr bounded⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.disk_positive_height_surjective_after_compact_deletion
#print axioms TwoAxisHelicoid.Paper.proper_open_halfspace_disk_each_positive_level_unbounded
