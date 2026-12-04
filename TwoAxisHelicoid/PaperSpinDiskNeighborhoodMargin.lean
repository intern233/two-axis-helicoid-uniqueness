import TwoAxisHelicoid.PaperSpinOrientedDiskMatching
import TwoAxisHelicoid.PaperSpinTransportSphereDisk
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
noncomputable section
namespace TwoAxisHelicoid.Paper.SpinParamDisk
open Set Function Filter Topology Metric
open scoped ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
variable (C:SpinParamDisk Y)

theorem enlarged_inside_open {r:ℝ} (rp:0<r) (room:r<C.radius) {U:Set Y} (op:IsOpen U) (sub:C.disk r⊆U):
    ∃b:ℝ,r<b ∧ b<C.radius ∧ C.disk b⊆U:=by
  let V:=C.chart.target∩C.chart.symm ⁻¹' U
  have vo:IsOpen V:=isOpen_iff_mem_nhds.mpr (fun z h=>
    Filter.inter_mem (C.chart.open_target.mem_nhds h.1) (C.chart.symm.toOpenPartialHomeomorph.continuousAt h.1 (op.mem_nhds h.2)))
  have vs:closedBall (0:ℂ) r⊆V:=fun z h=>⟨C.domain (closedBall_subset_closedBall room.le h),sub ⟨z,h,rfl⟩⟩
  obtain ⟨e,ep,ev⟩:=(isCompact_closedBall (0:ℂ) r).exists_cthickening_subset_open vo vs
  rw [cthickening_closedBall ep.le rp.le] at ev
  obtain ⟨b,rb,bt⟩:=exists_between (lt_min (lt_add_of_pos_left r ep) room)
  refine ⟨b,rb,bt.trans_le (min_le_right _ _),?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact (ev (closedBall_subset_closedBall (bt.le.trans (min_le_left _ _)) hz)).2

def shrinkDisk {b:ℝ} (bp:0<b) (br:b≤C.radius):SpinParamDisk Y where
  chart:=C.chart
  radius:=b
  radius_pos:=bp
  domain:=(closedBall_subset_closedBall br).trans C.domain
  orientation:=C.orientation

theorem disk_germs_from_parameters {X:Type} [TopologicalSpace X] {F G:Y→X} {r b:ℝ}
    (rb:r<b) (bc:b≤C.radius) (matchParams:∀z:ℂ,‖z‖≤b→F (C.chart.symm z)=G (C.chart.symm z)):
    ∀p∈C.disk r,F=ᶠ[𝓝 p] G:=by
  rintro _ ⟨u,hu,rfl⟩
  have ut:u∈C.chart.target:=C.domain (closedBall_subset_closedBall (rb.le.trans bc) hu)
  have ox:IsOpen (C.chart.symm '' ball (0:ℂ) b):=C.chart.symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball
    (ball_subset_closedBall.trans ((closedBall_subset_closedBall bc).trans C.domain))
  have near:C.chart.symm u∈C.chart.symm '' ball (0:ℂ) b:=⟨u,lt_of_le_of_lt (show dist u 0≤r from hu) rb,rfl⟩
  filter_upwards [ox.mem_nhds near] with y hy
  obtain ⟨z,hz,rfl⟩:=hy
  exact matchParams z (by rw [←dist_zero_right z];exact (show dist z 0<b from hz).le)

end TwoAxisHelicoid.Paper.SpinParamDisk
#print axioms TwoAxisHelicoid.Paper.SpinParamDisk.enlarged_inside_open
#print axioms TwoAxisHelicoid.Paper.SpinParamDisk.disk_germs_from_parameters
