import TwoAxisHelicoid.PaperRawSingleSheetCompactContinuousLift
import TwoAxisHelicoid.PaperTorusAllEndLoopPeriods

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

theorem compact_lifts_avoid_every_original_core {I M:Type*} [TopologicalSpace M] {l:Filter I} {K:Set E3}
    (ck:IsCompact K) (off:(0:E3)∉K) (X:M→E3) (cx:Continuous X) (a:I→ℝ)
    (small:Tendsto a l (𝓝 0)) (g:I→E3→M) (conv:TendstoUniformlyOn (fun j z=>a j • X (g j z)) id l K)
    (C:Set M) (cc:IsCompact C):∀ᶠ j in l,∀z∈K,g j z∉C:=by
  obtain ⟨r,rp,away⟩:=Metric.isOpen_iff.mp ck.isClosed.isOpen_compl 0 off
  obtain ⟨boundR,ub⟩:=(cc.image cx).isBounded.subset_ball (0:E3)
  let D:=max 1 boundR
  have dp:0<D:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have bound {x:M} (m:x∈C):‖X x‖≤D:=by
    have h:=ub (mem_image_of_mem X m)
    rw [mem_ball,dist_zero_right] at h
    exact h.le.trans (le_max_right 1 _)
  have a0:Tendsto (fun j=>|a j| * D) l (𝓝 0):=by simpa using small.abs.mul_const D
  filter_upwards [a0 (Iio_mem_nhds (show (0:ℝ)<r/2 by linarith)),Metric.tendstoUniformlyOn_iff.mp conv (r/2) (by linarith)] with j aj uni
  intro z zk gc
  have ex:‖a j • X (g j z)‖<r/2:=by
    rw [norm_smul,Real.norm_eq_abs];exact (mul_le_mul_of_nonneg_left (bound gc) (abs_nonneg _)).trans_lt aj
  have ht:=dist_triangle z (a j • X (g j z)) 0
  have d:dist z (a j • X (g j z))<r/2:=uni z zk
  rw [dist_zero_right,dist_zero_right] at ht
  exact away (mem_ball.mpr (by rw [dist_zero_right];linarith)) zk

theorem compact_single_sheet_lifts_have_small_fibers {I M:Type*} {l:Filter I} {K:Set E3} (g:I→E3→M) (Z:I→M→E3)
    (conv:TendstoUniformlyOn (fun j z=>Z j (g j z)) id l K) {ε:ℝ} (pos:0<ε):
    ∀ᶠ j in l,∀x∈K,∀y∈K,g j x=g j y→dist x y<ε:=by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp conv (ε/2) (by linarith)] with j good
  rintro x kx y ky eq
  have a:dist x (Z j (g j x))<ε/2:=good x kx
  have b:dist y (Z j (g j y))<ε/2:=good y ky
  rw [eq] at a
  have h:=dist_triangle x (Z j (g j y)) y
  rw [dist_comm (Z j (g j y)) y] at h
  linarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_lifts_avoid_every_original_core
#print axioms TwoAxisHelicoid.Paper.compact_single_sheet_lifts_have_small_fibers
