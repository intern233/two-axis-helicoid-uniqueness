import TwoAxisHelicoid.PaperSpinDipoleCutCoordinate
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Complex
open scoped Topology
variable {Y:Type} [TopologicalSpace Y] [T2Space Y]
def spinSlitPoint (x s:ℝ):ℂ:=(x:ℂ)+(s:ℂ)*I
@[simp] theorem spin_slit_point_re (x s:ℝ):(spinSlitPoint x s).re=x:=by simp [spinSlitPoint]
@[simp] theorem spin_slit_point_im (x s:ℝ):(spinSlitPoint x s).im=s:=by simp [spinSlitPoint]
theorem spin_slit_point_mem_disk {x s:ℝ} (hx:x∈Icc (0:ℝ) 1) (hs:|s|≤1/4):spinSlitPoint x s∈closedBall 0 2:=by
  rw [mem_closedBall,dist_zero_right]
  have bound:=Complex.norm_le_abs_re_add_abs_im (spinSlitPoint x s)
  simp only [spin_slit_point_re,spin_slit_point_im,abs_of_nonneg hx.1] at bound
  linarith [hx.2]
def spinSurfaceSlitCut (e:OpenPartialHomeomorph Y ℂ) (s:ℝ) (y:Y):OrientationCircle:=by
  classical exact if y∈e.source then spinSlitCut s (e y) else ((1/2:ℝ):OrientationCircle)

variable (e:OpenPartialHomeomorph Y ℂ) {s:ℝ}
omit [T2Space Y] in
theorem spinSurfaceSlitCut_zero (y:Y):spinSurfaceSlitCut e s y=0 ↔ y∈e.source ∧ (e y).re∈Ioo 0 1 ∧ (e y).im=s:=by
  classical
  by_cases ys:y∈e.source
  · simp [spinSurfaceSlitCut,ys,spin_slit_zero_iff]
  · rw [spinSurfaceSlitCut,ite_eq_right ys];exact iff_of_false spinCollarCut_base_ne_zero (fun h=>ys h.1)

theorem spinSurfaceSlitCut_continuousAt (big:closedBall (0:ℂ) 2⊆e.target) (sb:|s|≤1/4) (y:Y)
    (n0:y≠e.symm (spinSlitPoint 0 s)) (n1:y≠e.symm (spinSlitPoint 1 s)):ContinuousAt (spinSurfaceSlitCut e s) y:=by
  classical
  by_cases ys:y∈e.source
  · have avoid (a:ℝ) (ne:y≠e.symm (spinSlitPoint a s)) (h:(e y).re=a): (e y).im≠s:=by
      intro h'
      have eq:e y=spinSlitPoint a s:=Complex.ext (by simpa using h) (by simpa using h')
      exact ne ((e.left_inv ys).symm.trans (congrArg e.symm eq))
    apply ((spin_slit_continuous_off_poles (avoid 0 n0) (avoid 1 n1)).comp (e.continuousAt ys)).congr
    filter_upwards [e.open_source.mem_nhds ys] with w hw
    simp [spinSurfaceSlitCut,hw]
  · let K:=e.symm '' closedBall (0:ℂ) (3/2)
    have inc:closedBall (0:ℂ) (3/2)⊆e.target:=(closedBall_subset_closedBall (by norm_num : (3/2:ℝ)≤2)).trans big
    have cl:IsClosed K:=((isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono inc)).isClosed
    have out:y∉K:=by rintro ⟨z,hz,rfl⟩;exact ys (e.map_target (inc hz))
    apply (show ContinuousAt (fun _:Y=>((1/2:ℝ):OrientationCircle)) y from continuousAt_const).congr
    filter_upwards [cl.isOpen_compl.mem_nhds out] with w hw
    by_cases ws:w∈e.source
    · have far:e w∉closedBall 0 (3/2):=fun h=>hw ⟨e w,h,e.left_inv ws⟩
      have far':3/2≤‖e w‖:=by simp only [mem_closedBall,dist_zero_right,not_le] at far;exact far.le
      simp [spinSurfaceSlitCut,ws,spin_slit_fixed_outside sb far']
    · simp [spinSurfaceSlitCut,ws]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinSurfaceSlitCut_continuousAt
