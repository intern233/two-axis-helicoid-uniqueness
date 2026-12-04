import TwoAxisHelicoid.PaperSpinMarkedIntervalParity
import TwoAxisHelicoid.PaperSpinFinitePhysicalWindow

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology
open scoped Topology

/-- A closed time box contained in the physical chart window and in the actual
deformation interval, whose relative interior contains the specified time
also when that time is an endpoint of the deformation. -/
structure SpinClosedTimeWindow (p:Icc (0:ℝ) 1) (W:Set ℝ) where
  l : ℝ
  u : ℝ
  contains : p.1∈Icc l u
  within : Icc l u⊆Icc (0:ℝ) 1
  legal : Icc l u⊆W
  neighborhood : ∀ᶠ t in 𝓝 p,t.1∈Icc l u

variable {p:Icc (0:ℝ) 1} {W:Set ℝ}

theorem spinClosedTimeWindow_exists (op:IsOpen W) (hp:p.1∈W) : Nonempty (SpinClosedTimeWindow p W) := by
  obtain ⟨r,hr,ball⟩:=Metric.mem_nhds_iff.mp (op.mem_nhds hp)
  let l:=max 0 (p.1-r/2)
  let u:=min 1 (p.1+r/2)
  refine ⟨⟨l,u,⟨max_le p.2.1 (by linarith),le_min p.2.2 (by linarith)⟩,?_,?_,?_⟩⟩
  · intro x hx
    exact ⟨(le_max_left ..).trans hx.1,hx.2.trans (min_le_left ..)⟩
  · intro x hx
    apply ball
    rw [mem_ball,Real.dist_eq,abs_lt]
    have low: p.1-r/2≤x:=(le_max_right ..).trans hx.1
    have high:x≤p.1+r/2:=hx.2.trans (min_le_right ..)
    constructor <;> linarith
  · have h:∀ᶠ t in 𝓝 p, t.1∈Metric.ball p.1 (r/2):=
      continuous_subtype_val.continuousAt (Metric.ball_mem_nhds _ (by linarith))
    filter_upwards [h] with t ht
    rw [mem_ball,Real.dist_eq,abs_lt] at ht
    exact ⟨max_le t.2.1 (by linarith [ht.1]),le_min t.2.2 (by linarith [ht.2])⟩

def SpinClosedTimeWindow.point (T:SpinClosedTimeWindow p W) (t:Icc T.l T.u) : Icc (0:ℝ) 1 :=
  ⟨t.1,T.within t.2⟩

def SpinClosedTimeWindow.read (T:SpinClosedTimeWindow p W) (t:Icc T.l T.u) : W :=
  ⟨t.1,T.legal t.2⟩

theorem SpinClosedTimeWindow.read_continuous (T:SpinClosedTimeWindow p W) : Continuous T.read :=
  continuous_subtype_val.subtype_mk _

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinClosedTimeWindow_exists
