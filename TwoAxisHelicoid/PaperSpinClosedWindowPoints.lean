import TwoAxisHelicoid.PaperSpinPhysicalWindowGauges

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
open scoped Topology ContDiff Manifold
attribute [local irreducible] spinCenteredPlaneChart
variable {X Z:Type} [TopologicalSpace X] [TopologicalSpace Z] {F:X→Z} {S:SpinMarkedHolomorphicCover F}
    {mark:X} {p:Icc (0:ℝ) 1} (B:SpinFinitePhysicalWindow S.patch mark p.1) (T:SpinClosedTimeWindow p B.time)

def spinClosedWindowPoint (i:B.index) (v:Icc T.l T.u × spinWindowDisk S B i) : X :=
  (B.chart (T.read v.1) i).symm v.2.1

theorem spinClosedWindowPoint_continuous (i:B.index) : Continuous (spinClosedWindowPoint B T i) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  exact (B.window i).inverse_continuousAt ((spinWindowTime_continuous S B T i).comp continuous_fst).continuousAt
    (continuous_subtype_val.comp continuous_snd).continuousAt a.2.2

theorem spinClosedWindowPoint_in_source (i:B.index) (v:Icc T.l T.u × spinWindowDisk S B i) :
    spinClosedWindowPoint B T i v∈(S.patch i.1).src.source :=
  (S.patch i.1).src.map_target ((B.window i).inverse_valid (spinWindowTime S B T i v.1) v.2.1 v.2.2).1

def spinWindowMarkedIndex : B.index := ⟨mark,B.includes_mark⟩

theorem spinWindowCenter (i:B.index) (t:Icc T.l T.u) : i.1∈(B.chart (T.read t) i).source :=
  (B.window i).physical_in_source _ (by simpa only [S.center] using (B.window i).center_inside)

theorem spinWindowCenter_coordinate (i:B.index) (t:Icc T.l T.u) : B.chart (T.read t) i i.1=0 := by
  change spinCenteredPlaneChart _ _ ((S.patch i.1).src i.1)=0
  have eq : (S.patch i.1).src i.1=0:=by simpa only [S.center] using (S.patch i.1).zero
  rw [eq]
  exact spinCenteredPlaneChart_zero _ _

theorem spinClosedWindowPoint_zero (i:B.index) (t:Icc T.l T.u) (h:0∈spinWindowDisk S B i) :
    spinClosedWindowPoint B T i (t,⟨0,h⟩)=i.1 := by
  change (B.chart (T.read t) i).symm 0=i.1
  rw [←spinWindowCenter_coordinate B T i t]
  exact (B.chart (T.read t) i).left_inv (spinWindowCenter B T i t)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinClosedWindowPoint_continuous
#print axioms TwoAxisHelicoid.Paper.spinClosedWindowPoint_zero
