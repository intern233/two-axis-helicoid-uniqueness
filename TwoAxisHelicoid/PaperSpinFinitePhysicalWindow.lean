import TwoAxisHelicoid.PaperSpinPhysicalChartWindows

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {F : X→Z}

structure SpinFinitePhysicalWindow (Q : X → SpinMarkedSurfacePatch F) (center : X) (p : ℝ) where
  index : Finset X
  includes_mark : center∈index
  window : ∀ i : index, SpinPhysicalChartWindow (Q i.1) p
  time : Set ℝ
  time_open : IsOpen time
  center_time : p∈time
  reads : ∀ i, time ⊆ (window i).time
  covers : ∀ x : X, ∃ i, x∈(window i).physical

theorem spinFinitePhysicalWindow_exists [CompactSpace X] (Q : X→SpinMarkedSurfacePatch F) (centers : ∀ x, (Q x).center=x)
    (center : X) {p : ℝ} (hp : p∈Icc 0 1) : Nonempty (SpinFinitePhysicalWindow Q center p) := by
  classical
  let W (x : X) := (spinPhysicalChartWindow_exists (Q x) hp).some
  have hcover : (univ : Set X) ⊆ ⋃ x, (W x).physical := by
    intro x _
    exact mem_iUnion.mpr ⟨x,by simpa only [centers] using (W x).center_inside⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x=> (W x).physical) (fun x=>(W x).physical_open) hcover
  let J := insert center s
  let time := ⋂ j∈J, (W j).time
  refine ⟨{
    index := J
    includes_mark := Finset.mem_insert_self _ _
    window := fun i=>W i.1
    time := time
    time_open := isOpen_biInter_finset (fun j _=>(W j).time_open)
    center_time := mem_iInter.mpr (fun j=>mem_iInter.mpr (fun _=>(W j).center_time))
    reads := fun i t ht => mem_iInter.mp (mem_iInter.mp ht i.1) i.2
    covers := ?_ }⟩
  intro x
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hs (mem_univ x))
  obtain ⟨his,hx⟩ := mem_iUnion.mp hi
  exact ⟨⟨i,Finset.mem_insert_of_mem his⟩,hx⟩

variable {Q : X → SpinMarkedSurfacePatch F} {center : X} {p : ℝ} (B : SpinFinitePhysicalWindow Q center p)

def SpinFinitePhysicalWindow.chart (t : B.time) (i : B.index) : OpenPartialHomeomorph X ℂ :=
  (B.window i).chart ⟨t.1,B.reads i t.2⟩

theorem SpinFinitePhysicalWindow.covers_chart (t : B.time) (x : X) : ∃ i, x∈(B.chart t i).source := by
  obtain ⟨i,hi⟩ := B.covers x
  exact ⟨i,(B.window i).physical_in_source _ hi⟩

theorem SpinFinitePhysicalWindow.target (t : B.time) (i : B.index) :
    (B.chart t i).target = ball 0 (2*(B.window i).radius) := rfl

theorem SpinFinitePhysicalWindow.covers_core (t : B.time) (x : X) :
    ∃ i, x∈(B.chart t i).source ∧ B.chart t i x ∈ closedBall 0 (B.window i).radius := by
  obtain ⟨i,hi⟩ := B.covers x
  exact ⟨i,(B.window i).physical_in_source _ hi,ball_subset_closedBall ((B.window i).read_core _ x hi)⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinFinitePhysicalWindow_exists
#print axioms TwoAxisHelicoid.Paper.SpinFinitePhysicalWindow.covers_core
