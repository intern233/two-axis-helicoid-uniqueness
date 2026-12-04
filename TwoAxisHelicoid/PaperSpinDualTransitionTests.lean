import TwoAxisHelicoid.PaperLocalizedSpinDualPairing

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Bundle Complex MeasureTheory
open scoped Topology Manifold ContDiff

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable {E : Y → Type*} [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
variable (P : SpinDbarPatchCover E) (i j : P.points)

def spinDualOverlap : Set Y := interior (tsupport (P.weight i)) ∩ interior (tsupport (P.weight j))
def spinDualPlaneOverlap : Set ℂ := (chartAt ℂ i.val) '' spinDualOverlap P i j

omit [T2Space Y] [CompactSpace Y] [IsManifold 𝓘(ℂ) ω Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
  [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)] [VectorBundle ℂ ℂ E] in
theorem spinDualPlaneOverlap_open : IsOpen (spinDualPlaneOverlap P i j) :=
  (chartAt ℂ i.val).isOpen_image_of_subset_source (isOpen_interior.inter isOpen_interior)
    (fun _ h=>(P.inside i (interior_subset h.1)).1)

omit [T2Space Y] [CompactSpace Y] [IsManifold 𝓘(ℂ) ω Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
  [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)] [VectorBundle ℂ ℂ E] in
theorem spinDualPlaneOverlap_subset : spinDualPlaneOverlap P i j ⊆ spinDbarPlaneSource P i :=
  image_mono (fun _ h=>interior_subset h.1)

omit [T2Space Y] [CompactSpace Y] [IsManifold 𝓘(ℂ) ω Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
  [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)] [VectorBundle ℂ ℂ E] in
theorem spinDualPlaneOverlap_char {z : ℂ} (h : z∈spinDualPlaneOverlap P i j) :
    z∈(chartAt ℂ i.val).target ∧ (chartAt ℂ i.val).symm z∈spinDualOverlap P i j := by
  obtain ⟨y,hy,rfl⟩ := h
  have ys := (P.inside i (interior_subset hy.1)).1
  rw [(chartAt ℂ i.val).left_inv ys]
  exact ⟨(chartAt ℂ i.val).map_source ys,hy⟩

def spinSwitchTest (v : ℂ → ℂ) : ℂ → ℂ := by
  classical
  let d := chartAt ℂ j.val
  exact (d '' spinLocalChartDomain E j.val).indicator
    (fun z=>spinDbarPushCoeff (E:=E) i.val j.val (fun (_ : Unit) w=>v w) () (d.symm z))

omit [T2Space Y] [CompactSpace Y] [IsManifold 𝓘(ℂ) ω Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
  [∀ b,Module ℂ (E b)] [VectorBundle ℂ ℂ E] in
theorem spinSwitchTest_at (v : ℂ → ℂ) {y : Y} (hy : y∈spinLocalChartDomain E j.val) :
    spinSwitchTest P i j v (chartAt ℂ j.val y) = spinDbarPushCoeff (E:=E) i.val j.val (fun (_ : Unit) w=>v w) () y := by
  unfold spinSwitchTest
  rw [indicator_of_mem (mem_image_of_mem _ hy),(chartAt ℂ j.val).left_inv hy.1]

variable (v : ℂ → ℂ) (sm : ContDiff ℝ ∞ v) (sp : HasCompactSupport v)
  (core : tsupport v ⊆ spinDualPlaneOverlap P i j)

omit [T2Space Y] [CompactSpace Y] [IsManifold 𝓘(ℂ) ω Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
  [∀ b,Module ℂ (E b)] [VectorBundle ℂ ℂ E] in
theorem spinSwitchTest_support : Function.support (spinSwitchTest P i j v) ⊆
    (chartAt ℂ j.val) '' ((chartAt ℂ i.val).symm '' tsupport v) := by
  classical
  intro z hz
  let V := (chartAt ℂ j.val) '' spinLocalChartDomain E j.val
  by_cases vz : z∈V
  · obtain ⟨y,hy,eq⟩ := vz
    have nz : spinDbarPushCoeff (E:=E) i.val j.val (fun (_ : Unit) w=>v w) () y≠0 := by
      rw [←spinSwitchTest_at P i j v hy,eq];exact hz
    by_cases yi : y∈spinLocalChartDomain E i.val
    · have non : v (chartAt ℂ i.val y)≠0 := fun no=>nz (by simp [spinDbarPushCoeff,yi,no])
      exact ⟨y,⟨_,subset_closure non,(chartAt ℂ i.val).left_inv yi.1⟩,eq⟩
    · exact False.elim (nz (by simp [spinDbarPushCoeff,yi]))
  · exact False.elim (hz (by unfold spinSwitchTest;rw [indicator_of_notMem (show z∉V from vz)]))

include core in
omit [T2Space Y] [CompactSpace Y] [IsManifold 𝓘(ℂ) ω Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
  [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)] [VectorBundle ℂ ℂ E] in
theorem spinSwitchTest_transported_core : (chartAt ℂ j.val) '' ((chartAt ℂ i.val).symm '' tsupport v) ⊆ spinDualPlaneOverlap P j i := by
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  have ww := (spinDualPlaneOverlap_char P i j (core hz)).2
  exact mem_image_of_mem _ ⟨ww.2,ww.1⟩

include core in
omit [T2Space Y] [CompactSpace Y] [IsManifold 𝓘(ℂ) ω Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
  [∀ b,Module ℂ (E b)] [VectorBundle ℂ ℂ E] in
theorem spinSwitchTest_supported : Function.support (spinSwitchTest P i j v) ⊆ spinDbarPlaneSource P j :=
  (spinSwitchTest_support P i j v).trans ((spinSwitchTest_transported_core P i j v core).trans (spinDualPlaneOverlap_subset P j i))

include sm sp core in
omit [CompactSpace Y] in
theorem spinSwitchTest_smooth : ContDiff ℝ ∞ (spinSwitchTest P i j v) := by
  let c := chartAt ℂ i.val
  let d := chartAt ℂ j.val
  let V := d '' spinLocalChartDomain E j.val
  have Vo : IsOpen V := d.isOpen_image_of_subset_source (d.open_source.inter (trivializationAt ℂ E j.val).open_baseSet) (fun _ h=>h.1)
  have ss : tsupport v⊆ c '' spinLocalChartDomain E i.val :=
    core.trans (image_mono (fun _ h=>P.inside i (interior_subset h.1)))
  let T := d '' (c.symm '' tsupport v)
  have Tc : IsCompact T := (sp.image_of_continuousOn (c.continuousOn_symm.mono (fun _ hz=>(spinDualPlaneOverlap_char P i j (core hz)).1))).image_of_continuousOn
    (d.continuousOn.mono (by rintro _ ⟨z,hz,rfl⟩; exact (P.inside j (interior_subset (spinDualPlaneOverlap_char P i j (core hz)).2.2)).1))
  have TV : T⊆V := (spinSwitchTest_transported_core P i j v core).trans
    (image_mono (fun _ h=>P.inside j (interior_subset h.1)))
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases zv : z∈V
  · obtain ⟨y,hy,rfl⟩ := zv
    apply (spinDbarPushedCoeff_smoothAt i.val j.val y hy (tsupport v) sp ss v sm subset_closure).congr_of_eventuallyEq
    filter_upwards [Vo.mem_nhds (mem_image_of_mem _ hy)] with w hw
    unfold spinSwitchTest
    rw [indicator_of_mem (show w∈(chartAt ℂ j.val) '' spinLocalChartDomain E j.val from hw)]
  · have out : z∉T := fun h=>zv (TV h)
    apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
    filter_upwards [Tc.isClosed.isOpen_compl.mem_nhds out] with w hw
    exact Function.notMem_support.mp (fun h=>hw (spinSwitchTest_support P i j v h))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinSwitchTest_smooth
#print axioms TwoAxisHelicoid.Paper.spinSwitchTest_supported
