import TwoAxisHelicoid.PaperSmoothBundleDolbeault

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Topology Filter Function Bundle Complex
open scoped Topology Manifold ContDiff

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable {E : Y → Type*} [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
variable (P : SpinDbarPatchCover E)

def spinDbarSmoothData : Submodule ℂ (spinDbarBanachSections P) where
  carrier := {f | ∀ p y,y∈spinLocalChartDomain E p →
    ContDiffAt ℝ ∞ (fun z=>spinDbarRead P f p ((chartAt ℂ p).symm z)) (chartAt ℂ p y)}
  zero_mem' := by
    intro p y _
    convert (contDiffAt_const (c:=(0:ℂ))) using 1
    ext z; simp [spinDbarRead]
  add_mem' := by
    intro f g hf hg p y hp
    apply ((hf p y hp).add (hg p y hp)).congr_of_eventuallyEq
    filter_upwards [] with z
    simp [spinDbarRead,mul_add]
  smul_mem' := by
    intro a f hf p y hp
    apply (contDiffAt_const (c:=a)).mul (hf p y hp) |>.congr_of_eventuallyEq
    filter_upwards [] with z
    simp [spinDbarRead,mul_left_comm]

variable [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]

theorem spinDbarOriginal_range_smooth : LinearMap.range (spinDbarOriginal E P) ≤ spinDbarSmoothData P := by
  rintro f ⟨s,rfl⟩ p y hp
  let c := chartAt ℂ p
  let U := spinLocalChartDomain E p
  have op : IsOpen U := c.open_source.inter (trivializationAt ℂ E p).open_baseSet
  have ht := c.map_source hp.1
  have h := c.continuousAt_symm ht
  apply (spinDbar_smoothAt (s.property p y hp)).congr_of_eventuallyEq
  filter_upwards [c.open_target.mem_nhds ht,h.eventually (op.mem_nhds (by rw [c.left_inv hp.1];exact hp))] with z hz hu
  exact (spinDbarOriginal_read E P s p (c.symm z) hu).trans (congrArg _ (c.right_inv hz))

/-- A weighted input of the surface parametrix, extended by zero outside its
true joint plane chart. The formula is defined for all continuous data. -/
def spinDbarWeightedSource (i : P.points) (f : spinDbarBanachSections P) : ℂ → ℂ := by
  classical
  let c := chartAt ℂ i.val
  exact (c '' spinLocalChartDomain E i.val).indicator (fun z=>(P.weight i (c.symm z) : ℂ)*spinDbarRead P f i.val (c.symm z))

omit [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] [IsManifold 𝓘(ℂ) ω Y] [∀ b,Module ℂ (E b)] [VectorBundle ℂ ℂ E] in
theorem spinDbarWeightedSource_support (i : P.points) (f : spinDbarBanachSections P) :
    Function.support (spinDbarWeightedSource P i f) ⊆ spinDbarPlaneSource P i := by
  classical
  intro z nz
  by_cases hz : z ∈ (chartAt ℂ i.val) '' spinLocalChartDomain E i.val
  · obtain ⟨y,hy,eq⟩ := hz
    have w : P.weight i y≠0 := by
      intro no
      apply nz
      unfold spinDbarWeightedSource
      rw [indicator_of_mem (show z∈(chartAt ℂ i.val) '' spinLocalChartDomain E i.val from ⟨y,hy,eq⟩),
        ←eq,(chartAt ℂ i.val).left_inv hy.1,no,ofReal_zero,zero_mul]
    exact ⟨y,subset_closure w,eq⟩
  · exact False.elim (nz (by unfold spinDbarWeightedSource;rw [indicator_of_notMem hz]))

omit [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] [IsManifold 𝓘(ℂ) ω Y] [∀ b,Module ℂ (E b)] [VectorBundle ℂ ℂ E] in
theorem spinDbarWeightedSource_chart (i : P.points) (f : spinDbarBanachSections P) (y : Y) (hy : y∈spinLocalChartDomain E i.val) :
    spinDbarWeightedSource P i f (chartAt ℂ i.val y) = (P.weight i y : ℂ) * spinDbarRead P f i.val y := by
  unfold spinDbarWeightedSource
  rw [indicator_of_mem (mem_image_of_mem _ hy),(chartAt ℂ i.val).left_inv hy.1]

omit [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] [∀ b,Module ℂ (E b)] [VectorBundle ℂ ℂ E] in
theorem spinDbarWeightedSource_smooth [CompactSpace Y] (i : P.points) (f : spinDbarBanachSections P)
    (sm : f∈spinDbarSmoothData P) : ContDiff ℝ ∞ (spinDbarWeightedSource P i f) := by
  classical
  let _ := complex_curve_underlying_real_manifold Y
  let c := chartAt ℂ i.val
  let V := c '' spinLocalChartDomain E i.val
  have op : IsOpen V := c.isOpen_image_of_subset_source
    (c.open_source.inter (trivializationAt ℂ E i.val).open_baseSet) (fun _ hx=>hx.1)
  have Kc : IsCompact (spinDbarPlaneSource P i) := isCompact_iff_compactSpace.mpr inferInstance
  have supp := spinDbarWeightedSource_support P i f
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z∈V
  · obtain ⟨y,hy,eq⟩ := hz
    subst z
    have ht := c.map_source hy.1
    have inv : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ c.symm (c y) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) ht
    have w := Complex.ofRealCLM.contDiff.contDiffAt.comp (c y) (((P.smooth i).contMDiffAt.comp (c y) inv).contDiffAt)
    apply (w.mul (sm i.val y hy)).congr_of_eventuallyEq
    filter_upwards [op.mem_nhds (mem_image_of_mem _ hy)] with a ha
    unfold spinDbarWeightedSource
    rw [indicator_of_mem (show a∈(chartAt ℂ i.val) '' spinLocalChartDomain E i.val from ha)]
    rfl
  · have out : z∉spinDbarPlaneSource P i := fun inside=>hz ((image_mono (P.inside i)) inside)
    apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
    filter_upwards [Kc.isClosed.isOpen_compl.mem_nhds out] with a ha
    exact Function.notMem_support.mp (fun ha'=>ha (supp ha'))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinDbarOriginal_range_smooth
#print axioms TwoAxisHelicoid.Paper.spinDbarWeightedSource_smooth
