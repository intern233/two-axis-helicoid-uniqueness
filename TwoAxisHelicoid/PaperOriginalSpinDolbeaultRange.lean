import TwoAxisHelicoid.PaperOriginalSpinCauchyPrimitive

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Bundle Complex
open scoped Topology Manifold ContDiff

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable {E : Y → Type*} [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
variable (P : SpinDbarPatchCover E)

def spinDbarColumnPrimitive (i : P.points) (f : spinDbarBanachSections P) (sf : f∈spinDbarSmoothData P) : spinAtlasSmoothSections E :=
  spinBundlePushSmooth i.val (tsupport (P.cutoff i)) (P.cutoff_compact i) (P.cutoff_inside i)
    (spinDbarPatchPrimitive P i f) (spinDbarPatchPrimitive_smooth P i f sf) (spinDbarPatchPrimitive_support P i f)

theorem spinDbarColumnPrimitive_read (i : P.points) (f : spinDbarBanachSections P) (sf : f∈spinDbarSmoothData P)
    (q y : Y) (hq : y∈spinLocalChartDomain E q) :
    spinDbarRead P (spinDbarOriginal E P (spinDbarColumnPrimitive P i f sf)) q y =
      (P.weight i y:ℂ)*spinDbarRead P f q y + spinDbarRead P (spinDbarSurfaceColumn P i f) q y := by
  classical
  unfold spinDbarColumnPrimitive
  have actual := spinBundlePushSmooth_dbar (E:=E) i.val _ (P.cutoff_compact i) (P.cutoff_inside i) _
    (spinDbarPatchPrimitive_smooth P i f sf) (spinDbarPatchPrimitive_support P i f) P q y hq
  rw [actual,spinDbarSurfaceColumn_read P i f q y hq]
  by_cases h : y∈spinLocalChartDomain E i.val
  · simp only [spinDbarPushCoeff,ite_eq_left h]
    rw [spinDbarPatchPrimitive_dbar P i f sf,spinDbarWeightedSource_chart P i f y h,
      spinDbarRead_overlap P f q i.val y hq h]
    ring
  · have no : P.weight i y=0 := Function.notMem_support.mp (fun nz=>h (P.inside i (subset_closure nz)))
    simp [spinDbarPushCoeff,h,no]

/-- For every smooth right-hand side, the sum of the finitely many genuine
smooth, cutoff Cauchy primitives has Dolbeault derivative exactly f+E f. -/
theorem originalSpinCurve_dbar_global_parametrix (f : spinDbarBanachSections P) (sf : f∈spinDbarSmoothData P) :
    spinDbarOriginal E P (∑ i : P.points,spinDbarColumnPrimitive P i f sf) = f + spinDbarGlobalRemainder P f := by
  classical
  have evalEq (q y : Y) (hq : y∈spinLocalChartDomain E q) :
      spinDbarReadCLM P q y (spinDbarOriginal E P (∑ i : P.points,spinDbarColumnPrimitive P i f sf)) =
      spinDbarReadCLM P q y (f + spinDbarGlobalRemainder P f) := by
    rw [map_sum,map_sum,map_add]
    change (∑ i : P.points,spinDbarRead P (spinDbarOriginal E P (spinDbarColumnPrimitive P i f sf)) q y) =
      spinDbarRead P f q y + spinDbarReadCLM P q y ((∑ i : P.points,spinDbarSurfaceColumn P i) f)
    rw [sum_apply,map_sum]
    simp only [spinDbarReadCLM_apply,spinDbarColumnPrimitive_read P _ f sf q y hq,Finset.sum_add_distrib,
      ←Finset.sum_mul,←Complex.ofReal_sum,P.sum_one,Complex.ofReal_one,one_mul]
  apply Subtype.ext
  funext i
  apply ContinuousMap.ext
  intro x
  have hx := P.inside i x.property
  have ev (g : spinDbarBanachSections P) : spinDbarReadCLM P i.val x.val g=g.val i x := by
    rw [spinDbarReadCLM_apply,spinDbarRead_eq P g i.val x.val hx i x.property,
      spinDbarCoefficientTransition_self E i.val x.val hx,one_mul]
  simpa only [ev] using evalEq i.val x.val hx

/-- The cokernel of the genuine Dolbeault differential detects all failures of
global smooth solvability. Closed range was obtained through a surface
parametrix and its explicit smoothing integral kernel. -/
theorem originalSpinCurve_dbar_solvability (f : spinDbarBanachSections P) (sf : f∈spinDbarSmoothData P) :
    (∃ s : spinAtlasSmoothSections E, spinDbarOriginal E P s=f) ↔
      ∀ L : spinDbarBanachSections P →L[ℂ] ℂ,(∀ s : spinAtlasSmoothSections E,L (spinDbarOriginal E P s)=0) → L f=0 := by
  let A := spinDbarOriginal E P
  have criterion := spinSmoothFredholm_solvability (spinDbarSmoothData P) (LinearMap.range A)
    (spinDbarOriginal_range_smooth P) (spinDbarGlobalRemainder P) (originalSpinCurve_dbar_remainder_smoothing P)
    (fun g hg=>⟨_,originalSpinCurve_dbar_global_parametrix P g hg⟩) (spinDbarGlobalRemainder_approximable P) f sf
  refine criterion.trans ?_
  constructor
  · intro h L hL
    exact h L (by rintro _ ⟨s,rfl⟩; exact hL s)
  · intro h L hL
    exact h L (fun s=>hL _ ⟨s,rfl⟩)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.originalSpinCurve_dbar_global_parametrix
#print axioms TwoAxisHelicoid.Paper.originalSpinCurve_dbar_solvability
