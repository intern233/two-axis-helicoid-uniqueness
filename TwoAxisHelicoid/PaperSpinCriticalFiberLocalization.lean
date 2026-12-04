import TwoAxisHelicoid.PaperSpinPrescribedHeightTransport
import TwoAxisHelicoid.PaperSpinSplitSliceEquivalence
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Bundle Metric Filter
open scoped Topology ContDiff Manifold BigOperators
variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [Nonempty Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (sq : IsSurfaceSpinSquare E μ)

/-- For a compact slab with just one possibly critical point, both nearby
physical fibers can be localized to a prescribed smooth bump equal to one
at the critical germ. The full fibers outside that bump become identical,
and each realized total spin is preserved in either direction. -/
theorem spin_critical_fiber_localization {f w:Y→ℝ} (sf:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ f)
    (sw:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ w) (bounds:∀y,w y∈Icc 0 1)
    {h η:ℝ} (positive:0<η) (compact:IsCompact (f ⁻¹' Icc (h-η) (h+η)))
    {p:Y} (plateau:w =ᶠ[𝓝 p] 1)
    (regular:∀y,f y∈Icc (h-η) (h+η)→y≠p→spinSurfaceRegularAt f y) :
    ∃ δ:ℝ,0<δ ∧ ∀s:ℝ,|s|<δ → ∀ z:ZMod 2,
      spinRealizedOn E μ sq {x:Y | f x=h+w x*s} z ↔ spinRealizedOn E μ sq (f ⁻¹' {h+s}) z := by
  let k (x:Y):=1-w x
  have away:p∉tsupport k := notMem_tsupport_iff_eventuallyEq.mpr (plateau.mono (fun x hx=>by simp [k,hx]))
  obtain ⟨T,d,dp,tube,zero,move⟩:=spin_prescribed_height_translation sf (k:=k) (contMDiff_const.sub sw) compact (fun y m=>regular y m.1 (fun eq=>away (eq ▸ m.2)))
  refine ⟨min d η,lt_min dp positive,?_⟩
  intro s small z
  obtain ⟨sd,se⟩:=lt_min_iff.mp small
  have inner {v:ℝ} (hv:|v|≤|s|):h+v∈Icc (h-η) (h+η) := by
    have m:=abs_lt.mp (hv.trans_lt se)
    exact ⟨by linarith [m.1],by linarith [m.2]⟩
  apply spin_realized_slice_equivalence E μ sq T (Q:=f ⁻¹' Icc (h-η) (h+η)) (s:=s)
  · intro x m
    change f x=h+w x*s at m
    change f x∈Icc _ _
    rw [m]
    apply inner
    rw [abs_mul,abs_of_nonneg (bounds x).1]
    exact mul_le_of_le_one_left (abs_nonneg s) (bounds x).2
  · intro x m
    change f x=h+s at m
    change f x∈Icc _ _
    rw [m]
    exact inner le_rfl
  · exact fun q qt=>(move q qt).1
  · exact fun y _=>zero y
  · exact fun x xq t ht=>tube ⟨xq,abs_lt.mp (ht.trans_lt sd)⟩
  · intro x xs
    change f x=h+w x*s ↔ f (T (x,s)).1=h+s
    rw [(move _ xs).2]
    change f x=h+w x*s ↔ f x+(1-w x)*s=h+s
    constructor <;> intro e <;> linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_critical_fiber_localization
