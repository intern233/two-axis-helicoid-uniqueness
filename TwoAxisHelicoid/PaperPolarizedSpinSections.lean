import TwoAxisHelicoid.PaperNativePunctureOneForm
import TwoAxisHelicoid.PaperGeometricSpinRefinements

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Filter Topology Bundle
open scoped Topology ContDiff Manifold
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)]
variable (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y))

def nativeSpinSquareFiber (y : Y) (v : E y) : ℂ →L[ℂ] ℂ :=
  (μ ⟨y,v⟩).2

/-- The fiberwise product of two spinors, by polarization of the supplied cotangent-valued square. -/
def nativeSpinProduct (s t : ∀ y,E y) (y : Y) : SurfaceCanonicalFiber y :=
  (2:ℂ)⁻¹ • (nativeSpinSquareFiber E μ y (s y+t y) - nativeSpinSquareFiber E μ y (s y) - nativeSpinSquareFiber E μ y (t y))

omit [IsManifold 𝓘(ℂ) ω Y] [∀ b,TopologicalSpace (E b)] [TopologicalSpace (TotalSpace ℂ E)] in
theorem nativeSpinProduct_in_frame (s t u : ∀ y,E y) (y : Y) (a b : ℂ)
    (sq : ∀ (c : ℂ) (v : E y),
      (show ℂ →L[ℂ] ℂ from (μ ⟨y,c • v⟩).2) =
        c^2 • (show ℂ →L[ℂ] ℂ from (μ ⟨y,v⟩).2))
    (hs : s y = a • u y) (ht : t y = b • u y) :
    nativeSpinProduct E μ s t y = (a*b) • nativeSpinSquareFiber E μ y (u y) := by
  change @Eq (ℂ →L[ℂ] ℂ) ((2:ℂ)⁻¹ • (nativeSpinSquareFiber E μ y (s y+t y) - nativeSpinSquareFiber E μ y (s y) - nativeSpinSquareFiber E μ y (t y))) ((a*b) • nativeSpinSquareFiber E μ y (u y))
  change ∀ c v, nativeSpinSquareFiber E μ y (c • v) = c^2 • nativeSpinSquareFiber E μ y v at sq
  rw [hs,ht,←add_smul,sq,sq,sq]
  apply ContinuousLinearMap.ext
  intro w
  simp only [smul_apply,sub_apply,smul_eq_mul]
  ring

/-- Regular sections on the punctured curve produce an actual globally holomorphic
cotangent section there, in the spin holomorphic atlas of the given bundle. -/
theorem nativeSpinProduct_holomorphic_off (A : SpinHolomorphicAtlas E μ)
    (base : ∀ v,(μ v).1=v.1) (p : Y) [T1Space Y] (s t : ∀ y,E y) :
    letI := A.fb
    letI := A.vb
    letI := A.ha
    (∀ y, y ≠ p → ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun x=>(⟨x,s x⟩:TotalSpace ℂ E)) y) →
    (∀ y, y ≠ p → ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun x=>(⟨x,t x⟩:TotalSpace ℂ E)) y) →
    ∀ y, y ≠ p → ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
      (fun x => (⟨x,nativeSpinProduct E μ s t x⟩ : SurfaceCotangentTotal (Y:=Y))) y := by
  let := A.fb
  let := A.vb
  let := A.ha
  intro hs ht y hy
  have sq (u : ∀ x,E x)
      (h : ∀ q,q ≠ p → ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun q=>(⟨q,u q⟩:TotalSpace ℂ E)) q) :
      ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
      (fun q => (⟨q,(μ ⟨q,u q⟩).2⟩ : SurfaceCotangentTotal (Y:=Y))) y := by
    have ev : ∀ᶠ q in 𝓝 y, q ≠ p := isOpen_compl_singleton.mem_nhds hy
    have ctr := (A.criterion u y (ev.mono fun q hq => (h q hq).continuousAt)).mp (h y hy)
    apply ctr.congr_of_eventuallyEq
    filter_upwards [] with q
    apply TotalSpace.ext
    · exact (base ⟨q,u q⟩).symm
    · rfl
  have add := sq (s+t) (fun q hq => (hs q hq).add_section (ht q hq))
  exact ((add.sub_section (sq s hs)).sub_section (sq t ht)).const_smul_section

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.nativeSpinProduct_in_frame
#print axioms TwoAxisHelicoid.Paper.nativeSpinProduct_holomorphic_off
