import TwoAxisHelicoid.PaperLocalSpinFamilyParity

set_option linter.style.haveILetI false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Module Set Function Filter Topology Bundle Complex
open scoped Topology Manifold ContDiff
universe u v

/-- A marked compact spin curve with charts of its actual spin line. The
geometric data contain no dimensions, Fredholm statements or parity claims. -/
structure OriginalCompactSpinFiber (I : Type*) where
  Y : Type u
  [baseTopology : TopologicalSpace Y]
  [separated : T2Space Y]
  [connected : PreconnectedSpace Y]
  [compact : CompactSpace Y]
  [complexCharts : ChartedSpace ℂ Y]
  [riemann : IsManifold 𝓘(ℂ) ω Y]
  E : Y→Type v
  [fiberTopology : ∀ x,TopologicalSpace (E x)]
  [fiberGroup : ∀ x,AddCommGroup (E x)]
  [fiberModule : ∀ x,Module ℂ (E x)]
  [bundleTopology : TopologicalSpace (TotalSpace ℂ E)]
  [smoothBundle : FiberBundle ℂ E]
  [complexBundle : VectorBundle ℂ ℂ E]
  [realModule : ∀ x,Module ℝ (E x)]
  [realBundle : VectorBundle ℝ ℂ E]
  [smooth : ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
  square : TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)
  spin : IsSurfaceSpinSquare E square
  atlas : SpinHolomorphicAtlas E square
  point : Y
  charts : letI := atlas.fb; OriginalSpinPoleCharts E point I
  normalized :
    letI := atlas.fb
    let d := charts.chart charts.mark
    let frame := charts.frame charts.mark
    ∀ᶠ z in 𝓝 (0:ℂ),nativeSpinSquareFiber E square (d.symm z) (frame (d.symm z))
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) d.symm z (1:ℂ))=1

attribute [local instance] OriginalCompactSpinFiber.baseTopology OriginalCompactSpinFiber.separated
  OriginalCompactSpinFiber.connected OriginalCompactSpinFiber.compact OriginalCompactSpinFiber.complexCharts
  OriginalCompactSpinFiber.riemann OriginalCompactSpinFiber.fiberTopology OriginalCompactSpinFiber.fiberGroup
  OriginalCompactSpinFiber.fiberModule OriginalCompactSpinFiber.bundleTopology OriginalCompactSpinFiber.smoothBundle
  OriginalCompactSpinFiber.complexBundle OriginalCompactSpinFiber.realModule OriginalCompactSpinFiber.realBundle
  OriginalCompactSpinFiber.smooth

variable {I : Type*} (S : OriginalCompactSpinFiber I)

def OriginalCompactSpinFiber.mark : I := by letI := S.atlas.fb; exact S.charts.mark

def OriginalCompactSpinFiber.system (n : ℕ) : SpinVaryingChartSystem Unit I := by
  letI := S.atlas.fb
  exact S.charts.singleFiberSystem n

def OriginalCompactSpinFiber.dimension : ℕ := finrank ℂ (surfaceOriginalSpinH0 S.E S.square S.spin)

theorem OriginalCompactSpinFiber.origin (n : ℕ) : (0:ℂ)∈(S.system n).domain S.mark := by
  letI := S.atlas.fb
  let B := S.charts
  exact B.origin ▸ (B.chart B.mark).map_source B.center

theorem OriginalCompactSpinFiber.eventual_separation :
    ∃ N,∀ n≥N,(S.system n).JetSeparates S.mark (n+n) () := by
  let original := S.smoothBundle
  letI := S.atlas.fb
  let B := S.charts
  let d := B.chart B.mark
  let u := B.frame B.mark
  have nz : ∀ᶠ z in 𝓝 (0:ℂ),u (d.symm z)≠0 := Eventually.of_forall fun z=>B.frame_nonzero S.E S.point B.mark (d.symm z)
  have hol := B.frameHolomorphic B.mark S.point B.center
  have bridge (n : ℕ) := originalSpinCurve_chart_jet_separates (E:=S.E) (μ:=S.square) (A:=S.atlas) (p:=S.point) B n
  have hd := B.maximal B.mark
  have hp := B.center
  have h0 := B.origin
  letI := original
  obtain ⟨N,good⟩ := boundedSpinPoleJets_eventually_injective S.E S.square S.atlas S.point d u S.spin
    hd hp h0 nz hol
  exact ⟨N,fun n h=>(bridge n).mpr (good n h)⟩

theorem OriginalCompactSpinFiber.fiber_dimension (n : ℕ) (positive : 0<n)
    (separate : (S.system n).JetSeparates S.mark (n+n) ()) :
    let F := (S.system n).LaurentPlane () S.mark (S.origin n) n
    finrank ℂ F=n ∧ (∀ z∈F,∀ w∈F,z.2 w.1+w.2 z.1=0) ∧ S.dimension=finrank ℂ (regularSpinLaurentPlane n ⊓ F : Submodule ℂ _) := by
  intro F
  let original := S.smoothBundle
  letI := S.atlas.fb
  let B := S.charts
  let d := B.chart B.mark
  let u := B.frame B.mark
  have nz : ∀ᶠ z in 𝓝 (0:ℂ),u (d.symm z)≠0 := Eventually.of_forall fun z=>B.frame_nonzero S.E S.point B.mark (d.symm z)
  have equality := originalSpinCurve_chart_jet_range S.E S.square S.atlas S.point B n
  change F=LinearMap.range (boundedSpinPoleJetLinear S.E S.square S.atlas S.point d u n nz) at equality
  have inj := (originalSpinCurve_chart_jet_separates (E:=S.E) (μ:=S.square) (A:=S.atlas) (p:=S.point) B n).mp separate
  have hol := B.frameHolomorphic B.mark S.point B.center
  have hd := B.maximal B.mark
  have hp := B.center
  have h0 := B.origin
  letI := original
  rw [equality]
  exact originalSpinCurve_separating_jet_dimension S.E S.square S.spin S.atlas S.point d u
    hd hp h0 nz hol S.normalized n positive inj

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.OriginalCompactSpinFiber.eventual_separation
#print axioms TwoAxisHelicoid.Paper.OriginalCompactSpinFiber.fiber_dimension

