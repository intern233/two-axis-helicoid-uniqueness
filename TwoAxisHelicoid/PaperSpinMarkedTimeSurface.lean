import TwoAxisHelicoid.PaperSpinComplexReferenceCharts
import TwoAxisHelicoid.PaperSpinPhysicalChartRealRegularity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex Manifold Topology
open scoped Manifold ContDiff SmoothPlanarSpin
local notation "Cp" => 𝓘(ℂ,ℂ)
local notation "Rp" => 𝓘(ℝ,ℂ)

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {F : X→Z}
variable (S : SpinMarkedHolomorphicCover F) (t : Icc (0:ℝ) 1)

def SpinMarkedHolomorphicCover.Fiber (_ : SpinMarkedHolomorphicCover F) (_ : Icc (0:ℝ) 1) := X
instance SpinMarkedHolomorphicCover.fiberTopology : TopologicalSpace (S.Fiber t) := ‹TopologicalSpace X›
instance SpinMarkedHolomorphicCover.fiberSeparated [T2Space X] : T2Space (S.Fiber t) := ‹T2Space X›
instance SpinMarkedHolomorphicCover.fiberConnected [ConnectedSpace X] : ConnectedSpace (S.Fiber t) := ‹ConnectedSpace X›
instance SpinMarkedHolomorphicCover.fiberCompact [CompactSpace X] : CompactSpace (S.Fiber t) := ‹CompactSpace X›
instance SpinMarkedHolomorphicCover.fiberCharts : ChartedSpace ℂ (S.Fiber t) := S.atlas t.2
instance SpinMarkedHolomorphicCover.fiberAnalytic : IsManifold Cp ω (S.Fiber t) := S.analytic t.2

def SpinMarkedHolomorphicCover.forget : S.Fiber t ≃ₜ X := Homeomorph.refl X

theorem SpinMarkedHolomorphicCover.member_analytic {e : OpenPartialHomeomorph (S.Fiber t) ℂ} (h : S.member t.1 e) :
    SpinReferenceAnalytic e := by
  have mem : e∈IsManifold.maximalAtlas Cp ω (S.Fiber t) := IsManifold.subset_maximalAtlas h
  exact ⟨fun _ hx=>contMDiffAt_of_mem_maximalAtlas mem hx,fun _ hz=>contMDiffAt_symm_of_mem_maximalAtlas mem hz⟩

variable {Y Y' : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Y'] [ChartedSpace ℂ Y']
variable {g : Y→Y'} {y : Y}

theorem spinComplexChart_smoothReal (hg : ContMDiffAt Cp Cp ω g y) : ContMDiffAt Rp Rp ∞ g y := by
  have hc := (contMDiffAt_iff.mp hg).2
  rw [contMDiffAt_iff]
  refine ⟨hg.continuousAt,?_⟩
  simp only [modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ] at hc ⊢
  exact (hc.restrict_scalars ℝ).of_le (by simp)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinMarkedHolomorphicCover.member_analytic
#print axioms TwoAxisHelicoid.Paper.spinComplexChart_smoothReal
