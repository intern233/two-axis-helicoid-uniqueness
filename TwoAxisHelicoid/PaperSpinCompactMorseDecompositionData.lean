import TwoAxisHelicoid.PaperSpinDistinctCriticalHeights
import TwoAxisHelicoid.PaperSpinMorseCoordinateDisk
import TwoAxisHelicoid.PaperSpinCompactMorsePerturbation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Manifold ContDiff SmoothPlanarSpin
local notation "Rp" => 𝓘(ℝ,ℂ)
variable (Y : Type) [TopologicalSpace Y] [ChartedSpace ℂ Y]

structure SpinCompactSurfaceMorseFunction where
  height : Y→ℝ
  smooth : ContMDiff Rp 𝓘(ℝ) ∞ height
  critical : Finset Y
  critical_iff : ∀ y,y∈critical ↔ ¬spinSurfaceRegularAt height y
  distinct : InjOn height (critical : Set Y)
  normal : ∀ y∈critical, ∃ (s t r : ℝ) (c : PartialDiffeomorph Rp Rp Y ℂ ∞), s*s=1 ∧ t*t=1 ∧ 0<r ∧
    y∈c.source ∧ c y=0 ∧ c.target=ball 0 r ∧ ∀ w∈c.source,height w=height y+s*(c w).re^2+t*(c w).im^2

theorem spinCompactSurfaceMorseFunction_exists [T2Space Y] [CompactSpace Y] [IsManifold 𝓘(ℂ) ω Y] :
    Nonempty (SpinCompactSurfaceMorseFunction Y) := by
  classical
  obtain ⟨f,sf,_,_,cl,nondeg⟩ := compact_surface_morse_perturbation (Y:=Y) isCompact_univ isOpen_univ (Subset.rfl)
    (fun _=>2) contMDiff_const 1 zero_lt_one
  have pos (y:Y) : 0<f y := by have h := (abs_lt.mp (cl y)).1;linarith
  have nozero (y:Y) (h : f y=0) : spinSurfaceRegularAt f y := False.elim ((pos y).ne' h)
  obtain ⟨g,sg,_,_,_,m,injection⟩ := spin_morse_distinct_critical_heights isCompact_univ f sf nondeg nozero
  have fin := spin_morse_critical_points_finite sg isCompact_univ m
  let C : Set Y := univ ∩ {y | ¬spinSurfaceRegularAt g y}
  have hc : ∀ y, y∈fin.toFinset ↔ ¬spinSurfaceRegularAt g y := by
    intro y
    rw [Set.Finite.mem_toFinset]
    exact ⟨fun h=>h.2,fun h=>⟨mem_univ _,h⟩⟩
  refine ⟨g,sg,fin.toFinset,hc,?_,?_⟩
  · simpa only [Set.Finite.coe_toFinset] using injection
  · intro y hy
    exact spin_critical_actual_coordinate_disk sg (m y (mem_univ _)) ((hc y).mp hy)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCompactSurfaceMorseFunction_exists
