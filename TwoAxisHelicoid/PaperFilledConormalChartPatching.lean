import TwoAxisHelicoid.PaperFilledGermCanonicalLimit
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.Complex.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology

private theorem partial_chart_tendsto_deleted {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : OpenPartialHomeomorph A B) {p : A} (ps : p ∈ e.source) :
    Tendsto e (𝓝[≠] p) (𝓝[≠] (e p)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(e.continuousAt ps).tendsto.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin (s:={p}ᶜ),nhdsWithin_le_nhds (e.open_source.mem_nhds ps)] with q ne qs
  exact fun eq => ne (e.injOn qs ps eq)

variable {M E : Type*} [TopologicalSpace M] [TopologicalSpace E]

/-- A deleted-disk filling in a single chart with its agreement with the
original, possibly discontinuously assigned, physical values. -/
structure DeletedDiskLocalFilling (f : M → E) (p : M) where
  chart : OpenPartialHomeomorph M ℂ
  center : ℂ
  radius : ℝ
  positive : 0 < radius
  inTarget : ball center radius ⊆ chart.target
  centered : chart.symm center = p
  value : ℂ → E
  continuous_value : ContinuousOn value (ball center radius)
  original : ∀ z ∈ ball center radius, z ≠ center → f (chart.symm z) = value z

namespace DeletedDiskLocalFilling
variable {f : M → E} {p : M} (C : DeletedDiskLocalFilling f p)
def region : Set M := C.chart.source ∩ C.chart ⁻¹' ball C.center C.radius

theorem open_region : IsOpen C.region := C.chart.isOpen_inter_preimage isOpen_ball

theorem center_in_region : p ∈ C.region := by
  have c : C.center ∈ ball C.center C.radius := mem_ball_self C.positive
  have inside : C.chart.symm C.center ∈ C.region := by
    refine ⟨C.chart.map_target (C.inTarget c),?_⟩
    change C.chart (C.chart.symm C.center) ∈ ball C.center C.radius
    rwa [C.chart.right_inv (C.inTarget c)]
  exact (congrArg (fun z => z ∈ C.region) C.centered).mp inside

theorem physical_continuous : ContinuousOn (C.value ∘ C.chart) C.region :=
  C.continuous_value.comp (C.chart.continuousOn.mono inter_subset_left) (fun _ x => x.2)

theorem physical_away {q : M} (mem : q ∈ C.region) (ne : q ≠ p) : f q = C.value (C.chart q) := by
  have off : C.chart q ≠ C.center := fun eq => ne ((C.chart.left_inv mem.1).symm.trans ((congrArg C.chart.symm eq).trans C.centered))
  exact (congrArg f (C.chart.left_inv mem.1)).symm.trans (C.original _ mem.2 off)

end DeletedDiskLocalFilling

variable [T1Space M] [T2Space E]

theorem patch_all_deleted_disk_fillings (f : M → E) (has : ∀ p : M, Nonempty (DeletedDiskLocalFilling f p)) :
    ∃ F : M → E, Continuous F ∧ (∀ p : M, Tendsto f (𝓝[≠] p) (𝓝 (F p))) ∧ ∀ p : M, ∀ C : DeletedDiskLocalFilling f p,
      ∀ z ∈ ball C.center C.radius, F (C.chart.symm z) = C.value z := by
  classical
  have notisolated (p : M) : (𝓝[≠] p).NeBot := by
    let C := (has p).some
    have h := partial_chart_tendsto_deleted C.chart.symm (C.inTarget (mem_ball_self C.positive))
    rw [← C.centered]
    exact h.neBot
  have limits (p : M) : ∃ x : E, Tendsto f (𝓝[≠] p) (𝓝 x) := by
    let C := (has p).some
    refine ⟨C.value (C.chart p),?_⟩
    have same : f =ᶠ[𝓝[≠] p] C.value ∘ C.chart := by
      filter_upwards [nhdsWithin_le_nhds (C.open_region.mem_nhds C.center_in_region),self_mem_nhdsWithin] with q qr ne using C.physical_away qr ne
    exact (((C.physical_continuous p C.center_in_region).continuousAt (C.open_region.mem_nhds C.center_in_region)).tendsto.mono_left
      (nhdsWithin_le_nhds (s:={p}ᶜ))).congr' same.symm
  obtain ⟨F,F_lim,agree⟩ := canonical_deleted_neighborhood_filling f notisolated limits
  have onChart (p : M) (C : DeletedDiskLocalFilling f p) : EqOn F (C.value ∘ C.chart) C.region :=
    agree _ p _ C.open_region C.physical_continuous (fun _ h => C.physical_away h)
  refine ⟨F,continuous_iff_continuousAt.mpr (fun p => ?_),F_lim,?_⟩
  · let C := (has p).some
    exact ((C.physical_continuous p C.center_in_region).continuousAt (C.open_region.mem_nhds C.center_in_region)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (C.open_region.mem_nhds C.center_in_region) (fun _ h => onChart p C h))
  · intro p C z zd
    have right := C.chart.right_inv (C.inTarget zd)
    have hr : C.chart.symm z ∈ C.region := by
      refine ⟨C.chart.map_target (C.inTarget zd),?_⟩
      change C.chart (C.chart.symm z) ∈ ball C.center C.radius
      rwa [right]
    exact (onChart p C hr).trans (congrArg C.value right)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.patch_all_deleted_disk_fillings

