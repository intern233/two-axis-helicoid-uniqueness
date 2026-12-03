import TwoAxisHelicoid.PaperFiniteDistortionEnergy
import TwoAxisHelicoid.PuncturedDifferentialResidue

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric
open scoped Topology

/-- A finite set of sheets only has to cover the bounded-height part of the end.
Bounded pieces in their parameter planes have compact images automatically. -/
theorem escape_of_finite_graph_slab_cover {M ι : Type*} [TopologicalSpace M] [Finite ι]
    (W : M → ℂ) (h : M → ℝ) {b : ℝ} (realPart : ∀ᶠ x in cocompact M, h x = (W x).re + b)
    (Q : ι → ℂ → M) (cts : ∀ i, ContinuousOn (Q i) {z : ℂ | 0 ≤ z.re})
    (cover : ∀ H : ℝ, ∀ᶠ x in cocompact M, |h x| ≤ H →
      ∃ i : ι, ∃ z : ℂ, 0 ≤ z.re ∧ Q i z = x)
    (sheets : ∀ i : ι, ∀ L : ℝ, ∃ T : ℝ, ∀ z : ℂ, 0 ≤ z.re → T < ‖z‖ → L ≤ ‖W (Q i z)‖) :
    Tendsto (fun x => ‖W x‖) (cocompact M) atTop := by
  apply Filter.tendsto_atTop.mpr
  intro L
  choose T far using fun i => sheets i L
  let D := fun i => closedBall (0 : ℂ) (T i) ∩ {z : ℂ | 0 ≤ z.re}
  let K := ⋃ i, Q i '' D i
  have kc : IsCompact K := by
    apply isCompact_iUnion
    intro i
    have cd : IsCompact (D i) := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_re)
    exact cd.image_of_continuousOn ((cts i).mono inter_subset_right)
  filter_upwards [kc.compl_mem_cocompact,realPart,cover (L + |b|)] with x outside hr hc
  by_contra! small
  have hh : |h x| ≤ L + |b| := by
    rw [hr]
    exact (abs_add_le _ _).trans (add_le_add ((Complex.abs_re_le_norm _).trans small.le) le_rfl)
  obtain ⟨i,z,zx,eq⟩ := hc hh
  have large : T i < ‖z‖ := by
    by_contra! low
    apply outside
    exact mem_iUnion.mpr ⟨i,z,⟨(mem_closedBall_zero_iff.mpr low),zx⟩,eq⟩
  exact small.not_ge (eq ▸ far i z zx large)

end TwoAxisHelicoid.Paper
