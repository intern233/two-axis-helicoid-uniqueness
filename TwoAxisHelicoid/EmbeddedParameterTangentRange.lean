import TwoAxisHelicoid.SurfaceParameterChartLift
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology ContDiff

/-- A regular two-dimensional parametrization into the actual embedded
surface has exactly its original tangent plane, not merely a tangent
subspace. The change of parameters is proved surjective. -/
theorem embedded_regular_parameter_tangent_range {M : Type*} [TopologicalSpace M]
    {Y : M → Fin 3 → ℝ} (embedded : IsEmbedding Y)
    {e : OpenPartialHomeomorph M ℂ} (regular : RegularImmersionChart Y e)
    {s : ℂ → M} {u : ℂ} {A : ℂ →L[ℝ] (Fin 3 → ℝ)}
    (inside : s u∈e.source) (parameter : HasFDerivAt (Y ∘ s) A u)
    (injective : Function.Injective A) (v : ℂ) :
    ∃ w : ℂ, A w=fderiv ℝ (Y ∘ e.symm) (e (s u)) v := by
  obtain ⟨D, _, factor⟩ := embedded_surface_parameter_chart_derivative embedded regular inside parameter
  have inj : Function.Injective D := by
    intro x y eq
    apply injective
    rw [← factor]
    exact congrArg (fderiv ℝ (Y ∘ e.symm) (e (s u))) eq
  have onto : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (show Module.finrank ℝ ℂ=Module.finrank ℝ ℂ from rfl)).mp inj
  obtain ⟨w, equal⟩ := onto v
  refine ⟨w, ?_⟩
  rw [← factor]
  change fderiv ℝ (Y ∘ e.symm) (e (s u)) (D w)=_
  rw [equal]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.embedded_regular_parameter_tangent_range
