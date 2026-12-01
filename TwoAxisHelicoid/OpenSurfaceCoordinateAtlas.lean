import TwoAxisHelicoid.MinimalSurfaceCurvatureScale
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.OpenSubtype

set_option autoImplicit false
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology
open scoped Topology ContDiff Manifold

/-- The inverse of a canonical chart on an open subset of the parameter
plane is the actual inclusion on its target. -/
theorem open_surface_chart_inverse_value (N : TopologicalSpace.Opens ℂ) (q : N)
    {z : ℂ} (inside : z∈(chartAt ℂ q).target) :
    ((chartAt ℂ q).symm z : ℂ)=z :=
  (chartAt ℂ q).right_inv inside

theorem open_surface_chart_germ (N : TopologicalSpace.Opens ℂ) (q : N)
    (X : ℂ → Fin 3 → ℝ) {z : ℂ} (inside : z∈(chartAt ℂ q).target) :
    (fun p : N => X p) ∘ (chartAt ℂ q).symm=ᶠ[𝓝 z] X := by
  filter_upwards [(chartAt ℂ q).open_target.mem_nhds inside] with w hw
  exact congrArg X (open_surface_chart_inverse_value N q hw)

/-- The actual preferred atlas on an open regular parameter set is
regular, without changing the surface structure. -/
theorem open_surface_regular_atlas (N : TopologicalSpace.Opens ℂ)
    {X : ℂ → Fin 3 → ℝ}
    (smooth : ∀ z∈N,ContDiffAt ℝ ∞ X z)
    (regular : ∀ z∈N,Injective (fderiv ℝ X z)) (q : N) :
    RegularImmersionChart (fun p : N => X p) (chartAt ℂ q) := by
  intro z hz
  have member : z∈N := by
    rw [←open_surface_chart_inverse_value N q hz]
    exact ((chartAt ℂ q).symm z).property
  have germ := open_surface_chart_germ N q X hz
  refine ⟨(smooth z member).congr_of_eventuallyEq germ,?_⟩
  rw [germ.fderiv_eq]
  exact regular z member

theorem open_surface_minimal_atlas (N : TopologicalSpace.Opens ℂ)
    {X : ℂ → Fin 3 → ℝ}
    (minimal : ∀ z∈N,coordinateMeanCurvature X z=0) (q : N) :
    coordinateMeanCurvature ((fun p : N => X p) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0 := by
  rw [coordinateMeanCurvature_congr
    (open_surface_chart_germ N q X ((chartAt ℂ q).map_source (mem_chart_source ℂ q)))]
  exact minimal q q.property

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.open_surface_regular_atlas
