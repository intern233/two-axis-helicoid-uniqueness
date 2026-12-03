import TwoAxisHelicoid.ProvedPlaneUniformization
import TwoAxisHelicoid.HolomorphicSubdomainCoordinate

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter Topology Metric TopologicalSpace
open scoped Topology ContDiff Manifold

/-- The intrinsic plane-or-disk dichotomy on a topological plane, expressed
using a genuine single chart in the original complex atlas. -/
theorem fcs_plane_or_full_disk_chart {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ,ℂ) ω M] (top : Nonempty (M ≃ₜ ℂ)) :
    Nonempty (Diffeomorph 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) M ℂ ω) ∨
      ∃ c : OpenPartialHomeomorph M ℂ, c.source=univ ∧ c.target=ball (0:ℂ) 1 ∧
        c∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M := by
  rcases topological_plane_uniformization_proved M top with plane | ⟨disc⟩
  · exact Or.inl plane
  · right
    let S : Opens M := ⊤
    have sur : Function.Surjective (Subtype.val : S→M) := fun z => ⟨⟨z,mem_univ _⟩,rfl⟩
    let e := (open_complex_subdomain_local_biholomorphism S).diffeomorphOfBijective ⟨Subtype.val_injective,sur⟩
    have ne : Nonempty S := ⟨⟨top.some.symm 0,mem_univ _⟩⟩
    exact holomorphic_subdomain_coordinate S unitDiskOpen ne (e.trans disc.some)

end TwoAxisHelicoid.Paper
