import TwoAxisHelicoid.ThirdAxisInvariantDisk
import Mathlib.Topology.Connected.LocallyConnected

namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology
open scoped Topology Manifold ContDiff
noncomputable section

/-- A fixed-point-free holomorphic involution on an invariant open union of
topological disks pairs distinct components, including their actual sets. -/
theorem disjoint_rotated_open_disk_components {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M] [LocallyConnectedSpace M]
    (J : M ≃ₜ M) (inv : Involutive J) (hol : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J)
    {V : Set M} (vo : IsOpen V) (keep : MapsTo J V V) (free : ∀ x∈V,J x≠x)
    {p : M} (hp : p∈V) (disk : Nonempty (connectedComponentIn V p ≃ₜ complexUnitDisk)) :
    J '' connectedComponentIn V p=connectedComponentIn V (J p) ∧
      Disjoint (connectedComponentIn V p) (connectedComponentIn V (J p)) := by
  have under : J '' V=V := by
    refine Subset.antisymm (mapsTo_iff_image_subset.mp keep) ?_
    intro x hx
    exact ⟨J x,keep hx,inv x⟩
  have move (x : M) (hx : x∈V) : MapsTo J (connectedComponentIn V x) (connectedComponentIn V (J x)) := by
    simpa only [under] using J.continuous.continuousOn.mapsTo_connectedComponentIn hx
  have both : J '' connectedComponentIn V p=connectedComponentIn V (J p) := by
    refine Subset.antisymm (mapsTo_iff_image_subset.mp (move p hp)) ?_
    intro x hx
    refine ⟨J x,?_,inv x⟩
    simpa only [inv p] using move (J p) (keep hp) hx
  refine ⟨both,disjoint_left.mpr ?_⟩
  intro x hx hy
  have same := (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm
  let U : TopologicalSpace.Opens M:=⟨connectedComponentIn V p,vo.connectedComponentIn⟩
  have self : ∀ x∈(U : Set M),J x∈(U : Set M) := by
    intro x ux
    change J x∈connectedComponentIn V p
    rw [same]
    exact move p hp ux
  obtain ⟨d⟩:=disk
  have top : Nonempty (U ≃ₜ ℂ) := ⟨d.trans (Homeomorph.unitBall (E:=ℂ)).symm⟩
  obtain ⟨y,⟨yu,eq⟩,_⟩:=third_axis_invariant_disk_unique_fixed_point J inv hol U self top
    ⟨p,mem_connectedComponentIn hp,free p hp⟩
  exact free y (connectedComponentIn_subset V p yu) eq
end
end TwoAxisHelicoid.Paper
