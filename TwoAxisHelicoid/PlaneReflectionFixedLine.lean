import TwoAxisHelicoid.ProperPlaneLineSides
import TwoAxisHelicoid.LocalGlobalInvariantSides
import TwoAxisHelicoid.RestrictedReflectionChartSides

/-! A genuine involution that fixes a proper plane line and acts as
a reflection at one of its points has no other fixed points, once its
local fixed branch is identified with that actual line. -/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function Complex
open scoped ComplexConjugate

theorem plane_reflection_fixed_set_is_actual_line
    (G : ℂ ≃ₜ ℂ) (involutive : Involutive G)
    (ξ : ℝ → ℂ) (closed : IsClosedEmbedding ξ) (pointwise : ∀ t, G (ξ t)=ξ t)
    (r : ℝ) (e : OpenPartialHomeomorph ℂ ℂ) (source : ξ r∈e.source) (center : e (ξ r)=0)
    (reflection : ∀ z∈e.source, G z∈e.source → e (G z)=conj (e z))
    (V : Set ℂ) (openV : IsOpen V) (present : ξ r∈V)
    (localFixed : ∀ z∈V, G z=z → z∈range ξ) :
    ∀ z, G z=z ↔ z∈range ξ := by
  obtain ⟨D,E,openD,openE,connectedD,connectedE,_,_,disjoint,complement,frontierD,frontierE⟩ :=
    proper_plane_line_two_sides ξ closed
  let d := e.restr V
  have inSource : ξ r∈d.source := by
    rw [OpenPartialHomeomorph.restr_source,openV.interior_eq]
    exact ⟨source,present⟩
  obtain ⟨U,A,B,openU,inU,_,_,connectedA,_,_,partition,_,exchange,_,inside⟩ :=
    reflection_chart_two_local_sides_in_source G involutive (pointwise r) d inSource center
      (fun z hz hG => reflection z hz.1 hG.1)
  have UinV : U⊆V := by
    intro z hz
    have h := (inside hz).2
    rwa [openV.interior_eq] at h
  have actualPartition : U\range ξ=A∪B := by
    rw [← partition]
    ext z
    constructor
    · rintro ⟨hz,off⟩
      exact ⟨hz,fun eq => off (localFixed z (UinV hz) eq)⟩
    · rintro ⟨hz,off⟩
      refine ⟨hz,?_⟩
      rintro ⟨t,rfl⟩
      exact off (pointwise t)
  have fixed (z : ℂ) (hz : z∈range ξ) : G z=z := by
    obtain ⟨t,rfl⟩ := hz
    exact pointwise t
  have boundaryD : ξ r∈closure D := frontier_subset_closure (frontierD.symm ▸ mem_range_self r)
  have boundaryE : ξ r∈closure E := frontier_subset_closure (frontierE.symm ▸ mem_range_self r)
  obtain ⟨swapD,swapE⟩ := local_invariant_curve_swaps_global_sides G involutive (range ξ) D E
    fixed openD openE connectedD connectedE disjoint complement boundaryD boundaryE U A B
    (openU.mem_nhds inU) connectedA.isPreconnected actualPartition exchange
  intro z
  refine ⟨?_,fixed z⟩
  intro fixedZ
  by_contra outside
  have member : z∈D∪E := complement ▸ outside
  rcases member with inD|inE
  · have moved : G z∈E := swapD ▸ mem_image_of_mem G inD
    rw [fixedZ] at moved
    exact Set.disjoint_left.mp disjoint inD moved
  · have moved : G z∈D := swapE ▸ mem_image_of_mem G inE
    rw [fixedZ] at moved
    exact Set.disjoint_left.mp disjoint moved inE

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.plane_reflection_fixed_set_is_actual_line
