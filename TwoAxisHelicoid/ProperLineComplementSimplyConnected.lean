import TwoAxisHelicoid.ProperPlaneLineJordanAvoidance
import TwoAxisHelicoid.FilledPlaneNeighborhood

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function Metric Bornology

/-- A proper plane line cannot enter a bounded open set without meeting
its frontier. This is an actual topological statement about all points
of the line, not only simple loops. -/
theorem proper_plane_line_avoiding_frontier_misses_bounded_open
    (ξ : ℝ → ℂ) (closed : IsClosedEmbedding ξ) {U : Set ℂ}
    (openU : IsOpen U) (bounded : IsBounded U)
    (boundary : ∀ t, ξ t∉frontier U) : ∀ t, ξ t∉U := by
  have equal : ξ ⁻¹' U=ξ ⁻¹' closure U := by
    ext t
    rw [closure_eq_self_union_frontier]
    simp only [mem_preimage,mem_union,boundary t,or_false]
  have clopen : IsClopen (ξ ⁻¹' U) :=
    ⟨equal ▸ isClosed_closure.preimage closed.continuous,openU.preimage closed.continuous⟩
  intro t inside
  have all := clopen.eq_univ ⟨t,inside⟩
  obtain ⟨B,bound⟩ := bounded.exists_norm_le
  obtain ⟨r,far⟩ := proper_plane_line_unbounded ξ closed B
  have member : ξ r∈U := by
    change r∈ξ ⁻¹' U
    rw [all]
    trivial
  exact far.not_ge (bound (ξ r) member)

/-- Every compact connected subset of an actual complementary component
of proper plane lines has a simply connected open neighbourhood inside
that same component. The filled-plane neighbourhood theorem supplies
the neighbourhood, and properness excludes all omitted lines from its
interior. -/
theorem proper_line_complement_compact_simply_connected_neighborhood
    {ι : Type*} (ξ : ι → ℝ → ℂ) (closed : ∀ i, IsClosedEmbedding (ξ i))
    (openComplement : IsOpen (⋃ i, range (ξ i))ᶜ) (p : ℂ)
    {K : Set ℂ} (compact : IsCompact K) (connected : IsConnected K)
    (inside : K⊆connectedComponentIn (⋃ i, range (ξ i))ᶜ p) :
    ∃ F : Set ℂ, IsOpen F ∧ IsSimplyConnected F ∧ K⊆F ∧
      F⊆connectedComponentIn (⋃ i, range (ξ i))ᶜ p := by
  let C := connectedComponentIn (⋃ i, range (ξ i))ᶜ p
  obtain ⟨F,openF,connectedF,compactF,KF,boundaryF,simplyF⟩ :=
    compact_connected_filled_plane_neighborhood compact connected openComplement.connectedComponentIn inside
  have misses (i : ι) (t : ℝ) : ξ i t∉F := by
    apply proper_plane_line_avoiding_frontier_misses_bounded_open (ξ i) (closed i) openF
      (compactF.isBounded.subset subset_closure) _ t
    intro r hr
    have absent := connectedComponentIn_subset _ _ (boundaryF hr)
    exact absent (mem_iUnion.mpr ⟨i,mem_range_self r⟩)
  have outside : F⊆(⋃ i, range (ξ i))ᶜ := by
    intro z hz present
    obtain ⟨i,t,rfl⟩ := mem_iUnion.mp present
    exact misses i t hz
  obtain ⟨z,hz⟩ := connected.nonempty
  have same := connectedComponentIn_eq (inside hz)
  refine ⟨F,openF,simplyF,KF,?_⟩
  rw [same]
  exact connectedF.isPreconnected.subset_connectedComponentIn (KF hz) outside

/-- Full simple connectivity, proved for arbitrary continuous loops.
Jordan filling alone is not taken as the definition of simple connectivity. -/
theorem proper_line_complement_component_simply_connected
    {ι : Type*} (ξ : ι → ℝ → ℂ) (closed : ∀ i, IsClosedEmbedding (ξ i))
    (openComplement : IsOpen (⋃ i, range (ξ i))ᶜ) {p : ℂ}
    (present : p∈(⋃ i, range (ξ i))ᶜ) :
    IsSimplyConnected (connectedComponentIn (⋃ i, range (ξ i))ᶜ p) := by
  let C := connectedComponentIn (⋃ i, range (ξ i))ᶜ p
  have connected : IsConnected C := ⟨⟨p,mem_connectedComponentIn present⟩,isPreconnected_connectedComponentIn⟩
  apply isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mpr
  refine ⟨openComplement.connectedComponentIn.isConnected_iff_isPathConnected.mp connected,?_⟩
  intro x γ inside
  have compact : IsCompact (range γ) := isCompact_range γ.continuous
  have connectedγ : IsConnected (range γ) := isConnected_range γ.continuous
  obtain ⟨F,_openF,simplyF,contains,FC⟩ :=
    proper_line_complement_compact_simply_connected_neighborhood ξ closed openComplement p
      compact connectedγ (by rintro z ⟨t,rfl⟩; exact inside t)
  obtain ⟨H,hH⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp simplyF).2 x γ
    (fun t => contains (mem_range_self t))
  exact ⟨H,fun t => FC (hH t)⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.proper_line_complement_component_simply_connected
