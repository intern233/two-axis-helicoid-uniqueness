import TwoAxisHelicoid.PhysicalTubeBranchExchange

namespace TwoAxisHelicoid
open Set Metric Topology

/-- The actual two-center bridge together with a path from a specified
point to its first endpoint. The access path has its own explicit region;
the narrow bridge used for separation is retained unchanged. -/
def PhysicalBranchConnectionFrom {M : Type*} [TopologicalSpace M]
    (Y : M → Fin 3 → ℝ) (K : Set M) (r B : ℝ) (c d : Fin 3 → ℝ)
    (U : Set M) (p : M) : Prop :=
  ∃ x y : M, x∈K ∧ y∈K ∧
    ‖coordinateToEuclidean (Y x-c)‖<r ∧ ‖coordinateToEuclidean (Y y-c)‖<r ∧
    connectedComponentIn {q | ‖coordinateToEuclidean (Y q-c)‖<B} x≠
      connectedComponentIn {q | ‖coordinateToEuclidean (Y q-c)‖<B} y ∧
    JoinedIn {q | q∈K ∧ (q∈physicalSegmentTube Y c d (4*r) ∨
      ‖coordinateToEuclidean (Y q-d)‖<5*B/4)} x y ∧ JoinedIn U p x

theorem PhysicalBranchConnectionFrom.forget {M : Type*} [TopologicalSpace M]
    {Y : M → Fin 3 → ℝ} {K U : Set M} {r B : ℝ} {c d : Fin 3 → ℝ} {p : M}
    (h : PhysicalBranchConnectionFrom Y K r B c d U p) :
    PhysicalBranchConnection Y K r B c d := by
  obtain ⟨x,y,xK,yK,xNear,yNear,separate,bridge,_⟩ := h
  exact ⟨x,y,xK,yK,xNear,yNear,separate,bridge⟩

/-- Exchanging the separated end of a bridge preserves attachment to
the specified original point. The attachment follows the actual first
transport path if the second center is selected. -/
theorem physical_branches_exchange_end_attached {M : Type*}
    [TopologicalSpace M] [T2Space M] [LocallyPathConnectedSpace M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    {K : Set M} (compactK : IsCompact K)
    {c d : Fin 3 → ℝ} {r B : ℝ} (positive : 0<r) (gap : r<B)
    {a₁ a₂ b₁ b₂ : M} (a₁K : a₁∈K) (a₂K : a₂∈K) (b₁K : b₁∈K) (b₂K : b₂∈K)
    (a₁near : ‖coordinateToEuclidean (Y a₁-c)‖<r)
    (a₂near : ‖coordinateToEuclidean (Y a₂-c)‖<r)
    (b₁near : ‖coordinateToEuclidean (Y b₁-d)‖<r)
    (b₂near : ‖coordinateToEuclidean (Y b₂-d)‖<r)
    (separate : connectedComponentIn {q | ‖coordinateToEuclidean (Y q-c)‖<B} a₁≠
      connectedComponentIn {q | ‖coordinateToEuclidean (Y q-c)‖<B} a₂)
    (initial : JoinedIn {q | q∈K ∧ ‖coordinateToEuclidean (Y q-c)‖<5*B/4} a₁ a₂)
    (first : JoinedIn (K∩physicalSegmentTube Y c d (4*r)) a₁ b₁)
    (second : JoinedIn (K∩physicalSegmentTube Y c d (4*r)) a₂ b₂)
    (edge : ∀ q∈frontier K, B≤‖coordinateToEuclidean (Y q-d)‖)
    {U : Set M} {p : M} (access : JoinedIn U p a₁)
    (tubeAccess : K∩physicalSegmentTube Y c d (4*r)⊆U) :
    PhysicalBranchConnectionFrom Y K r B c d U p ∨
      PhysicalBranchConnectionFrom Y K r B d c U p := by
  let S := {q : M | ‖coordinateToEuclidean (Y q-d)‖<B}
  by_cases apart : connectedComponentIn S b₁≠connectedComponentIn S b₂
  · right
    refine ⟨b₁,b₂,b₁K,b₂K,b₁near,b₂near,apart,?_,access.trans (first.mono tubeAccess)⟩
    let W := {q | q∈K ∧ (q∈physicalSegmentTube Y d c (4*r) ∨
      ‖coordinateToEuclidean (Y q-c)‖<5*B/4)}
    have tube : K∩physicalSegmentTube Y c d (4*r)⊆W := by
      intro q hq
      exact ⟨hq.1,Or.inl ((physicalSegmentTube_comm Y c d (4*r)) ▸ hq.2)⟩
    exact ((first.mono tube).symm.trans
      (initial.mono (fun q hq => ⟨hq.1,Or.inr hq.2⟩))).trans (second.mono tube)
  · left
    have openS : IsOpen S := isOpen_lt
      ((coordinateToEuclidean.continuous.comp (continuousY.sub continuous_const)).norm) continuous_const
    have avoids : Disjoint S (frontier K) := Set.disjoint_left.mpr
      (fun q hq boundary => hq.not_ge (edge q boundary))
    have member : b₂∈connectedComponentIn S b₁ :=
      (not_ne_iff.mp apart).symm ▸ mem_connectedComponentIn (b₂near.trans gap)
    have middle := compact_patch_component_path compactK openS avoids b₁K
      (b₁near.trans gap) member
    refine ⟨a₁,a₂,a₁K,a₂K,a₁near,a₂near,separate,?_,access⟩
    let W := {q | q∈K ∧ (q∈physicalSegmentTube Y c d (4*r) ∨
      ‖coordinateToEuclidean (Y q-d)‖<5*B/4)}
    have tube : K∩physicalSegmentTube Y c d (4*r)⊆W :=
      fun q hq => ⟨hq.1,Or.inl hq.2⟩
    have ball : interior K∩S⊆W := by
      intro q hq
      refine ⟨interior_subset hq.1,Or.inr ?_⟩
      have bp := positive.trans gap
      exact hq.2.trans (by linarith)
    exact ((first.mono tube).trans (middle.mono ball)).trans (second.mono tube).symm

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.physical_branches_exchange_end_attached
