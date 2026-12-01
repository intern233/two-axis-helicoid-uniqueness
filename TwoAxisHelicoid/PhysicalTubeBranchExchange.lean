import TwoAxisHelicoid.CompactPatchComponentPath
import TwoAxisHelicoid.CompactPatchHorizontalPath

namespace TwoAxisHelicoid
open Complex Set Metric Topology AffineMap

/-- The actual Euclidean tube of radius r about the segment between
the two specified Cartesian centers, pulled back to the surface. -/
def physicalSegmentTube {M : Type*} (Y : M → Fin 3 → ℝ)
    (c d : Fin 3 → ℝ) (r : ℝ) : Set M :=
  {q | ∃ t∈Icc (0:ℝ) 1, dist (coordinateToEuclidean (Y q))
    (lineMap (coordinateToEuclidean c) (coordinateToEuclidean d) t)<r}

theorem physicalSegmentTube_comm {M : Type*} (Y : M → Fin 3 → ℝ)
    (c d : Fin 3 → ℝ) (r : ℝ) :
    physicalSegmentTube Y c d r=physicalSegmentTube Y d c r := by
  ext q
  constructor <;> rintro ⟨t,ht,small⟩
  · refine ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,?_⟩
    simpa only [lineMap_apply_one_sub] using small
  · refine ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,?_⟩
    simpa only [lineMap_apply_one_sub] using small

/-- Concrete data for two branches near c, distinct in its physical
ball, and joined by a path through the thin tube or the small ball
about d. Every region is a subset of the original surface carrier. -/
def PhysicalBranchConnection {M : Type*} [TopologicalSpace M]
    (Y : M → Fin 3 → ℝ) (K : Set M) (r B : ℝ) (c d : Fin 3 → ℝ) : Prop :=
  ∃ x y : M, x∈K ∧ y∈K ∧
    ‖coordinateToEuclidean (Y x-c)‖<r ∧ ‖coordinateToEuclidean (Y y-c)‖<r ∧
    connectedComponentIn {q | ‖coordinateToEuclidean (Y q-c)‖<B} x≠
      connectedComponentIn {q | ‖coordinateToEuclidean (Y q-c)‖<B} y ∧
    JoinedIn {q | q∈K ∧ (q∈physicalSegmentTube Y c d (4*r) ∨
      ‖coordinateToEuclidean (Y q-d)‖<5*B/4)} x y

/-- Continuing both branches to the second center either preserves
their separation there or yields a joining path there. In the latter
case the original separated endpoints are retained. The connecting
path in the second ball is derived in the full carrier and then
confined to the compact patch. -/
theorem physical_branches_exchange_end {M : Type*}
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
    (edge : ∀ q∈frontier K, B≤‖coordinateToEuclidean (Y q-d)‖) :
    PhysicalBranchConnection Y K r B c d ∨ PhysicalBranchConnection Y K r B d c := by
  let U := {q : M | ‖coordinateToEuclidean (Y q-d)‖<B}
  by_cases apart : connectedComponentIn U b₁≠connectedComponentIn U b₂
  · right
    refine ⟨b₁,b₂,b₁K,b₂K,b₁near,b₂near,apart,?_⟩
    let W := {q | q∈K ∧ (q∈physicalSegmentTube Y d c (4*r) ∨
      ‖coordinateToEuclidean (Y q-c)‖<5*B/4)}
    have tube : K∩physicalSegmentTube Y c d (4*r)⊆W := by
      intro q hq
      exact ⟨hq.1,Or.inl ((physicalSegmentTube_comm Y c d (4*r)) ▸ hq.2)⟩
    exact ((first.mono tube).symm.trans
      (initial.mono (fun q hq => ⟨hq.1,Or.inr hq.2⟩))).trans (second.mono tube)
  · left
    have openU : IsOpen U := isOpen_lt
      ((coordinateToEuclidean.continuous.comp (continuousY.sub continuous_const)).norm) continuous_const
    have avoids : Disjoint U (frontier K) := Set.disjoint_left.mpr
      (fun q hq boundary => hq.not_ge (edge q boundary))
    have member : b₂∈connectedComponentIn U b₁ :=
      (not_ne_iff.mp apart).symm ▸ mem_connectedComponentIn (b₂near.trans gap)
    have middle := compact_patch_component_path compactK openU avoids b₁K
      (b₁near.trans gap) member
    refine ⟨a₁,a₂,a₁K,a₂K,a₁near,a₂near,separate,?_⟩
    let W := {q | q∈K ∧ (q∈physicalSegmentTube Y c d (4*r) ∨
      ‖coordinateToEuclidean (Y q-d)‖<5*B/4)}
    have tube : K∩physicalSegmentTube Y c d (4*r)⊆W :=
      fun q hq => ⟨hq.1,Or.inl hq.2⟩
    have ball : interior K∩U⊆W := by
      intro q hq
      refine ⟨interior_subset hq.1,Or.inr ?_⟩
      have bp := positive.trans gap
      exact hq.2.trans (by linarith)
    exact ((first.mono tube).trans (middle.mono ball)).trans (second.mono tube).symm

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.physical_branches_exchange_end
