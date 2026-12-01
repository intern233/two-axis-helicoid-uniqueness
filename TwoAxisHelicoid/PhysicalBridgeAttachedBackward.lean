import TwoAxisHelicoid.PhysicalBridgeBackwardExtension
import TwoAxisHelicoid.PhysicalBranchConnectionAttachment

set_option autoImplicit false
namespace TwoAxisHelicoid
open Complex Set Topology

/-- The backward continuation retains an actual path from the specified
original point to its first backward endpoint. The only added hypothesis
is containment of the already constructed transport tube in the chosen
access region; no existence of a new geometric path is assumed. -/
theorem physical_bridge_backward_extension_attached {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {K : Set M} (compactK : IsCompact K)
    {χ : Schoenflies.Plane → M} (parameter : IsOpenEmbedding χ)
    (image : range χ=interior K)
    {r B : ℝ} (positive : 0<r) (gap : 16*r<B)
    (thin : ∀ q∈K, |Y q 2|≤r/200)
    {U : Set M} {p : M}
    (branches : PhysicalBranchConnectionFrom Y (range χ) r B 0 (horizontalBridgeCenter B) U p)
    {z : Fin 3 → ℝ} {R L : ℝ} (room : r<R)
    (backward : z 0≤0) (horizontal : z 2=0)
    (targetBound : ‖coordinateToEuclidean z‖≤L) (margin : z 0+R≤4*r)
    (edge : ∀ q∈frontier K, L+max (4*r) R≤‖coordinateToEuclidean (Y q)‖)
    (transportAccess : interior K∩physicalSegmentTube Y 0 z (4*r)⊆U) :
    ∃ a b x y : M, JoinedIn U p x ∧ a∈interior K ∧ b∈interior K ∧
      ‖coordinateToEuclidean (Y a)‖<r ∧ ‖coordinateToEuclidean (Y b)‖<r ∧
      x∈interior K ∧ y∈interior K ∧
      ‖coordinateToEuclidean (Y x-z)‖<r ∧ ‖coordinateToEuclidean (Y y-z)‖<r ∧
      connectedComponentIn {q | ‖coordinateToEuclidean (Y q-z)‖<R} x≠
        connectedComponentIn {q | ‖coordinateToEuclidean (Y q-z)‖<R} y ∧
      ∃ γ : Path x y, a∈range γ ∧ b∈range γ ∧
        ∀ t, γ t∈interior K ∧
          (γ t∈physicalSegmentTube Y 0 z (4*r) ∨
            γ t∈physicalSegmentTube Y 0 (horizontalBridgeCenter B) (4*r) ∨
            ‖coordinateToEuclidean (Y (γ t)-horizontalBridgeCenter B)‖<5*B/4) := by
  obtain ⟨a,b,aIn,bIn,aNear,bNear,separate,bridge,access⟩ := branches
  simp only [sub_zero] at aNear bNear separate
  have aK : a∈interior K := image ▸ aIn
  have bK : b∈interior K := image ▸ bIn
  have thinRange : ∀ q∈range χ, |Y q 2|≤r/200 := by
    intro q hq
    exact thin q (interior_subset (image ▸ hq))
  have apart := physical_plane_bridge_endpoints_cannot_join continuousY regular minimal parameter
    positive gap thinRange aIn bIn aNear bNear separate bridge
  have backwardApart : ¬JoinedIn {q | q∈interior K ∧ Y q 0<4*r} a b := by
    simpa only [image] using apart
  obtain ⟨x,y,xK,yK,xNear,yNear,distinct,first,second⟩ :=
    compact_thin_backward_branch_transport continuousY regular minimal compactK positive room
      backward horizontal targetBound margin edge thin (interior_subset aK) (interior_subset bK)
      aNear bNear backwardApart
  let γ : Path x y := first.somePath.symm.trans (bridge.somePath.trans second.somePath)
  have pathRange : range γ=range first.somePath∪(range bridge.somePath∪range second.somePath) := by
    dsimp only [γ]
    rw [Path.trans_range,Path.trans_range,Path.symm_range]
  refine ⟨a,b,x,y,access.trans (first.mono transportAccess),aK,bK,aNear,bNear,xK,yK,xNear,yNear,distinct,γ,?_,?_,?_⟩
  · rw [pathRange]
    exact Or.inr (Or.inl bridge.somePath.source_mem_range)
  · rw [pathRange]
    exact Or.inr (Or.inl bridge.somePath.target_mem_range)
  · intro t
    have member : γ t∈range γ := mem_range_self t
    rw [pathRange] at member
    rcases member with firstPoint | bridgePoint | secondPoint
    · obtain ⟨s,hs⟩ := firstPoint
      rw [←hs]
      have bound := first.somePath_mem s
      exact ⟨bound.1,Or.inl bound.2⟩
    · obtain ⟨s,hs⟩ := bridgePoint
      rw [←hs]
      have bound := bridge.somePath_mem s
      exact ⟨image ▸ bound.1,Or.inr bound.2⟩
    · obtain ⟨s,hs⟩ := secondPoint
      rw [←hs]
      have bound := second.somePath_mem s
      exact ⟨bound.1,Or.inl bound.2⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.physical_bridge_backward_extension_attached
