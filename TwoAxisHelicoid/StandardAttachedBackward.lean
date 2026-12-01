import TwoAxisHelicoid.PhysicalBridgeAttachedBackward
import TwoAxisHelicoid.StandardBackwardBranchExtension

set_option autoImplicit false
namespace TwoAxisHelicoid
open Complex Set Topology Matrix

/-- Concrete backward continuation retaining attachment to the chosen
point in the actual surface carrier. -/
theorem physical_bridge_standard_backward_extension_attached {M : Type*}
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
    (edge : ∀ q∈frontier K, 4*B≤‖coordinateToEuclidean (Y q)‖)
    (transportAccess : interior K∩physicalSegmentTube Y 0 (backwardBridgeCenter B) (4*r)⊆U) :
    ∃ a b x y : M, JoinedIn U p x ∧ a∈interior K ∧ b∈interior K ∧
      ‖coordinateToEuclidean (Y a)‖<r ∧ ‖coordinateToEuclidean (Y b)‖<r ∧
      x∈interior K ∧ y∈interior K ∧
      ‖coordinateToEuclidean (Y x-backwardBridgeCenter B)‖<r ∧
      ‖coordinateToEuclidean (Y y-backwardBridgeCenter B)‖<r ∧
      connectedComponentIn {q | ‖coordinateToEuclidean (Y q-backwardBridgeCenter B)‖<B} x≠
        connectedComponentIn {q | ‖coordinateToEuclidean (Y q-backwardBridgeCenter B)‖<B} y ∧
      ∃ γ : Path x y, a∈range γ ∧ b∈range γ ∧
        ∀ t, γ t∈interior K ∧
          (γ t∈physicalSegmentTube Y 0 (backwardBridgeCenter B) (4*r) ∨
            γ t∈physicalSegmentTube Y 0 (horizontalBridgeCenter B) (4*r) ∨
            ‖coordinateToEuclidean (Y (γ t)-horizontalBridgeCenter B)‖<5*B/4) := by
  have bp : 0<B := by linarith
  have room : r<B := by linarith
  have backward : backwardBridgeCenter B 0≤0 := by
    change -3*B≤0
    linarith
  have horizontal : backwardBridgeCenter B 2=0 := rfl
  have targetBound : ‖coordinateToEuclidean (backwardBridgeCenter B)‖≤3*B :=
    (backwardBridgeCenter_norm bp.le).le
  have margin : backwardBridgeCenter B 0+B≤4*r := by
    change -3*B+B≤4*r
    linarith
  have boundary : ∀ q∈frontier K, 3*B+max (4*r) B≤‖coordinateToEuclidean (Y q)‖ := by
    intro q hq
    rw [max_eq_right (by linarith : 4*r≤B)]
    linarith [edge q hq]
  exact physical_bridge_backward_extension_attached continuousY regular minimal compactK parameter image
    positive gap thin branches room backward horizontal targetBound margin boundary transportAccess

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.physical_bridge_standard_backward_extension_attached
