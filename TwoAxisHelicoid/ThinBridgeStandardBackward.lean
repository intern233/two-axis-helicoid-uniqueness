import TwoAxisHelicoid.PhysicalBridgeInteriorRestriction

namespace TwoAxisHelicoid
open Complex Set Topology

/-- An actual backward bridge, including its path in the original surface
carrier and separation in the full-carrier physical ball. This is an output
configuration; it is not part of the original surface hypotheses. -/
def StandardBackwardBridge {M : Type*} [TopologicalSpace M]
    (Y : M → Fin 3 → ℝ) (K : Set M) (r B : ℝ) : Prop :=
  ∃ a b x y : M, a∈interior K ∧ b∈interior K ∧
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
          ‖coordinateToEuclidean (Y (γ t)-horizontalBridgeCenter B)‖<5*B/4)

/-- The centers, coordinate normalization, interior confinement and backward
separation are all constructed from the actual thin-disk bridge. The original
boundary radius `16B` supplies the margin after translating its center. -/
theorem thin_bridge_standard_backward {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {K : Set M} (compactK : IsCompact K)
    {χ : Schoenflies.Plane → M} (parameter : IsOpenEmbedding χ)
    (image : range χ=interior K)
    {r B δ : ℝ} (positive : 0<r) (gap : 16*r<B)
    (thin : ∀ q∈K, |Y q 2|≤δ) (width : δ≤r/400)
    {c d : Fin 3 → ℝ} (height : d 2=c 2)
    (centerHeight : |c 2|≤δ)
    (distance : ‖coordinateToEuclidean (d-c)‖=5*B/2)
    (centerBound : ‖coordinateToEuclidean c‖≤6*B)
    (edge : ∀ q∈frontier K, ‖coordinateToEuclidean (Y q)‖=16*B)
    (branches : PhysicalBranchConnection Y K r B c d) :
    ∃ (u : ℂ) (unit : ‖u‖=1),
      let Z := lineAxisCoordinates u unit c ∘ Y
      (∀ q∈K, |Z q 2|≤r/200) ∧
      (∀ q∈frontier K, 4*B<‖coordinateToEuclidean (Z q)‖) ∧
      StandardBackwardBridge Z K r B := by
  have bp : 0<B := by linarith
  obtain ⟨u,unit,movedThin,movedBranches⟩ :=
    physical_branch_standard_coordinates bp height distance thin centerHeight branches
  let Z := lineAxisCoordinates u unit c ∘ Y
  have slab : ∀ q∈K, |Z q 2|≤r/200 := by
    intro q hq
    have bound := movedThin q hq
    linarith
  have boundary : ∀ q∈frontier K, 4*B<‖coordinateToEuclidean (Z q)‖ := by
    intro q hq
    exact lineAxisCoordinates_sphere_boundary_clearance u unit bp centerBound (edge q hq)
  have interiorBranches := physical_standard_bridge_interior positive gap
    (fun q hq => (boundary q hq).le) movedBranches
  have actual : PhysicalBranchConnection Z (range χ) r B 0 (horizontalBridgeCenter B) := by
    rw [image]
    exact interiorBranches
  obtain ⟨cont,reg,zero⟩ := line_axis_coordinates_regular_minimal continuousY regular minimal u unit c
  refine ⟨u,unit,slab,boundary,?_⟩
  exact physical_bridge_standard_backward_extension cont reg zero compactK parameter image
    positive gap slab actual (fun q hq => (boundary q hq).le)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thin_bridge_standard_backward
