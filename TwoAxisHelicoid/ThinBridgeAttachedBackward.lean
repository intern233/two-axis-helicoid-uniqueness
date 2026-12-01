import TwoAxisHelicoid.StandardAttachedBackward
import TwoAxisHelicoid.AttachedBranchCoordinates
import TwoAxisHelicoid.ThinBridgeStandardBackward

set_option autoImplicit false
namespace TwoAxisHelicoid
open Complex Set Topology AffineMap
open scoped ComplexConjugate

/-- Backward branches with an explicit access path from the specified
point. The access path stays inside the same disk and the physical ball
of radius `14B`; the narrower separating bridge retains its own region. -/
def StandardBackwardBridgeFrom {M : Type*} [TopologicalSpace M]
    (Y : M → Fin 3 → ℝ) (K : Set M) (r B : ℝ) (p : M) : Prop :=
  ∃ a b x y : M,
    JoinedIn {q | q∈interior K ∧ ‖coordinateToEuclidean (Y q)‖<14*B} p x ∧
    a∈interior K ∧ b∈interior K ∧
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

theorem StandardBackwardBridgeFrom.forget {M : Type*} [TopologicalSpace M]
    {Y : M → Fin 3 → ℝ} {K : Set M} {r B : ℝ} {p : M}
    (h : StandardBackwardBridgeFrom Y K r B p) : StandardBackwardBridge Y K r B := by
  obtain ⟨a,b,x,y,_,properties⟩ := h
  exact ⟨a,b,x,y,properties⟩

theorem backward_tube_norm_lt {M : Type*} {Y : M → Fin 3 → ℝ}
    {r B : ℝ} (positive : 0<r) (gap : 16*r<B) {q : M}
    (tube : q∈physicalSegmentTube Y 0 (backwardBridgeCenter B) (4*r)) :
    ‖coordinateToEuclidean (Y q)‖<4*B := by
  have bp : 0<B := by linarith
  obtain ⟨t,ht,small⟩ := tube
  let L := lineMap (coordinateToEuclidean (0 : Fin 3 → ℝ))
    (coordinateToEuclidean (backwardBridgeCenter B)) t
  have lineBound : ‖L‖≤3*B := by
    simp only [L,lineMap_apply_module,map_zero,smul_zero,zero_add,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg ht.1,backwardBridgeCenter_norm bp.le]
    nlinarith [ht.2]
  have triangle := norm_add_le (coordinateToEuclidean (Y q)-L) L
  rw [sub_add_cancel,←dist_eq_norm] at triangle
  change dist (coordinateToEuclidean (Y q)) L<4*r at small
  linarith

/-- The whole backward bridge and its attachment are constructed from
the actual initial bridge. Its access path has radius `8B` before the
translation and radius `14B` afterwards, because the center moves by
at most `6B`. No new path or component assumption is introduced. -/
theorem thin_bridge_standard_backward_attached {M : Type*}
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
    {p : M} (branches : PhysicalBranchConnectionFrom Y K r B c d
      {q | q∈interior K ∧ ‖coordinateToEuclidean (Y q)‖<8*B} p) :
    ∃ (u : ℂ) (unit : ‖u‖=1),
      let Z := lineAxisCoordinates u unit c ∘ Y
      (∀ q∈K, |Z q 2|≤r/200) ∧
      (∀ q∈frontier K, 4*B<‖coordinateToEuclidean (Z q)‖) ∧
      StandardBackwardBridgeFrom Z K r B p := by
  have bp : 0<B := by linarith
  obtain ⟨u,unit,movedThin,movedBranches⟩ :=
    physical_branch_standard_coordinates_attached bp height distance thin centerHeight branches
  let Z := lineAxisCoordinates u unit c ∘ Y
  let U := {q | q∈interior K ∧ ‖coordinateToEuclidean (Z q)‖<14*B}
  have slab : ∀ q∈K, |Z q 2|≤r/200 := by
    intro q hq
    linarith [movedThin q hq]
  have boundary : ∀ q∈frontier K, 4*B<‖coordinateToEuclidean (Z q)‖ :=
    fun q hq => lineAxisCoordinates_sphere_boundary_clearance u unit bp centerBound (edge q hq)
  have accessBound : {q | q∈interior K ∧ ‖coordinateToEuclidean (Y q)‖<8*B}⊆U := by
    intro q hq
    refine ⟨hq.1,?_⟩
    change ‖coordinateToEuclidean (verticalRotation (conj u) (Y q-c))‖<14*B
    rw [unit_vertical_rotation_physical_norm (by simpa using unit),map_sub]
    exact (norm_sub_le _ _).trans_lt (by linarith [hq.2])
  have attached : PhysicalBranchConnectionFrom Z K r B 0 (horizontalBridgeCenter B) U p := by
    obtain ⟨a,b,aK,bK,aNear,bNear,separate,bridge,access⟩ := movedBranches
    exact ⟨a,b,aK,bK,aNear,bNear,separate,bridge,access.mono accessBound⟩
  have interiorBranches := physical_standard_bridge_interior_attached positive gap
    (fun q hq => (boundary q hq).le) attached
  have actual : PhysicalBranchConnectionFrom Z (range χ) r B 0 (horizontalBridgeCenter B) U p := by
    rw [image]
    exact interiorBranches
  have tubeAccess : interior K∩physicalSegmentTube Z 0 (backwardBridgeCenter B) (4*r)⊆U := by
    intro q hq
    exact ⟨hq.1,(backward_tube_norm_lt positive gap hq.2).trans (by linarith)⟩
  obtain ⟨cont,reg,zero⟩ := line_axis_coordinates_regular_minimal continuousY regular minimal u unit c
  refine ⟨u,unit,slab,boundary,?_⟩
  exact physical_bridge_standard_backward_extension_attached cont reg zero compactK parameter image
    positive gap slab actual (fun q hq => (boundary q hq).le) tubeAccess

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thin_bridge_standard_backward_attached
