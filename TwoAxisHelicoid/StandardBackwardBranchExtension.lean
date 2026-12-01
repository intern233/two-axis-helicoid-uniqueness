import TwoAxisHelicoid.PhysicalBridgeBackwardExtension
import TwoAxisHelicoid.HorizontalBranchCoordinates

namespace TwoAxisHelicoid
open Complex Set Topology Matrix
open scoped ComplexConjugate

/-- The concrete backward center used after normalizing the bridge. -/
def backwardBridgeCenter (B : ℝ) : Fin 3 → ℝ := ![-3*B,0,0]

theorem backwardBridgeCenter_norm {B : ℝ} (nonnegative : 0≤B) :
    ‖coordinateToEuclidean (backwardBridgeCenter B)‖=3*B := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity : 0≤3*B)).mp
  have squared : ‖coordinateToEuclidean (backwardBridgeCenter B)‖^2=(-3*B)^2 := by
    simpa [backwardBridgeCenter] using bridge_cartesian_norm_sq (backwardBridgeCenter B)
  nlinarith

/-- Translating by a center at most 6B from the original origin
leaves the required 4B boundary clearance when the original
boundary lies beyond 10B. An 8B original boundary would not suffice. -/
theorem lineAxisCoordinates_boundary_clearance (u : ℂ) (unit : ‖u‖=1)
    {c P : Fin 3 → ℝ} {B : ℝ} (center : ‖coordinateToEuclidean c‖≤6*B)
    (outer : 10*B<‖coordinateToEuclidean P‖) :
    4*B<‖coordinateToEuclidean (lineAxisCoordinates u unit c P)‖ := by
  change 4*B<‖coordinateToEuclidean (verticalRotation (conj u) (P-c))‖
  rw [unit_vertical_rotation_physical_norm (by simpa using unit)]
  have triangle := norm_add_le (coordinateToEuclidean (P-c)) (coordinateToEuclidean c)
  rw [←map_add,sub_add_cancel] at triangle
  linarith

/-- In particular, the actual original boundary radius 16B supplies
the clearance needed by the later backward continuation. -/
theorem lineAxisCoordinates_sphere_boundary_clearance (u : ℂ) (unit : ‖u‖=1)
    {c P : Fin 3 → ℝ} {B : ℝ} (positive : 0<B)
    (center : ‖coordinateToEuclidean c‖≤6*B)
    (sphere : ‖coordinateToEuclidean P‖=16*B) :
    4*B<‖coordinateToEuclidean (lineAxisCoordinates u unit c P)‖ := by
  exact lineAxisCoordinates_boundary_clearance u unit center (by linarith)

/-- The actual backward extension with z=(-3B,0,0), comparison
radius B and center bound 3B. The only remaining boundary margin
is the actual normalized bound 4B; all other numerical conditions
are consequences of 0<r and 16r<B. -/
theorem physical_bridge_standard_backward_extension {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {K : Set M} (compactK : IsCompact K)
    {χ : Schoenflies.Plane → M} (parameter : IsOpenEmbedding χ)
    (image : range χ=interior K)
    {r B : ℝ} (positive : 0<r) (gap : 16*r<B)
    (thin : ∀ q∈K, |Y q 2|≤r/200)
    (branches : PhysicalBranchConnection Y (range χ) r B 0 (horizontalBridgeCenter B))
    (edge : ∀ q∈frontier K, 4*B≤‖coordinateToEuclidean (Y q)‖) :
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
  exact physical_bridge_backward_extension continuousY regular minimal compactK parameter image
    positive gap thin branches room backward horizontal targetBound margin boundary

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.lineAxisCoordinates_sphere_boundary_clearance
#print axioms TwoAxisHelicoid.physical_bridge_standard_backward_extension
