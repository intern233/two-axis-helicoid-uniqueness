import TwoAxisHelicoid.PaperMorreyClosedPhysicalDisk
import TwoAxisHelicoid.PaperHeightBallPhysicalTrapping
import TwoAxisHelicoid.PaperCompactSubdiskOfPhysicalTrapping

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Manifold Topology Bundle
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
private local instance : PreconnectedSpace (cm1OpenDisk 1):=
  isPreconnected_iff_preconnectedSpace.mp (convex_ball (0:ℂ) 1).isPreconnected

/-- Along the same exhaustion all intrinsic height balls surrounding
the original anchors are eventually compact, on these very same disks. -/
theorem exhausting_closed_disks_have_compact_height_balls
    {ι:Type*} (l:Filter ι) {T:E3→L[ℝ]ℝ} (unit:‖T‖≤1) (Y:ι→PhysicalClosedHeightDisk T)
    (escaping:∀ F:Set E3,IsCompact F → F⊆{v:E3|0<T v} → ∀ᶠ j in l,
      ∀ w:closedBall (0:ℂ) 1,(w:ℂ)∈sphere 0 1 → (Y j).extension w∉F)
    (p:ι→cm1OpenDisk 1) {C:Set E3} (compact:IsCompact C) (non:C.Nonempty)
    (inside:C⊆{v:E3|0<T v}) (anchors:∀ j,(Y j).X (p j)∈C) {R:ℝ} (rp:0≤R) :
    ∀ᶠ j in l,IsCompact {q:cm1OpenDisk 1|riemannianEDistOf (Y j).heightMetric (p j) q≤ENNReal.ofReal R} := by
  obtain ⟨K,kc,ins,clip⟩:=exists_compact_trapping_height_metric_balls T unit compact non inside R
  filter_upwards [escaping K kc ins] with j bd
  apply compact_intrinsic_subdisk_of_physical_trapping (cm1OpenDisk 1) rfl (Y j).extension (Y j).heightMetric
    (fun z:cm1OpenDisk 1=>(Y j).X z) (fun w hw=>(Y j).agree ⟨w,hw⟩) (p j) rp kc.isClosed _ bd
  intro q hq
  exact clip (Y j).heightMetric (fun z:cm1OpenDisk 1=>(Y j).X z)
    ((euclidean_chart_restriction_smooth _ _ (Y j).smooth).of_le (by simp)) (fun z=>(Y j).positive z z.2)
    (Y j).speed (p j) (anchors j) q hq rp

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.exhausting_closed_disks_have_compact_height_balls
