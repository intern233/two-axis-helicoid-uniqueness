import TwoAxisHelicoid.PaperPhysicalDiskInteriorCurvature
import TwoAxisHelicoid.PaperExhaustingClosedHeightBalls
import TwoAxisHelicoid.LocalParametrizationIntrinsicStability
import TwoAxisHelicoid.FiniteExponentialMetric
import TwoAxisHelicoid.FiniteExponentialDistance

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Manifold Topology Bundle
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Analysis DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
private local instance (N:TopologicalSpace.Opens ℂ) : LocallyCompactSpace N:=N.isOpen.locallyCompactSpace
private local instance (N:TopologicalSpace.Opens ℂ) : SigmaCompactSpace N:=by infer_instance

/-- Physical Jacobi stability is preserved on true finite normal-coordinate
disks of the *height* metric even if the parameter overlaps itself. -/
theorem PhysicalStableHeightDisk.height_exponential_physical_stability
    {T:E3→L[ℝ]ℝ} (Y:PhysicalStableHeightDisk T) (p:cm1OpenDisk 1) {R:ℝ} (rp:0<R)
    (compact:IsCompact {q|riemannianEDistOf Y.heightMetric p q≤ENNReal.ofReal (3*R)})
    {u:ℂ→ℝ} (smooth:ContDiff ℝ ∞ u) (support:HasCompactSupport u) (inside:tsupport u⊆ball (0:ℂ) R) :
    let b:=pullbackMetricCoefficients Y.ordinaryMetric (framedExpMap Y.heightMetric p)
    0≤planarMetricJacobiEnergy b (fun z=> -2*coefficientSectional b z 1 I) u := by
  have dom(z:ℂ)(hz:z∈ball 0 (3*R)):=framed_exp_domain_of_compact_distance_ball Y.heightMetric p compact hz
  have loc:=(finite_exponential_metric_data Y.heightMetric p isOpen_ball dom Y.sectional).2.2.2.2
  exact intrinsic_gaussian_stability_local_parametrization Y.ordinaryMetric Y.stable rp loc smooth support inside

theorem exhausting_height_exponentials_are_eventually_physically_stable_on_test
    {ι:Type*} (l:Filter ι) {T:E3→L[ℝ]ℝ} (unit:‖T‖≤1) (Y:ι→PhysicalClosedHeightDisk T)
    (escaping:∀ F:Set E3,IsCompact F → F⊆{v:E3|0<T v} → ∀ᶠ j in l,
      ∀ w:closedBall (0:ℂ) 1,(w:ℂ)∈sphere 0 1 → (Y j).extension w∉F)
    (p:ι→cm1OpenDisk 1) {C:Set E3} (compact:IsCompact C) (non:C.Nonempty)
    (inside:C⊆{v:E3|0<T v}) (anchors:∀ j,(Y j).X (p j)∈C)
    {u:ℂ→ℝ} (smooth:ContDiff ℝ ∞ u) (support:HasCompactSupport u) :
    ∀ᶠ j in l,let b:=pullbackMetricCoefficients (Y j).ordinaryMetric (framedExpMap (Y j).heightMetric (p j))
      0≤planarMetricJacobiEnergy b (fun z=> -2*coefficientSectional b z 1 I) u := by
  obtain ⟨r,sub⟩:=support.isCompact.isBounded.subset_ball (0:ℂ)
  let R:=max 1 r
  have rp:0<R:=zero_lt_one.trans_le (le_max_left ..)
  have inR:tsupport u⊆ball (0:ℂ) R:=sub.trans (ball_subset_ball (le_max_right ..))
  have late:=exhausting_closed_disks_have_compact_height_balls l unit Y escaping p compact non inside anchors
    (show 0≤3*R by positivity)
  exact late.mono (fun j hj=>(Y j).toPhysicalStableHeightDisk.height_exponential_physical_stability (p j) rp hj smooth support inR)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.exhausting_height_exponentials_are_eventually_physically_stable_on_test
