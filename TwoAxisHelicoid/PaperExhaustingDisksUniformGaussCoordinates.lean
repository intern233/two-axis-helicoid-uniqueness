import TwoAxisHelicoid.PaperStableDiskGaussCoordinates
import TwoAxisHelicoid.PaperHeightBallPhysicalTrapping

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Manifold Topology Bundle
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
private local instance : PreconnectedSpace (cm1OpenDisk 1):=
  isPreconnected_iff_preconnectedSpace.mp (convex_ball (0:ℂ) 1).isPreconnected

/-- At every point over a prescribed halfspace compact, the actual
separating disks admit the same scale of holomorphic Weierstrass
coordinates, eventually in the original filter. -/
theorem exhausting_closed_disks_have_uniform_gauss_coordinates
    {ι:Type*} (l:Filter ι) {T:E3→L[ℝ]ℝ} (Y:ι→PhysicalClosedHeightDisk T)
    (escaping:∀ F:Set E3,IsCompact F → F⊆{v:E3|0<T v} → ∀ᶠ j in l,
      ∀ w:closedBall (0:ℂ) 1,(w:ℂ)∈sphere 0 1 → (Y j).extension w∉F)
    {E:Set E3} (compact:IsCompact E) (inside:E⊆{v:E3|0<T v}) :
    ∃ a:ℝ,0<a ∧ ∀ᶠ j in l,∀ p:cm1OpenDisk 1,(Y j).X p∈E →
      HasUniformPhysicalGaussCoordinate (Y j).toPhysicalStableHeightDisk p a := by
  obtain ⟨R,rp,each⟩:=exhausting_closed_disks_have_local_uniform_curvature l Y escaping compact inside
  let a:=universalStableCurvatureConstant/R
  have C1:=universalStableCurvatureConstant_ge_one
  have ap:0<a:=div_pos (lt_of_lt_of_le zero_lt_one C1) rp
  have prod:a*R=universalStableCurvatureConstant:=div_mul_cancel₀ _ rp.ne'
  refine ⟨a,ap,?_⟩
  filter_upwards [each] with j hj p hp
  obtain ⟨cc,curv⟩:=hj p hp
  apply (Y j).toPhysicalStableHeightDisk.uniform_gauss_coordinate_of_curvature p ap rp (prod ▸ C1) cc
  intro q hq
  calc
    _≤2*universalStableCurvatureConstant/R:=curv q hq
    _=2*a:=by dsimp [a]; ring

/-- The spatial charts cover all points of any fixed intrinsically
bounded height ball on the actual disks. No conformal parametrization,
jet bounds or positive injectivity radius is assumed. -/
theorem exhausting_closed_disks_have_uniform_gauss_coordinates_on_height_balls
    {ι:Type*} (l:Filter ι) {T:E3→L[ℝ]ℝ} (unit:‖T‖≤1) (Y:ι→PhysicalClosedHeightDisk T)
    (escaping:∀ F:Set E3,IsCompact F → F⊆{v:E3|0<T v} → ∀ᶠ j in l,
      ∀ w:closedBall (0:ℂ) 1,(w:ℂ)∈sphere 0 1 → (Y j).extension w∉F)
    (p:ι→cm1OpenDisk 1) {C:Set E3} (compact:IsCompact C) (non:C.Nonempty)
    (inside:C⊆{v:E3|0<T v}) (anchors:∀ j,(Y j).X (p j)∈C) {R:ℝ} (rp:0≤R) :
    ∃ a:ℝ,0<a ∧ ∀ᶠ j in l,∀ q:cm1OpenDisk 1,riemannianEDistOf (Y j).heightMetric (p j) q≤ENNReal.ofReal R →
      HasUniformPhysicalGaussCoordinate (Y j).toPhysicalStableHeightDisk q a := by
  obtain ⟨K,kc,ins,clip⟩:=exists_compact_trapping_height_metric_balls T unit compact non inside R
  obtain ⟨a,ap,late⟩:=exhausting_closed_disks_have_uniform_gauss_coordinates l Y escaping kc ins
  refine ⟨a,ap,?_⟩
  filter_upwards [late] with j hj q hq
  apply hj q
  apply clip (Y j).heightMetric (fun z:cm1OpenDisk 1=>(Y j).X z) _ (fun z=>(Y j).positive z z.2)
    (Y j).speed (p j) (anchors j) q hq rp
  exact (euclidean_chart_restriction_smooth (cm1OpenDisk 1) (Y j).X (Y j).smooth).of_le (by simp)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.exhausting_closed_disks_have_uniform_gauss_coordinates_on_height_balls
