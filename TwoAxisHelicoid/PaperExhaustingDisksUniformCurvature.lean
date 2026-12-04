import TwoAxisHelicoid.PaperPhysicalDiskInteriorCurvature
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal

/-- Escaping physical disk boundaries give a common positive ordinary radius,
compact doubled intrinsic balls, and uniform curvature at every center
in the chosen halfspace compact, along the original filter. -/
theorem exhausting_closed_disks_have_local_uniform_curvature
    {ι:Type*} (l:Filter ι) {T:E3→L[ℝ]ℝ} (Y:ι→PhysicalClosedHeightDisk T)
    (escaping:∀ F:Set E3,IsCompact F → F⊆{v:E3|0<T v} → ∀ᶠ j in l,
      ∀ w:closedBall (0:ℂ) 1,(w:ℂ)∈sphere 0 1 → (Y j).extension w∉F)
    {E:Set E3} (compact:IsCompact E) (inside:E⊆{v:E3|0<T v}) :
    ∃ R:ℝ,0<R ∧ ∀ᶠ j in l,∀ p:cm1OpenDisk 1,(Y j).X p∈E →
      IsCompact {q|riemannianEDistOf (Y j).ordinaryMetric p q≤ENNReal.ofReal (2*R)} ∧
        ∀ q:cm1OpenDisk 1,riemannianEDistOf (Y j).ordinaryMetric p q≤ENNReal.ofReal R →
        surfaceCurvatureScale (Y j).cartesian q≤2*universalStableCurvatureConstant/R := by
  let H: Set E3 := {v:E3|0<T v}
  obtain ⟨δ,dp,sub⟩:=compact.exists_cthickening_subset_open (isOpen_lt continuous_const T.continuous) inside
  obtain ⟨a,ap,ca⟩:=compact.exists_isCompact_cthickening
  let r:=min δ a
  have rp:0<r:=lt_min dp ap
  have small:cthickening r E⊆cthickening δ E:=cthickening_mono (min_le_left ..) E
  have small':cthickening r E⊆cthickening a E:=cthickening_mono (min_le_right ..) E
  have K:=ca.of_isClosed_subset isClosed_cthickening small'
  refine ⟨r/2,half_pos rp,?_⟩
  filter_upwards [escaping (cthickening r E) K (small.trans sub)] with j off p hp
  apply (Y j).curvature_bound_away_from_actual_boundary p (half_pos rp)
  intro w hw
  by_contra! near
  apply off w hw
  apply closedBall_subset_cthickening hp r
  change dist ((Y j).extension w) ((Y j).X p)≤r
  linarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.exhausting_closed_disks_have_local_uniform_curvature
