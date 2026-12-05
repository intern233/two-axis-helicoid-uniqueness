import TwoAxisHelicoid.PaperTangentDiskBoundsPhysicalComponent
import TwoAxisHelicoid.PaperLocalCurvatureOnMovingWindowsOfArbitrarilyRecenteredOriginalSurfacesGivesUniformGenuineTangentDisksInAllTheSmallerWindows
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace MeasureTheory Manifold
open scoped Topology Manifold ContDiff RealInnerProductSpace ENNReal
open DifferentialGeometry.Integral.Measure
noncomputable section

/-- The normalized area of each physical connected component meeting the smaller concentric
ball is bounded at all sufficiently large scales with the given curvature bound. -/
theorem local_curvature_in_windows_with_moving_centers_gives_uniform_physical_component_area
    (s:PaperSurface) {l:Filter ℕ} {a:ℕ→ℝ} (ap:∀j,0<a j) (x:ℕ→E3)
    (regular:∃R:ℝ,0<R ∧ ∃ B:ℝ,∀ᶠ j in l,∀p:s.carrier,dist (a j • coordinateToEuclidean (s.position p)) (x j)<R →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (N:s.carrier→E3) (continuous:Continuous N) (unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0):
    ∃r:ℝ,0<r ∧ ∀ρ:ℝ,0<ρ→ρ≤r→∃b:ℝ≥0∞,b<⊤ ∧ ∀ᶠ j in l,
      let Z:=fun p:s.carrier=>a j • coordinateToEuclidean (s.position p)
      ∀p:s.carrier,dist (Z p) (x j)<ρ→(ENNReal.ofReal (a j))^2*s.physicalRiemannianArea
        (connectedComponentIn (Z ⁻¹' ball (x j) (2*ρ)) p)≤b:=by
  obtain ⟨B,D,_,Dp,_,graphs⟩:=local_curvature_in_windows_with_moving_centers_gives_uniform_tangent_disks s ap x regular N continuous unit orth
  refine ⟨D/8,by positivity,?_⟩
  intro ρ ep small
  have room:4*ρ<D:=by linarith
  let U:=closedBall (0:ℂ) (4*ρ)
  let k:=ENNReal.ofReal (4/(Measure.addHaarScalarFactor (modelHaar (E:=ℂ)) volume:ℝ))
  refine ⟨k*(modelHaar (E:=ℂ)) U,ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall (0:ℂ) _).measure_lt_top,?_⟩
  filter_upwards [graphs] with j disks
  intro Z p center
  obtain ⟨G⟩:=disks p (center.trans_le small)
  have trapped:=raw_tangent_disk_traps_connected_component (ap j) G (unit p) ep room center
  exact (mul_le_mul_of_nonneg_left (measure_mono trapped) bot_le).trans
    (rescaled_single_tangent_graph_riemannian_area_bound (ap j) G (unit p) measurableSet_closedBall (closedBall_subset_ball room))
end
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.local_curvature_in_windows_with_moving_centers_gives_uniform_physical_component_area
