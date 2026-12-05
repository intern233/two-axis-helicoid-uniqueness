import TwoAxisHelicoid.PaperFailureOfWeakChordArcAtOneUniversalFractionOfAPhysicalRadiusForcesActualOriginalCurvatureGreaterThanTwoOverThatRadiusInsideItsDoubleIntrinsicBall
import TwoAxisHelicoid.PaperLargeOriginalCurvatureTrapsEverySheetMeetingItsScaledBall
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
/-- A good scale captures the entire physical window around a sufficiently
curved material point, including arbitrarily many other sheets. A single
intrinsically distant sample in the window gives the reverse curvature bound. -/
theorem all_spatial_sheets_near_a_high_curvature_center_in_a_good_weak_chord_ball_have_true_short_material_paths_and_a_second_far_sheet_bounds_its_curvature:
    ∃P>0,∀s:PaperSurface,∃B>0,∀{a δ u ρ:ℝ},0<a→0<δ→0<u→0<ρ→P*ρ≤δ*u→
    let X:=fun q:s.carrier=>a • coordinateToEuclidean (s.position q)
    let κ:=surfaceCurvatureScale (fun q=>a • s.position q)
    ∀p:s.carrier,a*B+δ*u≤‖X p‖→OriginalWeakChordArcAt s a δ p u→
      (1≤ρ*κ p→∀q:s.carrier,dist (X q) (X p)<ρ→
        riemannianEDistOf s.physicalInducedMetric p q<ENNReal.ofReal ((u/2)/a) ∧ HasShortPhysicalPath X p q (u/2)) ∧
      (∀q:s.carrier,dist (X q) (X p)<ρ→ENNReal.ofReal ((u/2)/a)≤riemannianEDistOf s.physicalInducedMetric p q→κ p<1/ρ) := by
  obtain ⟨P,pp,all⟩:=a_large_original_curvature_center_captures_every_sheet_meeting_the_smaller_ball
  refine ⟨P,pp,?_⟩
  intro s
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  obtain ⟨B,bp,capture⟩:=all s
  refine ⟨B,bp,?_⟩
  intro a δ u ρ ap _ up rp radii X κ p far good
  have cap(high:1≤ρ*κ p)(q:s.carrier)(near:dist (X q) (X p)<ρ):riemannianEDistOf s.physicalInducedMetric p q<ENNReal.ofReal ((u/2)/a) ∧ HasShortPhysicalPath X p q (u/2):=by
    have inside:=capture a ap ρ rp p ((add_le_add_right radii (a*B)).trans (by simpa only [add_comm] using far)) high q near
    have comp: q∈connectedComponentIn (X ⁻¹' ball (X p) (δ*u)) p:=
      connectedComponentIn_mono p (preimage_mono (ball_subset_ball radii)) inside
    have intrinsic:=good q comp
    let X₀:=coordinateToEuclidean ∘ s.position
    have raw:=has_short_physical_path_of_intrinsic_distance s.physicalInducedMetric X₀ s.physical_position_smooth_immersion.1 (fun _ _=>rfl) p q (div_pos (half_pos up) ap) intrinsic
    have scale(x y:s.carrier):dist (X x) (X y)=a*dist (X₀ x) (X₀ y):=by change dist (a • _) (a • _)=_;rw [dist_smul₀,Real.norm_of_nonneg ap.le];rfl
    refine ⟨intrinsic,?_⟩
    convert raw.of_dist_scale ap scale using 1
    field_simp
  refine ⟨cap,?_⟩
  intro q near remote
  apply (lt_div_iff₀ rp).mpr
  rw [mul_comm]
  exact lt_of_not_ge (fun high=>remote.not_gt (cap high q near).1)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_spatial_sheets_near_a_high_curvature_center_in_a_good_weak_chord_ball_have_true_short_material_paths_and_a_second_far_sheet_bounds_its_curvature
