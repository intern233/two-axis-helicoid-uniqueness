import TwoAxisHelicoid.PaperScaledOriginalIntrinsicCurvatureControlTrapsTheWholeConnectedSubball
import TwoAxisHelicoid.PaperEveryLipschitzMaterialPathMeasuredWithPhysicalChordsBoundsTheExactDistanceInTheOriginalInducedRiemannianMetric
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian

/-- The component of the small ambient ball through its material center
is contained in the open intrinsic half ball. Both distances are taken
on the same original surface at the specified physical scale. -/
def OriginalWeakChordArcAt (s:PaperSurface)(a δ:ℝ)(p:s.carrier)(r:ℝ):Prop:=
  let X:=fun q=>a • coordinateToEuclidean (s.position q)
  ∀q∈connectedComponentIn (X ⁻¹' ball (X p) (δ*r)) p,
    riemannianEDistOf s.physicalInducedMetric p q<ENNReal.ofReal ((r/2)/a)

theorem a_scaled_material_short_path_bounds_the_actual_original_riemannian_distance
    (s:PaperSurface){a B:ℝ}(ap:0<a){p q:s.carrier}
    (path:HasShortPhysicalPath (fun v=>a • coordinateToEuclidean (s.position v)) p q B):
    riemannianEDistOf s.physicalInducedMetric p q≤ENNReal.ofReal (B/a):=by
  let X:=coordinateToEuclidean ∘ s.position
  have scale(u v:s.carrier):dist (X u) (X v)=a⁻¹*dist (a • X u) (a • X v):=by
    rw [dist_smul₀,Real.norm_of_nonneg ap.le,←mul_assoc,inv_mul_cancel₀ ap.ne',one_mul]
  have orig:=path.of_dist_scale (inv_pos.mpr ap) scale
  rw [div_eq_inv_mul]
  exact the_full_induced_riemannian_distance_is_bounded_by_the_actual_speed_of_every_material_lipschitz_path s orig

/-- Every bad weak chord-arc scale contains an actual nearby point of
large unnormalized curvature. The material path realizing proximity has
length at most twice the bad scale in the scaled geometry. -/
theorem failure_of_weak_chord_arc_at_a_universal_fraction_of_a_material_radius_forces_curvature_above_two_over_that_radius_on_a_short_physical_path:
    ∃δ>0,δ<1/2 ∧ ∀(s:PaperSurface){a r:ℝ},0<a→0<r→∀p:s.carrier,¬OriginalWeakChordArcAt s a δ p r→
      ∃v:s.carrier,HasShortPhysicalPath (fun q=>a • coordinateToEuclidean (s.position q)) p v (2*r) ∧
        2/r<surfaceCurvatureScale (fun q=>a • s.position q) v := by
  obtain ⟨d,dp,small,trap⟩:=scaled_original_intrinsic_curvature_control_traps_a_uniform_small_component
  let δ:=d/4
  have pos:0<δ:=div_pos dp (by norm_num)
  have tiny:80*δ<1/2:=by dsimp only [δ];linarith only [small]
  refine ⟨δ,pos,by linarith only [tiny,pos],?_⟩
  intro s a r ap rp p failed
  by_contra! controlled
  apply failed
  let X:=fun q=>a • coordinateToEuclidean (s.position q)
  have cur(q:s.carrier)(path:HasShortPhysicalPath X p q (2*r)):surfaceCurvatureScale (fun q=>a • s.position q) q≤2*r⁻¹:=by simpa only [div_eq_mul_inv] using controlled q path
  have one:1≤r⁻¹*r:=by rw [inv_mul_cancel₀ rp.ne']
  have control:=trap s p a r⁻¹ r ap (inv_pos.mpr rp) rp one cur
  intro q mem
  have eq:(r⁻¹)⁻¹/4*d=δ*r:=by rw [inv_inv];dsimp only [δ];ring
  rw [eq] at control
  obtain ⟨short,_⟩:=control q mem
  have loc:X q∈ball (X p) (δ*r):=connectedComponentIn_subset (X ⁻¹' ball (X p) (δ*r)) p mem
  have ub:80*dist (X q) (X p)<r/2:=by
    have lt:=mul_lt_mul_of_pos_left (mem_ball.mp loc) (by norm_num : 0<(80:ℝ))
    nlinarith only [lt,mul_lt_mul_of_pos_right tiny rp]
  exact (a_scaled_material_short_path_bounds_the_actual_original_riemannian_distance s ap short).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (div_pos (half_pos rp) ap)).mpr ((div_lt_div_iff_of_pos_right ap).mpr ub))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_scaled_material_short_path_bounds_the_actual_original_riemannian_distance
#print axioms TwoAxisHelicoid.Paper.failure_of_weak_chord_arc_at_a_universal_fraction_of_a_material_radius_forces_curvature_above_two_over_that_radius_on_a_short_physical_path
