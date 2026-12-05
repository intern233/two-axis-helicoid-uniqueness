import TwoAxisHelicoid.PaperTheTrueOriginalEndCompanionControlsAllPhysicalPathDetoursBetweenExteriorPointsEvenWhenThePathsCrossTheTopologyCore
import TwoAxisHelicoid.PaperOnEachSufficientlyLargeExactOriginalSphereEveryLongitudeAroundOneEquatorCarriesArbitrarilyManyOriginalPointsWithPairwiseSuperlinearConjugateSeparation
import TwoAxisHelicoid.PaperRawEuclideanInducedMetric
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal

/-- All pairwise distances use the full original induced metric,
including every path that crosses the compact genus core. The spatial
radius, meridian, and number of separated points are fixed exactly. -/
theorem on_every_large_exact_original_sphere_under_quadratic_curvature_decay_every_longitude_of_one_thin_equatorial_band_carries_arbitrarily_many_points_pairwise_far_in_the_whole_induced_riemannian_metric
    (s:PaperSurface){C R₀:ℝ}(positive:0<C)
    (cap:∀q:s.carrier,R₀≤‖coordinateToEuclidean (s.position q)‖ →
      ‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q≤C)
    (k:ℕ)(T ε:ℝ)(tp:0<T)(ep:0<ε):
    let X:=coordinateToEuclidean ∘ s.position
    ∀ᶠ r:ℝ in atTop,∃n:E3,‖n‖=1 ∧ ∀x∈sphere (0:E3) 1,inner ℝ x n=0 →
      ∃s₀:Finset s.carrier,s₀.card=k ∧
        (∀p∈s₀,‖X p‖=r ∧ ∃w b:ℝ,0<w ∧ |w-1|<ε ∧ |b|<ε ∧ r⁻¹ • X p=w • x+b • n) ∧
        ∀p∈s₀,∀q∈s₀,p≠q → ¬HasShortPhysicalPath X p q (T*r) ∧
          ENNReal.ofReal (T*r)<riemannianEDistOf s.physicalInducedMetric p q:=by
  intro X
  obtain ⟨K,Y,R,ck,rc,ru,ro,law⟩:=s.raw_end_physical_conjugate_and_spatial_normal
  obtain ⟨D,B,_,_,bound⟩:=every_true_original_end_companion_has_a_uniform_additive_bound_for_all_unrestricted_original_paths_including_those_crossing_the_topology_core s K Y R law ck
  have many:=every_sufficiently_large_exact_original_sphere_under_quadratic_curvature_decay_has_arbitrarily_many_pairwise_companion_separated_actual_points_at_each_longitude_of_one_equatorial_band s positive cap K Y R ck rc ru ro law k (T+2) ε (by linarith) ep
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :ConnectedSpace s.carrier:=s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  filter_upwards [many,eventually_gt_atTop (max 0 (max D B))] with r rows large
  have rp:0<r:=(le_max_left _ _).trans_lt large
  have far:D≤r:=((le_max_left D B).trans (le_max_right _ _)).trans large.le
  have big:B<r:=((le_max_right D B).trans (le_max_right _ _)).trans_lt large
  obtain ⟨n,nu,angles⟩:=rows
  refine ⟨n,nu,?_⟩
  intro x xu xn
  obtain ⟨E,num,live,sep⟩:=angles x xu xn
  refine ⟨E,num,live,?_⟩
  intro p hp q hq ne
  have gap:=sep q hq p hp ne.symm
  have no(U:ℝ)(u:U≤(T+1)*r):¬HasShortPhysicalPath X p q U:=by
    intro path
    have small:=bound n nu p q (by rw [(live _ hp).1];exact far) (by rw [(live _ hq).1];exact far) U path
    linarith only [gap,small,u,big]
  have upp:T*r<(T+1)*r:=by linarith only [rp]
  refine ⟨no _ upp.le,?_⟩
  by_contra! bad
  have ed:=has_short_physical_path_of_intrinsic_distance s.physicalInducedMetric X s.physical_position_smooth_immersion.1
    (fun _ _=>rfl) p q (show 0<(T+1)*r by positivity) (bad.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr upp))
  exact no _ le_rfl ed
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_every_large_exact_original_sphere_under_quadratic_curvature_decay_every_longitude_of_one_thin_equatorial_band_carries_arbitrarily_many_points_pairwise_far_in_the_whole_induced_riemannian_metric
