import TwoAxisHelicoid.PaperTheFirstCrossingOfAPrescribedIntrinsicRadiusOnAnActualMaterialPathKeepsEveryEarlierPointInsideThatRadius
import TwoAxisHelicoid.PaperEverySmallBallAboutANonzeroTrueSingularityRealizesAPhysicalOpenIntervalOfExactMaterialHeights
import TwoAxisHelicoid.PaperSameFilterDivergingDiagonal
import TwoAxisHelicoid.PaperIntrinsicRiemannianShortPaths
import TwoAxisHelicoid.PaperRawEuclideanInducedMetric
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
/-- An entire continuous arc collapses to the same spatial singularity while
its material endpoint reaches half the prescribed intrinsic radius. The
arc stays on the same physical intrinsic disk throughout. -/
theorem one_actual_path_collapsing_spatially_to_a_nonzero_genuine_singularity_reaches_the_half_radius_inside_every_growing_one_sided_intrinsic_ball
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(sh:Tendsto a atTop (𝓝 0)){l:Filter ℕ}(finer:l≤atTop)
    {w n:E3}(nz:w≠0)(unit:‖n‖=1)
    (blow:∀V∈𝓝 w,∀B:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) q)
    (p:ℕ→s.carrier)(S e:ℕ→ℝ)
    (close:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (p i))) l (𝓝 w))
    (positive:∀ᶠ i in l,0<S i)(small:Tendsto e l (𝓝 0))
    (one:∀ᶠ i in l,∀q:s.carrier,riemannianEDistOf s.physicalInducedMetric (p i) q<ENNReal.ofReal (S i/a i)→
        inner ℝ (a i • coordinateToEuclidean (s.position q)-w) n<e i):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∃δ:ℕ→ℝ,Tendsto δ l (𝓝 0) ∧ ∀ᶠ i in l,∃z:s.carrier,∃γ:Path (p i) z,
      riemannianEDistOf s.physicalInducedMetric (p i) z=ENNReal.ofReal ((S i/2)/a i) ∧
      (∀t:unitInterval,X i (γ t)∈ball w (δ i) ∧ riemannianEDistOf s.physicalInducedMetric (p i) (γ t)≤ENNReal.ofReal ((S i/2)/a i)) ∧
      ∀b∈Icc (0:ℝ) (S i/2),∃t:unitInterval,riemannianEDistOf s.physicalInducedMetric (p i) (γ t)=ENNReal.ofReal (b/a i):=by
  intro X
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let g:=s.physicalInducedMetric
  let _:=intrinsicSurfaceMetric g
  let d:=fun j:ℕ=>(j:ℝ)+1
  have dp(j:ℕ):0<d j:=by dsimp only [d];positivity
  let P:=fun (j i:ℕ)=>∃z:s.carrier,∃γ:Path (p i) z,
    dist (p i) z=(S i/2)/a i ∧ ∀t:unitInterval,X i (γ t)∈ball w (d j)⁻¹ ∧ dist (p i) (γ t)≤(S i/2)/a i
  have each(j:ℕ):∀ᶠ i in l,P j i:=by
    obtain ⟨r,rp,joins⟩:=every_pair_of_original_material_samples_sufficiently_near_a_nonzero_true_singularity_is_joined_in_any_prescribed_spatial_ball s ap sh nz blow (d j)⁻¹ (inv_pos.mpr (dp j))
    obtain ⟨h,hp,upper⟩:=every_true_off_origin_curvature_singularity_has_original_material_at_positive_height_on_any_designated_side s ap sh nz blow n unit rp
    filter_upwards [close.eventually (ball_mem_nhds w rp),joins.filter_mono finer,upper.filter_mono finer,positive,small.eventually_lt_const hp,one] with i seed join ⟨v,near,high⟩ pos ceiling bound
    have far:S i/a i≤dist (p i) v:=by
      by_contra! bad
      have ed:riemannianEDistOf g (p i) v<ENNReal.ofReal (S i/a i):=by rw [←intrinsicSurfaceMetric_edist,edist_dist,ENNReal.ofReal_lt_ofReal_iff (div_pos pos (ap i))];exact bad
      exact (bound v ed).not_ge (ceiling.le.trans high)
    obtain ⟨α,inside⟩:=join (p i) v seed near
    obtain ⟨z,γ,eq,rangeγ,safe⟩:=a_material_path_reaching_a_continuous_radial_threshold_has_a_whole_initial_arc_inside_the_threshold_with_endpoint_exactly_on_it α (fun q=>dist (p i) q) (continuous_const.dist continuous_id)
      (show dist (p i) (p i)<(S i/2)/a i by rw [dist_self];exact div_pos (half_pos pos) (ap i))
      ((div_le_div_of_nonneg_right (half_le_self pos.le) (ap i).le).trans far)
    refine ⟨z,γ,eq,fun t=>⟨?_,safe t⟩⟩
    obtain ⟨u,eu⟩:=rangeγ (mem_range_self t)
    exact eu ▸ inside u
  obtain ⟨k,kg,ok⟩:=diverging_diagonal_of_eventually_each finer P each
  have big:Tendsto (fun i=>d (k i)) l atTop:=by
    apply tendsto_atTop_mono' _ _ (show Tendsto (fun i=>(k i:ℝ)) l atTop from tendsto_natCast_atTop_atTop.comp kg)
    exact Filter.Eventually.of_forall (fun _=>le_add_of_nonneg_right zero_le_one)
  refine ⟨fun i=>(d (k i))⁻¹,tendsto_inv_atTop_zero.comp big,?_⟩
  filter_upwards [ok,positive] with i ⟨z,γ,eq,inside⟩ pos
  have ed(q:s.carrier):riemannianEDistOf g (p i) q=ENNReal.ofReal (dist (p i) q):=by rw [←intrinsicSurfaceMetric_edist,edist_dist]
  refine ⟨z,γ,(ed z).trans (congrArg ENNReal.ofReal eq),fun t=>⟨(inside t).1,(ed _).trans_le (ENNReal.ofReal_le_ofReal (inside t).2)⟩,?_⟩
  intro b hb
  let h:=fun t:unitInterval=>dist (p i) (γ t)
  obtain ⟨t,hₜ⟩:=intermediate_value_univ (f:=h) 0 1 (continuous_const.dist γ.continuous) (show b/a i∈Icc (h 0) (h 1) from ⟨by simpa only [h,Path.source,dist_self] using div_nonneg hb.1 (ap i).le,by simpa only [h,Path.target,eq] using div_le_div_of_nonneg_right hb.2 (ap i).le⟩)
  exact ⟨t,(ed _).trans (congrArg ENNReal.ofReal hₜ)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_actual_path_collapsing_spatially_to_a_nonzero_genuine_singularity_reaches_the_half_radius_inside_every_growing_one_sided_intrinsic_ball
