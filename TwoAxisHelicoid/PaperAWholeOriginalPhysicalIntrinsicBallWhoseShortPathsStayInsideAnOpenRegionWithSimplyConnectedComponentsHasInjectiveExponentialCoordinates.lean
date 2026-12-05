import TwoAxisHelicoid.PaperEveryTrueIntrinsicBallOutsideTheFixedPhysicalGenusCoreHasInjectiveExponentialCoordinatesAndControlledCurvatureWheneverItsTotalCurvatureIsBounded
import TwoAxisHelicoid.PaperTheGenuineAxialHalfTurnSwapsMaterialSidesPreservesCurvatureAndShortPaths
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold NNReal ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
/-- An open slit region containing all short physical paths gives genuine
injective exponential coordinates throughout the original intrinsic ball.
The distance to the ambient image of the topological genus core is immaterial. -/
theorem an_original_intrinsic_ball_whose_short_paths_remain_in_an_open_region_with_simply_connected_components_is_a_normal_intrinsic_ball
    (s:PaperSurface){a B:ℝ}(ap:0<a)(bp:0<B)(p:s.carrier){U:Set s.carrier}(op:IsOpen U)
    (sc:∀x∈U,IsSimplyConnected (connectedComponentIn U x))
    (safe:∀q:s.carrier,HasShortPhysicalPath (fun z=>a • coordinateToEuclidean (s.position z)) p q B→q∈U):
    IsNormalIntrinsicBall s.physicalInducedMetric p (B/a) := by
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _ : LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  let _:=s.physical_sigmaCompactSpace
  let g:=s.physicalInducedMetric
  let X:=coordinateToEuclidean ∘ s.position
  let Z:=fun z=>a • X z
  have self:HasShortPhysicalPath Z p p B:=by
    exact ⟨Path.refl p,0,by simpa using bp.le,by intro x y;simp only [Function.comp_apply,Path.refl_apply,edist_self,ENNReal.coe_zero,zero_mul,le_refl]⟩
  let _ : SimplyConnectedSpace (connectedComponentIn U p):=sc p (safe p self)
  have compact(t:ℝ):IsCompact {q|riemannianEDistOf g p q≤ENNReal.ofReal t}:=by
    by_cases nonneg:0≤t
    · exact all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s p nonneg
    · simpa only [ENNReal.ofReal_of_nonpos (le_of_not_ge nonneg),ENNReal.ofReal_zero] using all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s p (le_refl (0:ℝ))
  apply normal_intrinsic_ball_of_simply_connected_subset g p compact (minimal_nonpos_curv_sectional g s.smooth (fun _ _ _=>rfl) s.regular_charts s.minimal) (show IsOpen (connectedComponentIn U p) from op.connectedComponentIn)
  intro q near
  have orig:=has_short_physical_path_of_intrinsic_distance g X s.physical_position_smooth_immersion.1 (fun _ _=>rfl) p q (div_pos bp ap) near
  have scale(u v:s.carrier):dist (Z u) (Z v)=a*dist (X u) (X v):=by rw [show Z u=a • X u from rfl,show Z v=a • X v from rfl,dist_smul₀,Real.norm_of_nonneg ap.le]
  have short:HasShortPhysicalPath Z p q B:=by convert orig.of_dist_scale ap scale using 1;field_simp
  obtain ⟨γ,k,cap,lip⟩:=short
  have rangeU:range γ⊆U:=by
    rintro _ ⟨u,rfl⟩
    exact safe _ (short_original_physical_path_has_a_short_prefix γ k cap lip u)
  exact ((isConnected_range γ.continuous).isPreconnected.subset_connectedComponentIn ⟨0,γ.source⟩ rangeU) ⟨1,γ.target⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_original_intrinsic_ball_whose_short_paths_remain_in_an_open_region_with_simply_connected_components_is_a_normal_intrinsic_ball
