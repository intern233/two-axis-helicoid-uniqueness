import TwoAxisHelicoid.PaperTheDyadicFirstHitHalfStabilityArgumentWorksOnAnySinglePhysicalConformalWindowOfAnArbitraryGenusSurface
import TwoAxisHelicoid.PaperBlowdownUniformDiskTopology
import TwoAxisHelicoid.PaperRawEuclideanInducedMetric
import TwoAxisHelicoid.PaperIntrinsicRiemannianShortPaths
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Arbitrarily large true intrinsic balls avoiding the fixed genus core are
contained in a single embedded planar patch of the material surface. The
patch is the material component of a specific Euclidean observation ball. -/
theorem every_original_intrinsic_ball_smaller_than_the_physical_distance_from_the_genus_core_lies_in_its_own_planar_material_component
    (s:PaperSurface):
    let X:=coordinateToEuclidean ∘ s.position
    let g:=s.physicalInducedMetric
    ∃B>0,∀q:s.carrier,∀r:ℝ,0<r→B+r≤‖X q‖→
      let V:=connectedComponentIn (X ⁻¹' ball (X q) r) q
      IsOpen V ∧ Nonempty (V≃ₜℂ) ∧ {x|riemannianEDistOf g q x<ENNReal.ofReal r}⊆V:=by
  intro X g
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _ : LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  let _:=intrinsicSurfaceMetric g
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  obtain ⟨B,bp,disks⟩:=paper_all_ball_components_outside_core_are_open_disks s
  refine ⟨B,bp,?_⟩
  intro q r rp far V
  obtain ⟨D⟩:=disks r (X q) far q (mem_ball_self rp)
  refine ⟨(isOpen_ball.preimage emb.continuous).connectedComponentIn,⟨D.trans Homeomorph.unitBall.symm⟩,?_⟩
  intro x near
  have first:dist x q<r:=by
    rw [dist_comm,←ENNReal.ofReal_lt_ofReal_iff rp,←edist_dist,intrinsicSurfaceMetric_edist]
    exact near
  obtain ⟨γ,short⟩:=intrinsicSurfaceMetric_short_paths g q x r first
  have ballSub:range γ⊆X ⁻¹' ball (X q) r:=by
    rintro _ ⟨t,rfl⟩
    have u:=short t
    have b:riemannianEDistOf g (γ t) q≤ENNReal.ofReal (dist (γ t) q):=by rw [←intrinsicSurfaceMetric_edist,edist_dist]
    have le:=ambient_distance_le_marked_intrinsic_radius g s.smooth (fun _ _ _=>rfl) dist_nonneg b
    exact mem_ball.mpr (le.trans_lt u)
  have side:range γ⊆V:=(isConnected_range γ.continuous).isPreconnected.subset_connectedComponentIn ⟨0,γ.source⟩ ballSub
  exact side ⟨1,γ.target⟩

/-- All true closed intrinsic balls are compact because the original physical
inclusion is proper and decreases distance. -/
theorem all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact (s:PaperSurface)(q:s.carrier){r:ℝ}(rp:0≤r):
    IsCompact {x|riemannianEDistOf s.physicalInducedMetric q x≤ENNReal.ofReal r}:=by
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let X:=coordinateToEuclidean ∘ s.position
  have emb:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  apply (emb.isProperMap.isCompact_preimage (isCompact_closedBall (X q) r)).of_isClosed_subset
    (intrinsic_surface_closed_ball_isClosed _ q rp)
  intro x hx
  exact mem_closedBall.mpr ((dist_comm _ _).trans_le (ambient_distance_le_marked_intrinsic_radius s.physicalInducedMetric s.smooth (fun _ _ _=>rfl) rp hx))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_intrinsic_ball_smaller_than_the_physical_distance_from_the_genus_core_lies_in_its_own_planar_material_component
#print axioms TwoAxisHelicoid.Paper.all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact
