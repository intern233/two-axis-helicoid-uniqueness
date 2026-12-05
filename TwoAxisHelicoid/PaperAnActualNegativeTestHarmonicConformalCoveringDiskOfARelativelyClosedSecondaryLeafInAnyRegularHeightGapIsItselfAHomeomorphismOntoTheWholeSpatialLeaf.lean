import TwoAxisHelicoid.PaperSimplyConnectedCoverEquivalence
import TwoAxisHelicoid.PaperEachNegativeTestActualSecondaryLeafHasTheSpatialSubspaceTopologyIsOpenInTheEntireMaterialTraceAndUniformlyLiftsEveryContinuousClosedSpatialLoopBackToGenuinelyClosedOriginalCurves
import TwoAxisHelicoid.PaperEverySpatiallyOpenSingleSecondaryLeafRelativelyClosedInAnyOpenHeightSlabIsIntrinsicallySimplyConnectedOnceItsPhysicalLoopsAreUniformlyTrackedByTrueClosedOriginalCurves
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Complex InnerProductSpace MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff
/-- Under a negative compact test the global covering parameter is the
global embedded disk itself whenever the slab leaf is relatively closed.
The identification agrees with the prescribed material parameter at all points. -/
theorem SecondaryBlowdownAtlas.a_genuine_negative_test_disk_cover_of_a_relatively_closed_regular_height_gap_leaf_is_a_homeomorphism_onto_its_entire_spatial_image
    {s:PaperSurface}{c:ℕ→s.carrier}{a t:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop){S:Set E3}
    (A:SecondaryBlowdownAtlas s c (fun i=>a i/t i) l S (secondaryMaterialTrace s c (fun i=>a i/t i) l)){x:E3}(reg:x∈secondaryMaterialTrace s c (fun i=>a i/t i) l\S)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν){F:ℂ→Fin 3→ℝ}
    (track:RegularCenteredMaterialTrack c (fun i=>a i/t i) l (coordinateToEuclidean ∘ F) unitDiskOpen)
    (onto:(coordinateToEuclidean ∘ F) '' unitDiskOpen=A.leaf x)
    (geom:∀z∈unitDiskOpen,(∀j,HarmonicAt (fun w=>F w j) z) ∧ ConformalCoordinateDerivatives F z ∧ Injective (fderiv ℝ F z))
    (trial:∃φ:ℂ→ℝ,ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ⊆unitDiskOpen ∧
      (∫z,planeGradientSq φ z-jacobiPotentialDensity F z*(φ z)^2)<0)
    (ap:∀i,0<a i)(tp:∀i,0<t i)(az:Tendsto a (l:Filter ℕ) (𝓝 0))(tz:Tendsto t (l:Filter ℕ) (𝓝 0))
    {w:E3}(nz:w≠0)(ow:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (c i))) (l:Filter ℕ) (𝓝 w))
    (n:E3)(un:‖n‖=1)(lo hi:ℝ)(inside:∀y∈A.leaf x,inner ℝ n y∈Ioo lo hi)
    (closedSide:∀y∈closure (A.leaf x),inner ℝ n y∈Ioo lo hi → y∈A.leaf x):
    letI:=A.intrinsicLeafTopology reg
    ∀P:RiemannUnitDisk→IntrinsicSecondaryLeaf A x,IsCoveringMap P →
      (∀v:RiemannUnitDisk,(P v).position=coordinateToEuclidean (F v)) →
      ∃j:RiemannUnitDisk≃ₜA.leaf x,∀v,(j v:E3)=coordinateToEuclidean (F v) := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  intro P cover agree
  let X:=IntrinsicSecondaryLeaf.position (A:=A) (x:=x)
  obtain ⟨emb,near,tracks⟩:=A.a_negative_test_on_a_true_secondary_leaf_gives_intrinsic_embedding_relative_openness_in_the_whole_trace_and_closed_material_tracks_on_every_spatial_loop finer reg normal (Or.inr rfl) track onto geom trial
  let _:SimplyConnectedSpace (IntrinsicSecondaryLeaf A x):=A.a_spatially_open_secondary_leaf_whose_loops_have_closed_original_tracks_is_simply_connected_if_relatively_closed_in_an_open_height_slab reg emb near ap tp az tz nz ow tracks n un lo hi inside closedSide
  let _:PreconnectedSpace RiemannUnitDisk:=Subtype.preconnectedSpace (convex_ball (0:ℂ) 1).isPreconnected
  let _:LocallyPathConnectedSpace (IntrinsicSecondaryLeaf A x):=ChartedSpace.locallyPathConnectedSpace ℂ _
  obtain ⟨j,eq⟩:=connected_cover_homeomorph_of_simply_connected P cover (⟨0,mem_ball_self zero_lt_one⟩:RiemannUnitDisk)
  have im:range X=A.leaf x:=by ext p;exact ⟨fun ⟨q,eq⟩=>eq ▸ q.mem_leaf,fun hp=>⟨⟨p,hp⟩,rfl⟩⟩
  let e:IntrinsicSecondaryLeaf A x≃ₜA.leaf x:=emb.toHomeomorph.trans (Homeomorph.setCongr im)
  refine ⟨j.trans e,?_⟩
  intro v
  change (j v).position=_
  rw [eq]
  exact agree v
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SecondaryBlowdownAtlas.a_genuine_negative_test_disk_cover_of_a_relatively_closed_regular_height_gap_leaf_is_a_homeomorphism_onto_its_entire_spatial_image
