import TwoAxisHelicoid.PaperEachNegativeTestActualSecondaryLeafHasTheSpatialSubspaceTopologyIsOpenInTheEntireMaterialTraceAndUniformlyLiftsEveryContinuousClosedSpatialLoopBackToGenuinelyClosedOriginalCurves
import TwoAxisHelicoid.PaperEverySpatiallyOpenSingleSecondaryLeafRelativelyClosedInAnyOpenHeightSlabIsIntrinsicallySimplyConnectedOnceItsPhysicalLoopsAreUniformlyTrackedByTrueClosedOriginalCurves
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Complex InnerProductSpace MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff ENNReal
/-- For a genuine negative-test leaf the only obstruction to filling its
spatial loops within a regular height gap is a new, distinct, genuine
area-concentrating material leaf at an interior accumulation point. -/
theorem SecondaryBlowdownAtlas.every_negative_test_material_leaf_in_a_regular_height_gap_is_simply_connected_or_accumulates_at_a_different_original_area_concentration_in_the_same_open_gap
    {s:PaperSurface}{c:ℕ→s.carrier}{a t:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop){S:Set E3}
    (A:SecondaryBlowdownAtlas s c (fun i=>a i/t i) l S (secondaryMaterialTrace s c (fun i=>a i/t i) l)){x:E3}(reg:x∈secondaryMaterialTrace s c (fun i=>a i/t i) l\S)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν){F:ℂ→Fin 3→ℝ}{Ω:Set ℂ}(domain:Ω=univ ∨ Ω=ball (0:ℂ) 1)
    (track:RegularCenteredMaterialTrack c (fun i=>a i/t i) l (coordinateToEuclidean ∘ F) Ω)
    (onto:(coordinateToEuclidean ∘ F) '' Ω=A.leaf x)
    (geom:∀z∈Ω,(∀j,HarmonicAt (fun w=>F w j) z) ∧ ConformalCoordinateDerivatives F z ∧ Injective (fderiv ℝ F z))
    (trial:∃φ:ℂ→ℝ,ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ⊆Ω ∧
      (∫z,planeGradientSq φ z-jacobiPotentialDensity F z*(φ z)^2)<0)
    (ap:∀i,0<a i)(tp:∀i,0<t i)(az:Tendsto a (l:Filter ℕ) (𝓝 0))(tz:Tendsto t (l:Filter ℕ) (𝓝 0))
    {w:E3}(nz:w≠0)(ow:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (c i))) (l:Filter ℕ) (𝓝 w))
    (n:E3)(unit:‖n‖=1)(lo hi:ℝ)(within:∀y∈A.leaf x,inner ℝ n y∈Ioo lo hi)
    (regularGap:∀y:E3,inner ℝ n y∈Ioo lo hi → y∉S)
    (bounded:∀y∉S,∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,
      dist (coordinateToEuclidean (centeredCurvatureDilation s.position (c i) (a i/t i) p)) y<R →
        surfaceCurvatureScale (centeredCurvatureDilation s.position (c i) (a i/t i)) p≤B):
    let Z:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (c i) (a i/t i) v)
    let M:=areaConcentrationSet (fun i V=>(ENNReal.ofReal (a i/t i))^2*s.physicalRiemannianArea ((Z i) ⁻¹' V)) (l:Filter ℕ)
    letI:=A.intrinsicLeafTopology reg
    SimplyConnectedSpace (IntrinsicSecondaryLeaf A x) ∨
      ∃y∈closure (A.leaf x),inner ℝ n y∈Ioo lo hi ∧ y∉A.leaf x ∧ y∉S ∧ y∈M := by
  intro Z M
  let _:=A.intrinsicLeafTopology reg
  by_cases closedSide:∀y∈closure (A.leaf x),inner ℝ n y∈Ioo lo hi → y∈A.leaf x
  · obtain ⟨emb,localLeaf,tracks⟩:=A.a_negative_test_on_a_true_secondary_leaf_gives_intrinsic_embedding_relative_openness_in_the_whole_trace_and_closed_material_tracks_on_every_spatial_loop finer reg normal domain track onto geom trial
    exact Or.inl (A.a_spatially_open_secondary_leaf_whose_loops_have_closed_original_tracks_is_simply_connected_if_relatively_closed_in_an_open_height_slab reg emb localLeaf ap tp az tz nz ow tracks n unit lo hi within closedSide)
  · push Not at closedSide
    obtain ⟨y,cy,gy,miss⟩:=closedSide
    have sy:=regularGap y gy
    exact Or.inr ⟨y,cy,gy,miss,sy,A.at_every_regular_spatial_accumulation_point_of_a_different_leaf_the_original_rescaled_surface_areas_concentrate finer normal reg cy miss sy (bounded y sy)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SecondaryBlowdownAtlas.every_negative_test_material_leaf_in_a_regular_height_gap_is_simply_connected_or_accumulates_at_a_different_original_area_concentration_in_the_same_open_gap
