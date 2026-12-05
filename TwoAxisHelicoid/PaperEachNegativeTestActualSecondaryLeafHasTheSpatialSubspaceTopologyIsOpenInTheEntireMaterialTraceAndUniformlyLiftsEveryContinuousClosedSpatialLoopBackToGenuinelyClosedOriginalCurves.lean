import TwoAxisHelicoid.PaperTheImageOfANegativeSecondaryMinimalCoverIsAnOpenPieceOfTheEntireSpatialMaterialTraceAndEveryInteriorBoundaryOffItsOwnLeafIsAnOriginalCurvatureOrAreaConcentration
import TwoAxisHelicoid.PaperEveryClosedSpatialLoopOnThePhysicalImageOfANegativeSecondaryMinimalLeafIsUniformlyTrackedByGenuinelyClosedContinuousCurvesOnTheOriginalSurface
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Complex InnerProductSpace MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff
/-- A negative compact test forces the actual intrinsic secondary leaf to
be embedded, relatively open in the full spatial trace, and tracked with
closed original material on all its physical loops. -/
theorem SecondaryBlowdownAtlas.a_negative_test_on_a_true_secondary_leaf_gives_intrinsic_embedding_relative_openness_in_the_whole_trace_and_closed_material_tracks_on_every_spatial_loop
    {s:PaperSurface}{c:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop){S:Set E3}
    (A:SecondaryBlowdownAtlas s c b l S (secondaryMaterialTrace s c b l)){x:E3}(reg:x∈secondaryMaterialTrace s c b l\S)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν){F:ℂ→Fin 3→ℝ}{Ω:Set ℂ}(domain:Ω=univ ∨ Ω=ball (0:ℂ) 1)
    (track:RegularCenteredMaterialTrack c b l (coordinateToEuclidean ∘ F) Ω)
    (onto:(coordinateToEuclidean ∘ F) '' Ω=A.leaf x)
    (geom:∀z∈Ω,(∀j,HarmonicAt (fun w=>F w j) z) ∧ ConformalCoordinateDerivatives F z ∧ Injective (fderiv ℝ F z))
    (trial:∃φ:ℂ→ℝ,ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ⊆Ω ∧
      (∫z,planeGradientSq φ z-jacobiPotentialDensity F z*(φ z)^2)<0):
    let Z:=fun i v=>coordinateToEuclidean (centeredCurvatureDilation s.position (c i) (b i) v)
    let L:=secondaryMaterialTrace s c b l
    letI:=A.intrinsicLeafTopology reg
    IsEmbedding (IntrinsicSecondaryLeaf.position (A:=A) (x:=x)) ∧
      (∀y∈A.leaf x,A.leaf x∈𝓝[L] y) ∧
      ∀γ:C(unitInterval,E3),γ 0=γ 1 → (∀u,γ u∈A.leaf x) → ∀ε>0,
        ∀ᶠ i in (l:Filter ℕ),∃α:C(unitInterval,s.carrier),α 0=α 1 ∧ ∀u,dist (Z i (α u)) (γ u)<ε := by
  intro Z L
  let _:=A.intrinsicLeafTopology reg
  let X:=IntrinsicSecondaryLeaf.position (A:=A) (x:=x)
  have openLeaf:=track.the_whole_negative_test_image_is_spatially_open_inside_the_full_original_material_trace finer A.positive normal domain geom trial
  dsimp only [] at openLeaf
  have rows:=track.all_closed_loops_in_the_spatial_image_of_a_negative_secondary_cover_have_genuinely_closed_uniform_original_material_approximations finer A.positive normal domain geom trial
  dsimp only [] at rows
  rw [onto] at openLeaf rows
  refine ⟨?_,openLeaf,rows⟩
  refine ⟨isInducing_iff_nhds.mpr (fun p=>le_antisymm ((A.intrinsicLeaf_position_continuous reg).tendsto p).le_comap ?_),fun _ _ eq=>IntrinsicSecondaryLeaf.ext eq⟩
  intro W wn
  obtain ⟨V,sub,ov,pv⟩:=mem_nhds_iff.mp wn
  let yr:=A.leaf_subset_regular reg p.mem_leaf
  let P:=A.patches p.position yr
  have im:=track.at_each_mark_of_a_negative_test_cover_the_entire_spatial_image_has_exactly_the_germ_of_each_actual_disk finer A.positive normal domain geom trial p.position (onto ▸ p.mem_leaf) P.disk 0 (mem_ball_self P.disk.positive) P.atCenter
  rw [onto,←P.normalizing_its_parameter_does_not_change_the_spatial_germ] at im
  have vn:X '' V∈𝓝[A.leaf x] p.position:=by rw [im];exact ov p pv
  obtain ⟨r,rp,covered⟩:=Metric.mem_nhdsWithin_iff.mp vn
  apply Filter.mem_of_superset (Filter.preimage_mem_comap (Metric.ball_mem_nhds p.position rp))
  intro q hq
  obtain ⟨u,uv,eq⟩:=covered ⟨hq,q.mem_leaf⟩
  exact (show u=q from IntrinsicSecondaryLeaf.ext eq) ▸ sub uv
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SecondaryBlowdownAtlas.a_negative_test_on_a_true_secondary_leaf_gives_intrinsic_embedding_relative_openness_in_the_whole_trace_and_closed_material_tracks_on_every_spatial_loop
