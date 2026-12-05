import TwoAxisHelicoid.PaperAnyNonflatLeafOfAnUnmarkedOriginalBlowdownForcesSuperlinearAmbientGrowthOfEveryEndConjugateInTheCentralNormalDirection
import TwoAxisHelicoid.PaperEveryNonzeroNormalizedRadialCompanionGrowthRecordOnAnUnmarkedBlowdownForcesANonzeroCurvatureSingularityOrASecondGenuineParallelPlane
import TwoAxisHelicoid.PaperRadialGrowthRecordsGiveOneMarkedSphereAndVanishingMarksAtTheOrigin
import TwoAxisHelicoid.PaperEveryBlowdownOfEveryUnmarkedOriginalSurfaceHasAGenuineCentralPlaneAndOneClosedSetOfParallelFlatHeights
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Any primary nonflat leaf of an unmarked original surface produces
another actual shrinking blowdown of that same surface with either a
genuine off-origin curvature point or a second genuine parallel plane. -/
theorem one_nonflat_leaf_of_any_unmarked_original_blowdown_forces_an_actual_secondary_blowdown_of_the_same_surface_with_a_nonzero_singularity_or_a_second_flat_plane
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n y:E3}(central:IsFlatBlowdownPlane A n 0)(yr:y∈L \ S)(gap:¬IsFlatBlowdownPlane A n (inner ℝ y n)):
    ∃(d:ℕ→ℝ)(k:Ultrafilter ℕ)(T P:Set E3)(B:BlowdownRegularAtlas s d k T P),
      Tendsto d atTop (𝓝 0) ∧ (k:Filter ℕ)≤atTop ∧ (0:E3)∈T ∧
      (∀x∈T,∀V∈𝓝 x,∀C:ℝ,∀ᶠ i in atTop,∃p:s.carrier,d i • coordinateToEuclidean (s.position p)∈V ∧ C<surfaceCurvatureScale (fun q=>d i • s.position q) p) ∧
      (∀x∉T,∃V∈𝓝 x,∃C:ℝ,∀ᶠ i in atTop,∀p:s.carrier,d i • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>d i • s.position q) p≤C) ∧
      (∀x∈P,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,d i • coordinateToEuclidean (s.position p)∈V) ∧
      (∀x∉P,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,d i • coordinateToEuclidean (s.position p)∉V) ∧
      ∃m:E3,IsFlatBlowdownPlane B m 0 ∧ ((∃z∈T,z≠0) ∨ ∃c:ℝ,c≠0 ∧ IsFlatBlowdownPlane B m c):=by
  obtain ⟨K,Y,R,ck,rc,ru,ro,law⟩:=s.raw_end_physical_conjugate_and_spatial_normal
  obtain ⟨F,bc,D,_,eq⟩:=the_true_axial_companion_admits_a_global_cutoff_bounded_on_each_ambient_ball s ck Y (fun p u off der=>(law p u off der).1) n
  have nc:=any_nonflat_leaf_of_an_arbitrary_unmarked_original_blowdown_forces_superlinear_ambient_growth_for_every_cutoff_of_its_original_scalar_conormal_height s finer sh A blow regular hits outside central yr gap K Y R ck rc ru ro law F eq
  let X:=coordinateToEuclidean ∘ s.position
  obtain ⟨q,scale,b,positive,shrink,fast,norm,mark,innerBound⟩:=superlinear_original_growth_produces_a_unit_record_and_a_linear_inner_mark_bound X F bc nc
  let V:=fun i=>scale i • X (q i)
  obtain ⟨x,_,φ,inc,conv⟩:=(isCompact_sphere (0:E3) 1).tendsto_subseq
    (show ∀i,V i∈sphere (0:E3) 1 from fun i=>mem_sphere_zero_iff_norm.mpr (norm i))
  obtain ⟨ψ,T,P,k,more,_,_,origin,_,fine,blow',reg,ht,off,⟨B⟩,_⟩:=paper_raw_blowdown_regular_atlas s (scale ∘ φ) (fun i=>positive _) (shrink.comp inc.tendsto_atTop)
  let θ:=φ ∘ ψ
  let d:=scale ∘ θ
  have sd:Tendsto d atTop (𝓝 0):=shrink.comp (inc.comp more).tendsto_atTop
  obtain ⟨m,fc,_⟩:=every_actual_blowdown_of_an_unmarked_original_surface_has_a_central_plane_and_a_closed_parallel_flat_height_set s fine sd B blow' reg ht off
  have mcv:Tendsto (fun i=>b (θ i)*(d i*F (q (θ i)))) (k:Filter ℕ) (𝓝 1):=tendsto_const_nhds.congr (fun i=>(mark (θ i)).symm)
  refine ⟨d,k,T,P,B,sd,fine,origin,blow',reg,ht,off,m,fc,?_⟩
  exact a_unit_radial_record_of_any_faster_rescaled_original_end_conjugate_forces_an_off_origin_singularity_or_a_second_parallel_true_plane s fine sd B blow' reg ht off fc ck Y R law n F eq ((fast.comp (inc.comp more).tendsto_atTop).mono_left fine) (fun i p=>innerBound (θ i) p) (q ∘ θ) ((conv.comp more.tendsto_atTop).mono_left fine) mcv
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_nonflat_leaf_of_any_unmarked_original_blowdown_forces_an_actual_secondary_blowdown_of_the_same_surface_with_a_nonzero_singularity_or_a_second_flat_plane
