import TwoAxisHelicoid.PaperEveryCompactFamilyOfPathsInARegularFlatBlowdownPlaneHasJointlyContinuousGenuineMaterialLiftsFromAllItsSmallInitialSections
import TwoAxisHelicoid.PaperEveryRegularPointOfAnActualArbitrarilyOrientedFlatBlowdownPlaneHasOriginalMaterialOnItsExactNormalFiberAtArbitrarilySmallHeights
import TwoAxisHelicoid.PaperFirstMergerBlowdownCarriesTrueNormalizedMarks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Jointly lift the radial segments starting on one exact normal fiber of a
regular affine disk. The entire material section is transverse and uniformly low. -/
theorem each_regular_flat_disk_of_any_raw_atlas_has_an_actual_original_transverse_section_with_uniform_height_error
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(fine:(l:Filter ℕ)≤atTop)
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (off:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}{c:ℝ}(flat:IsFlatBlowdownPlane A m c)
    {B:ℝ}(bp:0<B)(reg:∀z:ℂ,‖z‖≤B→c • m+concentrationPlaneInclusion flat.1 z∉S){ε:ℝ}(ep:0<ε):
    let X:=coordinateToEuclidean ∘ s.position
    let Y:=fun i (q:s.carrier)=>a i • X q
    let P:=concentrationPlaneProjection flat.1
    let W:=closedBall (0:ℂ) B
    ∀ᶠ i in (l:Filter ℕ),∃F:C(W,s.carrier),∀z:W,
      P (Y i (F z))=z.val ∧ inner ℝ m (N (X (F z)))≠0 ∧ |inner ℝ (Y i (F z)) m-c|<ε := by
  intro X Y P W
  let J:=concentrationPlaneInclusion flat.1
  let _:CompactSpace W:=isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let β:C(unitInterval×W,E3):=⟨fun p=>c • m+J ((p.1:ℝ) • (p.2:ℂ)),continuous_const.add (J.continuous.comp ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)))⟩
  have orth(z:ℂ):inner ℝ (J z) m=0:=(normalReferencePlane_mem _ _).mp (normalReferencePlaneCoordinates flat.1 z).property
  have level(z:ℂ):inner ℝ (c • m+J z) m=c:=by rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,flat.1,one_pow,mul_one,orth,add_zero]
  have plane(t:unitInterval)(z:W):inner ℝ (β (t,z)) m=c ∧ β (t,z)∉S:=by
    refine ⟨level _,reg _ ?_⟩
    rw [norm_smul,Real.norm_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans (mem_closedBall_zero_iff.mp z.property)
  obtain ⟨d,dp,lift⟩:=a_compact_family_of_paths_in_a_regular_flat_blowdown_plane_lifts_jointly_from_every_continuous_family_of_sufficiently_low_original_seeds s normal fine A regular hits off flat β plane ε ep
  have foot:inner ℝ (c • m) m=c:=by simpa only [map_zero,add_zero] using level 0
  have good:c • m∉S:=by simpa only [map_zero,add_zero] using reg 0 (by simpa only [norm_zero] using bp.le)
  have exactFiber:=every_regular_point_of_a_true_flat_level_has_actual_material_in_its_exact_normal_fiber_at_arbitrarily_small_heights s normal fine A regular hits off flat foot good d dp
  filter_upwards [lift,exactFiber] with i make ⟨p,b,small,seed⟩
  obtain ⟨G,_,data⟩:=make (ContinuousMap.const W p) (fun _=>b) (fun z=>⟨small,by simpa [β] using seed⟩)
  let F:C(W,s.carrier):=⟨fun z=>G (1,z),G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨F,?_⟩
  intro z
  obtain ⟨tr,k,kp,hit⟩:=data 1 z
  have eq:Y i (F z)=c • m+J (z:ℂ)+k • m:=by simpa [β,F,Y,X] using hit
  refine ⟨?_,tr,?_⟩
  · rw [eq,map_add,map_add,map_smul,map_smul,(concentrationPlaneProjection_properties flat.1).2.1,(concentrationPlaneProjection_properties flat.1).1,smul_zero,smul_zero,zero_add,add_zero]
  · rw [eq,inner_add_left,level,real_inner_smul_left,real_inner_self_eq_norm_sq,flat.1,one_pow,mul_one,add_sub_cancel_left]
    exact kp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_regular_flat_disk_of_any_raw_atlas_has_an_actual_original_transverse_section_with_uniform_height_error
