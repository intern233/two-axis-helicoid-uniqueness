import TwoAxisHelicoid.PaperOnEveryCompactPolarRectangleAtOneGenuineSingularColumnTheEntireOpenGapBetweenSuccessiveActualSpiralTurnsConsistsOfExactlyTheColumnRankManyOrderedContinuousOriginalMaterialGraphs
import TwoAxisHelicoid.PaperTheEntirePuncturedRegularAnnulusAboutEverySpecifiedGenuineNonzeroFlatLevelSingularityHasOneUniqueSignedOddMaterialMonodromyIndependentOfAllRadiiRaysThinnessesScalesAndLowStartingSheets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace unitInterval
theorem a_genuine_nonzero_column_has_one_unique_signed_odd_return_rank_and_every_compact_polar_rectangle_in_its_punctured_annulus_contains_an_arbitrarily_thin_original_spiral_with_exactly_that_many_exhaustive_ordered_material_sheets_in_its_whole_turn_gap
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(shr:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (sing:∀z∈S,∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      K<surfaceCurvatureScale (fun w=>a i • s.position w) p)
    (regular:∀z∉S,∃V∈𝓝 z,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun w=>a i • s.position w) p≤B)
    (hits:∀z∈L,∀V∈𝓝 z,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (miss:∀z∉L,∃V∈𝓝 z,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {z m:E3}{c:ℝ}(nz:z≠0)(zs:z∈S)(level:inner ℝ z m=c)(flat:IsFlatBlowdownPlane A m c):
    ∃(R:ℝ)(e:ℝ)(j:ℕ),0<R ∧ (e=1 ∨ e= -1) ∧ Odd j ∧
      (∀r∈Ioc (0:ℝ) R,HasBasedMaterialMonodromyAtRealRay s N a l z flat.1 r e j ∧
        ∀e':ℝ,∀j':ℕ,(e'=1 ∨ e'= -1) → HasBasedMaterialMonodromyAtRealRay s N a l z flat.1 r e' j' → e'=e ∧ j'=j) ∧
      ∀lo hi:ℝ,0<lo → lo≤hi → hi≤R → ∀B:ℝ,0≤B → ∀ε>0,
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let H:=fun i (p:s.carrier)=>inner ℝ (X i p) m
    let P:=concentrationPlaneProjection flat.1
    let J:=concentrationPlaneInclusion flat.1
    let y:=fun x:ℝ×ℝ=>P z+x.1 • orientationRay (x.2:OrientationCircle)
    let K:=Icc lo hi ×ˢ Icc 0 B
    let D:=Icc lo hi ×ˢ Icc 0 (B+1)
    ∀ᶠ i in (l:Filter ℕ),∃G:ℝ×ℝ→s.carrier,∃g:Fin j→C(K,s.carrier),
      IsEmbedding (fun x:D=>G x.val) ∧
      (∀x∈D,P (X i (G x))=y x ∧ |H i (G x)-c|<ε ∧ inner ℝ m (N (coordinateToEuclidean (s.position (G x))))≠0) ∧
      (∀t k,P (X i (g t k))=y k.val ∧ inner ℝ m (N (coordinateToEuclidean (s.position (g t k))))≠0) ∧
      ∀k:K,let u:=H i (G k.val)
        let v:=H i (G (k.val.1,k.val.2+1))
        ((e=1 ∧ u<v) ∨ (e= -1 ∧ v<u)) ∧ StrictMono (fun t=>H i (g t k)) ∧
        range (fun t=>H i (g t k))={h:ℝ|h∈Ioo (min u v) (max u v) ∧ J (y k.val)+h • m∈range (X i)}:=by
  obtain ⟨R,e,j,rp,sg,odd,turn⟩:=each_actual_nonzero_flat_level_curvature_singularity_has_a_single_unique_orientation_and_odd_complete_material_return_rank_on_its_whole_punctured_true_annulus_for_all_radii_rays_and_arbitrarily_low_original_seeds s normal finer shr A sing regular hits miss nz zs level flat
  have zn:=norm_pos_iff.mpr nz
  let radius:=min R (‖z‖/2)
  have rad:0<radius:=lt_min rp (half_pos zn)
  have small:radius<‖z‖:=(min_le_right _ _).trans_lt (half_lt_self zn)
  have based(r:ℝ)(hr:r∈Ioc (0:ℝ) radius):HasBasedMaterialMonodromyAtRealRay s N a l z flat.1 r e j:=
    the_uniform_positive_low_seed_turns_on_every_ray_of_one_true_radius_supply_the_single_based_material_monodromy_datum_on_its_real_ray s N a l z flat.1 c r e j (turn r ⟨hr.1,hr.2.trans (min_le_left _ _)⟩).2
  refine ⟨radius,e,j,rad,sg,odd,fun r hr=>⟨based r hr,(turn r ⟨hr.1,hr.2.trans (min_le_left _ _)⟩).1⟩,?_⟩
  intro lo hi lp lh hR B b₀ ε ep
  have jp:0<j:=by obtain ⟨k,eq⟩:=odd;omega
  exact every_compact_polar_rectangle_in_the_punctured_annulus_of_a_genuine_column_has_a_thin_material_spiral_whose_consecutive_turns_enclose_exactly_the_column_rank_many_globally_ordered_actual_material_graphs_exhausting_every_fiber s normal finer shr A sing regular hits miss nz zs level flat lp lh (hR.trans_lt small) sg jp (based lo ⟨lp,lh.trans hR⟩) B b₀ ep
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_genuine_nonzero_column_has_one_unique_signed_odd_return_rank_and_every_compact_polar_rectangle_in_its_punctured_annulus_contains_an_arbitrarily_thin_original_spiral_with_exactly_that_many_exhaustive_ordered_material_sheets_in_its_whole_turn_gap
