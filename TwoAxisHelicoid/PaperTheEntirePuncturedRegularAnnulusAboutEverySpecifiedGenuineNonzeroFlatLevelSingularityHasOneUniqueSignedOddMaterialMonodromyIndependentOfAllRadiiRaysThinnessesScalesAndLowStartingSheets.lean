import TwoAxisHelicoid.PaperAnyTwoSmallRadiiAtOneGenuineNonzeroSingularityOfAnUnmarkedOriginalFlatLevelHaveExactlyTheSameSignedFullTrueNormalMonodromyOnAllTheirLowSheets
import TwoAxisHelicoid.PaperTheCommonPositiveOneTurnMonodromyOfAllLowOriginalSheetsAtEverySmallRadiusOfAGenuineNonzeroSingularityHasOddOpenRankAndHenceEvenSheetDisplacement
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval
theorem each_actual_nonzero_flat_level_curvature_singularity_has_a_single_unique_orientation_and_odd_complete_material_return_rank_on_its_whole_punctured_true_annulus_for_all_radii_rays_and_arbitrarily_low_original_seeds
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
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let P:=concentrationPlaneProjection flat.1
    let J:=concentrationPlaneInclusion flat.1
    let π:=fun x:E3=>x-inner ℝ x m • m
    let E:=fun i (p q:s.carrier)=>{h:ℝ|h∈Ioo (inner ℝ (X i p) m) (inner ℝ (X i q) m) ∧ π (X i p)+h • m∈range (X i)}
    ∃(rMax:ℝ)(e:ℝ)(j:ℕ),0<rMax ∧ (e=1 ∨ e= -1) ∧ Odd j ∧ ∀r∈Ioc (0:ℝ) rMax,
      (∀e':ℝ,∀j':ℕ,(e'=1 ∨ e'= -1) → HasBasedMaterialMonodromyAtRealRay s N a l z flat.1 r e' j' → e'=e ∧ j'=j) ∧
      ∀β:ℝ,∀ε>0,∃h>0,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,∀v:ℝ,|v|<h →
        X i p=z+J (r • orientationRay (β:OrientationCircle))+v • m →
        ∃b:C(unitInterval,s.carrier),b 0=p ∧ (∀t:unitInterval,
          P (X i (b t))=P z+r • orientationRay ((β+e*t.val:ℝ):OrientationCircle) ∧
          |inner ℝ (X i (b t)) m-c|<ε ∧ 1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position (b t))))|) ∧
          inner ℝ (X i p) m < inner ℝ (X i (b 1)) m ∧ (E i p (b 1)).Finite ∧ Nat.card (E i p (b 1))=j ∧
          (∀u t:unitInterval,dist (X i (b u)) (X i (b t))≤(8*Real.pi*r)*dist u t) ∧
          eVariationOn (fun t=>X i (b t)) univ≤ENNReal.ofReal (8*Real.pi*r):=by
  intro X P J π E
  obtain ⟨R,M,rp,_,base⟩:=the_common_arbitrarily_thin_uniform_material_one_turn_from_every_seed_and_ray_at_each_small_radius_has_an_odd_complete_open_fiber_rank_and_an_even_consecutive_sheet_displacement s normal finer shr A sing regular hits miss nz zs level flat
  let R':=min R (‖z‖/2)
  have zn:=norm_pos_iff.mpr nz
  have pos:0<R':=lt_min rp (half_pos zn)
  have away:R'<‖z‖:=(min_le_right _ _).trans_lt (half_lt_self zn)
  obtain ⟨e,j,sg,_,odd,atR⟩:=base R' ⟨pos,min_le_left _ _⟩
  have owner:HasBasedMaterialMonodromyAtRealRay s N a l z flat.1 R' e j:=the_uniform_positive_low_seed_turns_on_every_ray_of_one_true_radius_supply_the_single_based_material_monodromy_datum_on_its_real_ray s N a l z flat.1 c R' e j atR
  refine ⟨R',e,j,pos,sg,odd,?_⟩
  intro r rr
  have unique(e':ℝ)(j':ℕ)(other:e'=1 ∨ e'= -1)(data:HasBasedMaterialMonodromyAtRealRay s N a l z flat.1 r e' j'):e'=e ∧ j'=j:=
    any_two_based_low_seed_monodromy_data_on_circles_about_one_genuine_nonzero_flat_level_singularity_inside_its_regular_punctured_annulus_have_equal_orientation_and_equal_entire_rank s normal finer shr A sing regular hits miss nz zs level flat rr.1 rr.2 away other sg data owner
  refine ⟨unique,?_⟩
  obtain ⟨e',j',sign,_,_,all⟩:=base r ⟨rr.1,rr.2.trans (min_le_left _ _)⟩
  obtain ⟨rfl,rfl⟩:=unique e' j' sign (the_uniform_positive_low_seed_turns_on_every_ray_of_one_true_radius_supply_the_single_based_material_monodromy_datum_on_its_real_ray s N a l z flat.1 c r e' j' all)
  exact all
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_actual_nonzero_flat_level_curvature_singularity_has_a_single_unique_orientation_and_odd_complete_material_return_rank_on_its_whole_punctured_true_annulus_for_all_radii_rays_and_arbitrarily_low_original_seeds
