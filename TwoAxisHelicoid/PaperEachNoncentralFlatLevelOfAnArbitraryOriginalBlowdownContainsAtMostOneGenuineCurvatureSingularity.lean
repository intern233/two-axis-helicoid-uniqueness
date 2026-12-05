import TwoAxisHelicoid.PaperTwoDistinctNonzeroOriginalCurvatureSingularitiesCannotCapBothArmsOfAFlatDoubleLeafInsideOneRegularSlicedEllipsoid
import TwoAxisHelicoid.PaperEveryRegularPointOfAnArbitraryFlatLeafHasAUniformOriginalNeighborhoodOfLocallyInvertibleScaledProjections
import TwoAxisHelicoid.PaperEveryRegularFlatChordBetweenTwoPointsHasActualOppositeHalfplaneArmsFromItsMidpoint
import TwoAxisHelicoid.PaperAnySegmentMissingTheOriginFitsInAPhysicalEllipsoidWithAnArbitrarilySmallTransverseMiddleSlice
import TwoAxisHelicoid.PaperEveryCountableClosedSingularChordHasTwoMarkedOriginalPointsWithACompletelyRegularOpenSubsegment
import TwoAxisHelicoid.PaperOneAffineFlatLevelDeterminesEveryNonzeroSingularAndRegularDoubleLevel
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

private theorem height_on_flat_chord {u v m:E3}{c:ℝ}(hc:inner ℝ u m=c)(hd:inner ℝ v m=c)
    {w:E3}(hw:w∈segment ℝ u v):inner ℝ w m=c := by
  obtain ⟨a,b,_,_,ab,rfl⟩:=hw
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,hc,hd,←add_mul,ab,one_mul]

/-- At any actual flat level of any raw original blowdown, the segment
between two distinct curvature-concentration points must contain the
collapsed core. In particular each noncentral level has at most one
singularity. The original surface has no straight-line hypotheses. -/
theorem distinct_singularities_in_one_genuine_flat_level_of_any_original_surface_have_the_origin_on_the_segment_between_them
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {m:E3}{c:ℝ}(flat:IsFlatBlowdownPlane A m c){u v:E3}(su:u∈S)(sv:v∈S)
    (uh:inner ℝ u m=c)(vh:inner ℝ v m=c)(different:u≠v): (0:E3)∈segment ℝ u v := by
  by_contra miss
  have count: (S∩segment ℝ u v).Countable := by
    apply (flat_plane_singular_countable paper_unconditional_one_sided_disk_estimate s a sh finer A blow regular hits outside flat).mono
    intro x hx;exact ⟨hx.1,height_on_flat_chord uh vh hx.2⟩
  obtain ⟨b,hb,d,hd,bd,sub,clear⟩:=a_closed_singular_set_countable_on_one_chord_has_a_regular_open_subchord_between_two_of_its_points
    A.closedS different su sv count
  have bh:=height_on_flat_chord uh vh hb.2
  have dh:=height_on_flat_chord uh vh hd.2
  have bn:b≠0:=fun eq=>miss (eq ▸ hb.2)
  have dn:d≠0:=fun eq=>miss (eq ▸ hd.2)
  let y:=(1/2:ℝ) • (b+d)
  have mid:y∈openSegment ℝ b d:=⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by dsimp [y];rw [smul_add]⟩
  have yr:=clear y mid
  have yh:=height_on_flat_chord bh dh (openSegment_subset_segment ℝ b d mid)
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  obtain ⟨n,nu,all⟩:=raw_nonzero_singularities_share_complete_parallel_physical_planes nc unit orth a sh finer A blow regular
    hits outside ⟨b,hb.1,bn⟩
  obtain ⟨x,xr,_,dbl,leaf,clos⟩:=all b hb.1 bn
  have ff:=A.physical_full_plane_is_flat A.closedL xr nu leaf clos
  have par:=flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a sh finer A blow regular hits outside ff flat
  have yl:y∈A.leaf x:=by
    rw [leaf];refine ⟨?_,yr⟩
    change inner ℝ n y=inner ℝ n b
    have hm:inner ℝ m y=inner ℝ m b:=((real_inner_comm _ _).trans yh).trans ((real_inner_comm _ _).trans bh).symm
    rcases par with eq|eq
    · rw [eq];exact hm
    · rw [eq,inner_neg_left,inner_neg_left,hm]
  obtain ⟨U,uo,uy,map⟩:=at_each_regular_point_of_an_actual_flat_leaf_all_original_scaled_plane_projections_are_locally_invertible_in_a_fixed_neighborhood
    s normal finer A regular hits outside flat yh yr
  obtain ⟨e,normed,pm⟩:=a_nonconstant_flat_physical_chord_has_normalized_complex_projection bd flat.1 (bh.trans dh.symm)
  let P:=e.toContinuousLinearMap.comp (concentrationPlaneProjection flat.1)
  let f:=Complex.reCLM.comp P
  have cross:f (d-b)≠0:=by change (P (d-b)).re≠0;rw [normed];norm_num
  obtain ⟨T,o,R,_,margin,inEll,slice⟩:=a_physical_segment_missing_zero_has_an_off_origin_ellipsoid_with_arbitrarily_small_middle_section
    b d (fun h=>miss (sub h)) f cross U (uo.mem_nhds uy)
  obtain ⟨β,base,b0,b1,onSeg,onOpen,inj,sides⟩:=an_oriented_physical_chord_has_two_injective_projected_arms_in_its_opposite_open_halfplanes b d P normed
  apply two_nonzero_raw_singularities_cannot_cap_both_arms_of_a_flat_double_point_in_one_original_ellipsoid_with_a_transverse_middle_slice
    s normal finer sh A blow regular hits outside flat yh (dbl y yl) T o margin P pm β base (fun k t=>inEll (onSeg k t))
    (fun k t ht=>⟨height_on_flat_chord bh dh (onSeg k t),clear _ (onOpen k t ht)⟩)
    (by intro k;cases k;exact b0 ▸ ⟨hb.1,bn⟩;exact b1 ▸ ⟨hd.1,dn⟩) inj sides
  filter_upwards [map] with i controlled
  apply (controlled e).mono
  rintro q ⟨inside,atMid⟩
  exact slice _ atMid inside
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.distinct_singularities_in_one_genuine_flat_level_of_any_original_surface_have_the_origin_on_the_segment_between_them
