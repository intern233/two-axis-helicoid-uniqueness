import TwoAxisHelicoid.PaperTheTwoInfiniteTurnDirectionsOfEveryBoundedNonflatSingleLeafLocateBothTrueBoundaryPlanesOfItsFullHeightGap
import TwoAxisHelicoid.PaperEveryAffineBoundaryFaceApproachedByAStrictlyTurningSingleLeafInAnActualBlowdownContainsAGenuineSingularity
import TwoAxisHelicoid.PaperTrueSingleLeafSlicesEscapingArbitrarySingularHeights

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Every bounded-height leaf through a nonflat height of any original
blowdown lies in a maximal interval with no genuine flat height. Each of
its two endpoint planes contains a genuine curvature singularity. -/
theorem both_boundary_planes_of_every_bounded_height_nonflat_leaf_of_an_arbitrary_unmarked_original_blowdown_contain_genuine_curvature_singularities
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V):
    ∃n:E3,IsFlatBlowdownPlane A n 0 ∧ ∀y∈L \ S,¬IsFlatBlowdownPlane A n (inner ℝ y n) →
      (∃H:ℝ,∀z∈A.leaf y,|inner ℝ z n|≤H) →
      ∃u∈S,∃v∈S,IsFlatBlowdownPlane A n (inner ℝ u n) ∧ IsFlatBlowdownPlane A n (inner ℝ v n) ∧
        (∀z∈A.leaf y,inner ℝ u n< inner ℝ z n ∧ inner ℝ z n< inner ℝ v n) ∧
        ∀c∈Ioo (inner ℝ u n) (inner ℝ v n),¬IsFlatBlowdownPlane A n c := by
  obtain ⟨N,nc,unit,orth⟩:=punctured_minimal_immersion_continuous_unit_normal s.topologicalType s.smooth s.immersion s.minimal
  obtain ⟨n,P,flat,pn,split,sheets⟩:=every_bounded_height_single_leaf_of_an_arbitrary_original_blowdown_has_an_entire_outward_logarithmic_half_plane_through_every_far_seed
    s finer sh A blow regular hits outside N nc unit orth
  refine ⟨n,flat,?_⟩
  intro y yr gap bounded
  obtain ⟨H',hbound⟩:=bounded
  let H:=max H' 1
  have hp:0<H:=zero_lt_one.trans_le (le_max_right _ _)
  have band(z:E3)(hz:z∈A.leaf y):|inner ℝ z n|≤H:=(hbound _ hz).trans (le_max_left _ _)
  obtain ⟨single,_,_⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image
    s finer sh A blow regular hits outside N nc unit orth flat yr gap
  obtain ⟨R,_,lift⟩:=sheets H hp
  obtain ⟨T,_,caps⟩:=the_two_ends_of_the_actual_exterior_logarithmic_sheet_locate_both_genuine_boundary_planes_of_its_full_flat_height_gap
    s finer sh A blow regular hits outside N nc unit orth flat P pn split hp
  obtain ⟨F,_,strong⟩:=every_bounded_leaf_at_a_nonflat_height_of_an_actual_original_blowdown_has_only_strict_full_turn_order_on_its_exterior_logarithmic_sheets
    s finer sh A blow regular hits outside N nc unit orth flat P pn split hp
  have planes(w:E3)(dw:HasDoubleNormalSheets s N a l S L w):A.leaf w={z:E3|inner ℝ z n=inner ℝ w n}\S:=by
    have fw:=a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_regular_double_sheet
      s finer sh A blow regular hits outside nc unit orth flat dw
    have cnt:=flat_plane_singular_countable paper_unconditional_one_sided_disk_estimate s a sh finer A blow regular hits outside fw
    exact raw_single_flat_leaf_fills_plane_of_preconnected finer A regular hits outside dw.1 fw.1
      (fw.2.2.2 w dw.1 rfl) (isPathConnected_plane_sdiff_of_countable_slice fw.1 cnt).isConnected.isPreconnected
  have none(v:E3)(sv:v∈S):inner ℝ v n≠ inner ℝ y n:=by
    intro eq
    apply gap
    by_cases vz:v=0
    · rw [vz,inner_zero_left] at eq
      exact eq ▸ flat
    exact eq ▸ a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity
      s finer sh A blow regular hits outside A.closedL flat v sv vz
  let _ := (A.removableLeafChartCore finer regular yr).toTopologicalSpace
  let p:RemovableLeafPoint (A.leaf y) S:=⟨y,Or.inl (A.mem_leaf_self _)⟩
  let D:=max R (max T F)
  let B:=max ‖y‖ (D+H+1)
  obtain ⟨q,member,qn⟩:=A.single_filled_slice_missing_singularities_reaches_every_exterior_sphere finer regular hits outside yr N nc unit orth single sh n planes p none B (le_max_left _ _)
  have qt:inner ℝ q.position n=inner ℝ y n:=connectedComponentIn_subset {z:RemovableLeafPoint (A.leaf y) S|inner ℝ z.position n=inner ℝ p.position n} p member
  have qy:q.position∈A.leaf y:=q.lies.resolve_right (fun bad=>none _ bad.1 qt)
  have far:D<‖P q.position‖:=by
    have sp:=split q.position
    rw [qn] at sp
    have low:D+H+1≤B:=le_max_right _ _
    linarith [band _ qy]
  have eq:A.leaf q.position=A.leaf y:=by
    rcases A.leaf_eq_or_disjoint q.position y with ok|no
    · exact ok
    · exact False.elim (disjoint_left.mp no (A.mem_leaf_self _) qy)
  have qr:=A.leaf_subset_regular yr qy
  have qb(z:E3)(hz:z∈A.leaf q.position):|inner ℝ z n|≤H:=band z (eq ▸ hz)
  have qs(z:E3)(hz:z∈A.leaf q.position):¬HasDoubleNormalSheets s N a l S L z:=single z (eq ▸ hz)
  obtain ⟨G,g0,go⟩:=lift _ qr ((le_max_left _ _).trans_lt far) qb qs
  have qgap:¬IsFlatBlowdownPlane A n (inner ℝ q.position n):=qt ▸ gap
  obtain ⟨u,uc,v,vc,pu,pv,fu,fv,inside,between⟩:=caps _ qr (((le_max_left T F).trans (le_max_right R _)).trans_lt far) qgap qb
    G g0 (fun z=>(go z).1) (fun z=>(go z).2)
  have ord:=strong _ qr (((le_max_right T F).trans (le_max_right R _)).trans_lt far) qgap qb G (fun z=>(go z).1) (fun z=>(go z).2)
  have turn(z):G (exteriorLogarithmicPositiveTurn z)≠G z:=by
    intro same
    rcases ord with plus|minus
    · exact (plus z).ne (congrArg (fun x:E3=>inner ℝ x n) same.symm)
    · exact (minus z).ne (congrArg (fun x:E3=>inner ℝ x n) same)
  obtain ⟨a₀,sa,ha,_⟩:=every_finite_plane_face_approached_by_a_turning_one_sided_actual_leaf_contains_a_genuine_singularity_of_that_atlas
    s finer A regular hits outside N nc unit orth qr flat.1 P split (inner ℝ u n) (fun z hz=>(inside z hz).1)
    qs G (fun z=>(go z).1) (fun z=>(go z).2) turn uc rfl
  have minus:∀z:E3,‖z‖≤‖P z‖+|inner ℝ z (-n)|:=fun z=>by simpa only [inner_neg_right,abs_neg] using split z
  obtain ⟨b₀,sb,hb',_⟩:=every_finite_plane_face_approached_by_a_turning_one_sided_actual_leaf_contains_a_genuine_singularity_of_that_atlas
    s finer A regular hits outside N nc unit orth qr ((norm_neg n).trans flat.1) P minus (-inner ℝ v n)
    (fun z hz=>by rw [inner_neg_right];exact neg_lt_neg (inside z hz).2)
    qs G (fun z=>(go z).1) (fun z=>(go z).2) turn vc (inner_neg_right _ _)
  have hb:inner ℝ b₀ n=inner ℝ v n:=by simpa only [inner_neg_right,neg_inj] using hb'
  rw [eq] at inside
  refine ⟨a₀,sa,b₀,sb,?_,?_,?_,?_⟩
  · rwa [ha]
  · rwa [hb]
  · simpa only [ha,hb] using inside
  · simpa only [ha,hb] using between
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.both_boundary_planes_of_every_bounded_height_nonflat_leaf_of_an_arbitrary_unmarked_original_blowdown_contain_genuine_curvature_singularities
