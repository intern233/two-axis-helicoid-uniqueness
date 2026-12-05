import TwoAxisHelicoid.PaperAFirstMergerForcesATrueSecondaryBlowdownWithAnEntireRegularUnitOffsetFlatLeafAndAnExpandingCurvatureControlledNeighborhoodOfThatLeaf
import TwoAxisHelicoid.PaperAnEntireSignedUnitHeightPlaneWithUniformRelativeCurvatureWindowsHasAGloballyExpandingSingularityFreeRegion
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- The identity of the offset leaf and the uniform excluded region survive
arbitrary ordinary blowdown extraction of a coherent material barrier sequence. -/
theorem any_genuine_atlas_of_an_ordinary_shallow_original_barrier_sequence_contains_its_true_regular_offset_leaf_and_expanding_singularity_free_region
    (s:PaperSurface){d:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s d l S L)
    (fine:(l:Filter ℕ)≤atTop)(sh:Tendsto d atTop (𝓝 0))
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,d i • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>d i • s.position q) p)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,d i • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>d i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,d i • coordinateToEuclidean (s.position p)∈V)
    (off:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,d i • coordinateToEuclidean (s.position p)∉V)
    {m:E3}(unit:‖m‖=1){σ:ℝ}(sg:σ=1 ∨ σ= -1)(ψ:ℕ→ℂ→s.carrier)
    (anchor:∀i,d i • coordinateToEuclidean (s.position (ψ i 0))=σ • m)
    (bar:∀K>0,∀η>0,∀ᶠ i in atTop,
        let X:=fun p=>d i • coordinateToEuclidean (s.position p)
        let g:=fun z=>inner ℝ m (X (ψ i z))
        ContinuousOn (ψ i) (ball 0 K) ∧ (∀z∈ball (0:ℂ) K,AnalyticAt ℝ g z) ∧
        ∀z∈ball (0:ℂ) K,|g z-σ|<η ∧ X (ψ i z)=concentrationPlaneInclusion unit z+g z • m):
    IsFlatBlowdownPlane A m 0 ∧ IsFlatBlowdownPlane A m σ ∧
      (∀y:E3,inner ℝ y m=σ→y∈L\S) ∧ ∃δ>0,∀v∈S,δ*(1+‖v‖)≤|inner ℝ v m-σ|:=by
  let X:=coordinateToEuclidean ∘ s.position
  let p:=fun i=>ψ i 0
  have bp:=A.positive
  let x:=σ • m
  have eq(i:ℕ):d i • X (p i)=x:=anchor _
  have cv:Tendsto (fun i=>d i • X (p i)) atTop (𝓝 x):=tendsto_const_nhds.congr (fun i=>(eq i).symm)
  have level:inner ℝ x m=σ:=by simp [x,real_inner_smul_left,unit]
  have sn:σ≠0:=by rcases sg with h|h <;> rw [h] <;> norm_num
  have remove(y:E3)(hy:inner ℝ y m=σ):0<‖y‖:=norm_pos_iff.mpr (fun yz=>by subst y;exact sn (hy.symm.trans (inner_zero_left m)))
  obtain ⟨ε,ep,el,wins⟩:=one_sequence_of_actual_analytic_barriers_gives_uniform_relative_curvature_windows_everywhere_on_its_offset_plane s unit bp sh
    (ψ:=ψ) (σ:=σ) bar
  have window(y:E3)(lev:inner ℝ y m=σ)(r:ℝ)(rp:0<r)(small:12*r<‖y‖):
      Disjoint S (ball y (ε*r/4)) ∧ ∀ᶠ i in atTop,∀q:s.carrier,dist (d i • X q) y<ε*r/4→
        surfaceCurvatureScale (fun w=>d i • s.position w) q≤1/r:=by
    have bound:=wins y lev r rp small
    refine ⟨Set.disjoint_left.mpr ?_,bound⟩
    intro v vs near
    obtain ⟨i,⟨⟨q,hit,big⟩,all⟩⟩:=((blow v vs _ (isOpen_ball.mem_nhds near) (1/r)).and bound).exists
    exact big.not_ge (all q hit)
  have avoids(y:E3)(lev:inner ℝ y m=σ):y∉S:=by
    have live:=remove y lev
    have w:=window y lev (‖y‖/24) (by positivity) (by linarith)
    exact fun sy=>Set.disjoint_left.mp w.1 sy (mem_ball_self (by positivity))
  have xl:x∈L:=by
    by_contra miss
    obtain ⟨V,hv,avoid⟩:=off x miss
    obtain ⟨i,⟨yes,no⟩⟩:=((cv.eventually hv).and avoid).exists
    exact no _ yes
  have xr:x∈L\S:=⟨xl,avoids x level⟩
  obtain ⟨V,hv,C,bounded⟩:=reg x xr.2
  obtain ⟨χ,H,base,h0,an,ha,jets,df,values,ds⟩:=paper_regular_centered_limit_patch_along s l fine d A.positive p cv hv C bounded off
  let Q:ActualRegularLimitPatch s d l L x:=⟨χ,H,h0,an,ha,(fun z hz=>(jets z hz).1),(fun z hz=>(jets z hz).2.1),(fun z hz=>(jets z hz).2.2),df,values,ds⟩
  obtain ⟨t,tp,_,planePatch⟩:=Q.an_actual_patch_anchored_on_one_shallow_graph_has_an_affine_subdisk unit A.positive
    ψ (fine base) (by
      intro η hp
      filter_upwards [fine (bar 2 (by norm_num) η hp)] with i row
      exact row)
  have entire:=A.a_constant_height_subdisk_in_any_genuine_patch_pins_the_entire_leaf xr Q tp planePatch
  have empty:S∩{y:E3|inner ℝ y m=σ}=∅:=eq_empty_iff_forall_notMem.mpr fun y h=>avoids y h.2 h.1
  have actual:=an_entire_constant_height_leaf_with_a_countable_singular_slice_gives_a_genuine_flat_blowdown_plane s fine A blow reg hits off xr unit entire (empty ▸ countable_empty)
  obtain ⟨n,central,_⟩:=every_actual_blowdown_of_an_unmarked_original_surface_has_a_central_plane_and_a_closed_parallel_flat_height_set s fine sh A blow reg hits off
  have basePlane:IsFlatBlowdownPlane A m 0:=by
    rcases flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s d sh fine A blow reg hits off actual central with same|opposite
    · rw [same];exact central
    · rw [opposite];simpa only [neg_zero] using flat_plane_neg_normal A central
  exact ⟨basePlane,actual,fun y lev=>⟨actual.2.1 lev,avoids y lev⟩,ε/194,by positivity,
    relative_balls_free_of_singularities_at_all_points_of_a_unit_offset_plane_exclude_a_global_expanding_slab unit sg ep el (fun y lev r rp room=>(window y lev r rp room).1)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_genuine_atlas_of_an_ordinary_shallow_original_barrier_sequence_contains_its_true_regular_offset_leaf_and_expanding_singularity_free_region
