import TwoAxisHelicoid.PaperOneFixedPositivePrimaryLeafInEveryFirstMergerHasCentralHotMarksAndOuterLogarithmicBandsOnExactlyTheSameHeightConnectedHorizontalSliceAtCommonShrinkingScales
import TwoAxisHelicoid.PaperEverySpatiallyConvergingOriginalMaterialSequenceAtARegularFirstMergerPointHasExactCurvatureConvergenceToThePrincipalCurvatureOfItsTrueIntrinsicLeaf
import TwoAxisHelicoid.PaperPhysicalApproximationUniformForCompactPlaneWindows
import TwoAxisHelicoid.PaperSameFilterDivergingDiagonal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem every_sequence_of_actual_marks_on_one_fixed_leaf_and_its_entire_expanding_compact_primary_support_windows_have_a_common_original_material_diagonal_at_any_chosen_positive_magnification_scales
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w:E3}(ws:w∈D.P){y:E3}(yr:y∈D.L\D.P)(x:ℕ→IntrinsicBlowdownLeaf D.atlas y)(T:ℕ→ℝ)(tp:∀j,0<T j):
    letI:=D.atlas.intrinsicLeafTopology yr
    letI:=D.atlas.intrinsicLeafChartedSpace yr
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
    let κ₁:=surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian D.atlas (x:=y))
    let e:=fun j:ℕ=>((j:ℝ)+1)⁻¹
    ∃k:ℕ→ℕ,Tendsto k (D.l:Filter ℕ) atTop ∧ ∃c v:ℕ→s.carrier,∀ᶠ i in (D.l:Filter ℕ),
      dist (X i (c i)) w<T (k i)*e (k i) ∧ (k i:ℝ)<T (k i)*κ i (c i) ∧
      dist (X i (v i)) (x (k i)).position<T (k i)*e (k i) ∧
      |T (k i)*κ i (v i)-T (k i)*κ₁ (x (k i))|<e (k i) ∧
      ∀z∈D.L,dist z w≤(k i:ℝ)+1 → ∃q:s.carrier,dist (X i q) z<T (k i)*e (k i):=by
  classical
  let _:=D.atlas.intrinsicLeafTopology yr
  let _:=D.atlas.intrinsicLeafChartedSpace yr
  intro X κ κ₁ e
  let jmark:=fun j i=>(D.atlas.patches (x j).position (D.atlas.leaf_subset_regular yr (x j).mem_leaf)).parameter i 0
  have positional(j:ℕ):Tendsto (fun i=>X i (jmark j i)) (D.l:Filter ℕ) (𝓝 (x j).position):=by
    let Q:=D.atlas.patches (x j).position (D.atlas.leaf_subset_regular yr (x j).mem_leaf)
    have h:=coordinateToEuclidean.continuous.continuousAt.tendsto.comp (Q.values.tendsto_at (mem_ball_self (by norm_num)))
    simpa only [X,jmark,Q,Function.comp_def,map_smul,Q.center] using h
  have curv(j:ℕ):Tendsto (fun i=>κ i (jmark j i)) (D.l:Filter ℕ) (𝓝 (κ₁ (x j))):=by
    let z:=(x j).position
    let zr:=D.atlas.leaf_subset_regular yr (x j).mem_leaf
    let _:=D.atlas.intrinsicLeafTopology zr
    let _:=D.atlas.intrinsicLeafChartedSpace zr
    let q:IntrinsicBlowdownLeaf D.atlas z:=⟨z,D.atlas.mem_leaf_self _⟩
    have same:surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian D.atlas) q=κ₁ (x j):=
      (primary_leaf_principal_curvature_is_the_canonical_spatial_patch_curvature_at_each_of_its_points D.atlas zr q).trans
        (primary_leaf_principal_curvature_is_the_canonical_spatial_patch_curvature_at_each_of_its_points D.atlas yr (x j)).symm
    exact same ▸ every_original_mark_sequence_converging_spatially_to_a_regular_primary_point_has_curvature_converging_to_the_actual_principal_curvature_of_its_intrinsic_leaf D zr (jmark j) (positional j)
  let witness:=fun j i (c:s.carrier)=>
    dist (X i c) w<T j*e j ∧ (j:ℝ)<T j*κ i c ∧ dist (X i (jmark j i)) (x j).position<T j*e j ∧
    |T j*κ i (jmark j i)-T j*κ₁ (x j)|<e j ∧
    ∀z∈D.L,dist z w≤(j:ℝ)+1 → ∃q:s.carrier,dist (X i q) z<T j*e j
  have each(j:ℕ):∀ᶠ i in (D.l:Filter ℕ),∃c,witness j i c:=by
    have ep:0<e j:=by dsimp only [e];positivity
    let r:=T j*e j
    have rp:0<r:=mul_pos (tp j) ep
    have marks:=D.finer (D.singular w ws _ (ball_mem_nhds w rp) (j/T j))
    have curvature:=Metric.tendsto_nhds.mp ((curv j).const_mul (T j)) (e j) ep
    have pos:=Metric.tendsto_nhds.mp (positional j) r rp
    let V:=closedBall w ((j:ℝ)+1)∩D.L
    have cv:IsCompact V:=(isCompact_closedBall _ _).inter_right D.lClosed
    have window:=compact_window_of_material_point_approximation X (fun _=>univ) cv (fun z zm b bp=>by
      filter_upwards [D.hits z zm.2 _ (ball_mem_nhds z bp)] with i hi
      obtain ⟨q,qv⟩:=hi
      exact ⟨q,mem_univ _,mem_ball.mp qv⟩) r rp
    filter_upwards [marks,curvature,pos,D.finer window] with i hit hot near all
    obtain ⟨c,close,heat⟩:=hit
    refine ⟨c,mem_ball.mp close,?_,near,?_,fun z zm zdis=>?_⟩
    · simpa only [mul_comm] using (div_lt_iff₀ (tp j)).mp heat
    · simpa only [Real.dist_eq] using hot
    · obtain ⟨q,_,qm⟩:=all z ⟨zdis,zm⟩
      exact ⟨q,qm⟩
  obtain ⟨k,kg,good⟩:=diverging_diagonal_of_eventually_each D.finer _ each
  let c:=fun i=>if h:∃q,witness (k i) i q then h.choose else core
  refine ⟨k,kg,c,fun i=>jmark (k i) i,?_⟩
  filter_upwards [good] with i h
  simpa only [c,dite_eq_left h] using h.choose_spec
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_sequence_of_actual_marks_on_one_fixed_leaf_and_its_entire_expanding_compact_primary_support_windows_have_a_common_original_material_diagonal_at_any_chosen_positive_magnification_scales
