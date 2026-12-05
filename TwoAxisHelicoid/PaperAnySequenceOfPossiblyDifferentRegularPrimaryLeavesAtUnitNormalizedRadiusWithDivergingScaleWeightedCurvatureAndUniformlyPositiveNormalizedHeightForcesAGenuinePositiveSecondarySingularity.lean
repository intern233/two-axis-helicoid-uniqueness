import TwoAxisHelicoid.PaperEveryPositiveHeightHotMarkSequenceOfOnePrimaryLeafHasAGenuineCommonOriginalSecondaryZoomThroughItsTruePositiveHeightWithEitherAnActualSingularityOrAnOtherwiseNonplanarTrueCenteredLimitDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem near_a_true_central_singularity_diverging_distance_weighted_curvature_of_arbitrary_marked_primary_leaves_at_positive_relative_height_forces_a_genuine_secondary_singularity_on_the_positive_unit_sphere
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n w:E3}(ws:w∈D.P)(wh:inner ℝ w n=0)(x:ℕ→E3)(xr:∀j,x j∈D.L\D.P)
    (T:ℕ→ℝ)(tp:∀j,0<T j)(tz:Tendsto T atTop (𝓝 0))(norm:∀j,dist (x j) w=T j)
    {η:ℝ}(level:∀j,inner ℝ (x j) n∈Icc (η*T j) (1*T j))
    (heat:∀j:ℕ,(j:ℝ)<T j*chartCurvatureScale (D.atlas.patches _ (xr j)).position 0):
    ∃t:ℕ→ℝ,(∀i,0<t i) ∧ Tendsto t (D.l:Filter ℕ) (𝓝 0) ∧ ∃c v:ℕ→s.carrier,∃z:E3,
      let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
      let o:=fun i=>X i (c i)
      let Y:=fun i q=>(t i)⁻¹ • (X i q-o i)
      let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
      Tendsto o (D.l:Filter ℕ) (𝓝 w) ∧ Tendsto (fun i=>t i*κ i (c i)) (D.l:Filter ℕ) atTop ∧
      Tendsto (fun i=>Y i (v i)) (D.l:Filter ℕ) (𝓝 z) ∧ Tendsto (fun i=>t i*κ i (v i)) (D.l:Filter ℕ) atTop ∧
      ‖z‖=1 ∧ inner ℝ z n∈Icc η 1 ∧ z∈ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ):=by
  classical
  let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
  let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
  let e:=fun j:ℕ=>((j:ℝ)+1)⁻¹
  let mark:=fun j i=>(D.atlas.patches _ (xr j)).parameter i 0
  have atmark(j:ℕ):Tendsto (fun i=>X i (mark j i)) (D.l:Filter ℕ) (𝓝 (x j)):=by
    let Q:=D.atlas.patches _ (xr j)
    have h:=coordinateToEuclidean.continuous.continuousAt.tendsto.comp (Q.values.tendsto_at (mem_ball_self (by norm_num)))
    simpa only [mark,X,Q,Function.comp_def,map_smul,Q.center] using h
  have big(j:ℕ):∀ᶠ i in (D.l:Filter ℕ),(j:ℝ)<T j*κ i (mark j i):=by
    let _:=D.atlas.intrinsicLeafTopology (xr j)
    let _:=D.atlas.intrinsicLeafChartedSpace (xr j)
    let v:IntrinsicBlowdownLeaf D.atlas (x j):=⟨x j,D.atlas.mem_leaf_self _⟩
    have cv:=every_original_mark_sequence_converging_spatially_to_a_regular_primary_point_has_curvature_converging_to_the_actual_principal_curvature_of_its_intrinsic_leaf D (xr j) (mark j) (atmark j)
    have same:=primary_leaf_principal_curvature_is_the_canonical_spatial_patch_curvature_at_each_of_its_points D.atlas (xr j) v
    exact (cv.const_mul (T j)).eventually_const_lt (same ▸ heat j)
  let W:=fun j i (c:s.carrier)=>dist (X i c) w<T j*e j ∧ (j:ℝ)<T j*κ i c ∧ dist (X i (mark j i)) (x j)<T j*e j ∧ (j:ℝ)<T j*κ i (mark j i)
  have each(j:ℕ):∀ᶠ i in (D.l:Filter ℕ),∃c,W j i c:=by
    have rp:0<T j*e j:=mul_pos (tp j) (by dsimp only [e];positivity)
    filter_upwards [D.finer (D.singular w ws _ (ball_mem_nhds w rp) (j/T j)),Metric.tendsto_nhds.mp (atmark j) _ rp,big j] with i hit near lower
    obtain ⟨c,close,hot⟩:=hit
    exact ⟨c,mem_ball.mp close,by simpa only [mul_comm] using (div_lt_iff₀ (tp j)).mp hot,near,lower⟩
  obtain ⟨k,kg,good⟩:=diverging_diagonal_of_eventually_each D.finer _ each
  let t:=fun i=>T (k i)
  let c:=fun i=>if h:∃q,W (k i) i q then h.choose else core
  let v:=fun i=>mark (k i) i
  let o:=fun i=>X i (c i)
  have law:∀ᶠ i in (D.l:Filter ℕ),W (k i) i (c i):=good.mono (fun i h=>by simpa only [c,dite_eq_left h] using h.choose_spec)
  have tt:Tendsto t (D.l:Filter ℕ) (𝓝 0):=tz.comp kg
  have et:Tendsto (fun i=>e (k i)) (D.l:Filter ℕ) (𝓝 0):=by simpa only [e,Function.comp_def,one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp kg
  have ow:Tendsto o (D.l:Filter ℕ) (𝓝 w):=by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _=>dist_nonneg)) (law.mono fun _ h=>h.1.le)
    simpa only [mul_zero] using tt.mul et
  have diverge (b:ℕ→ℝ)(bb:∀ᶠ i in (D.l:Filter ℕ),(k i:ℝ)<b i):Tendsto b (D.l:Filter ℕ) atTop:=by
    apply Filter.tendsto_atTop.mpr
    intro R
    obtain ⟨N,hN⟩:=exists_nat_gt R
    filter_upwards [kg.eventually_ge_atTop N,bb] with i ge hi
    exact ((hN.trans_le (Nat.cast_le.mpr ge)).trans hi).le
  have cc:=diverge (fun i=>t i*κ i (c i)) (law.mono fun _ h=>h.2.1)
  have vv:=diverge (fun i=>t i*κ i (v i)) (law.mono fun _ h=>h.2.2.2)
  obtain ⟨z,_,zh,primary,actual⟩:=on_one_ultrafilter_resampling_both_the_core_and_a_primary_mark_with_vanishing_scale_relative_errors_preserves_its_true_normalized_position_and_positive_height_window D.l (fun i=>tp (k i)) et wh (fun i=>by simpa only [one_mul] using (norm (k i)).le : ∀i,dist (x (k i)) w≤1*t i) (fun i=>level (k i)) (law.mono fun _ h=>h.1.le) (law.mono fun _ h=>h.2.2.1.le)
  have unit:‖z‖=1:=by
    apply tendsto_nhds_unique primary.norm
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [] with i
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (tp (k i))).le,←dist_eq_norm,norm,inv_mul_cancel₀ (tp (k i)).ne']
  refine ⟨t,fun i=>tp _,tt,c,v,z,ow,cc,actual,vv,unit,zh,?_⟩
  intro r rp B
  filter_upwards [Metric.tendsto_nhds.mp actual r rp,vv.eventually_gt_atTop B] with i near hot
  exact ⟨v i,near,hot⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.near_a_true_central_singularity_diverging_distance_weighted_curvature_of_arbitrary_marked_primary_leaves_at_positive_relative_height_forces_a_genuine_secondary_singularity_on_the_positive_unit_sphere
