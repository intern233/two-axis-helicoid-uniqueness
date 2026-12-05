import TwoAxisHelicoid.PaperAtEveryFirstMergerItsTrueCentralUnitSingularityHasOneFixedSpatialBallWithUniformAllMaterialCurvatureBoundsOnEveryCompactPositiveHeightSubslab
import TwoAxisHelicoid.PaperAOneSidedCompactMaterialWindowHasAnInteriorHeightMinusReciprocalCurvatureMaximizerWithExplicitLocalizationAndComparisonAgainstEveryPositiveCurvatureCompetitor
import TwoAxisHelicoid.PaperSameFilterDivergingDiagonal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Using closed curvature superlevels makes the comparison genuinely
spatial: any material point of at least the center curvature is a
competitor, regardless of connected component or intrinsic distance. -/
theorem actual_curvature_superlevels_at_the_boundary_of_a_regular_height_gap_have_extrinsic_variational_maximizers_with_a_collapsing_full_spatial_error
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){w n:E3}
    (ws:w∈D.P)(wh:inner ℝ w n=0)(unit:‖n‖=1){r A:ℝ}(rp:0<r)(Ap:0<A):
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let h:=fun i (q:s.carrier)=>inner ℝ (X i q) n
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    (∀b>0,∃B>0,∀ᶠ i in atTop,∀q:s.carrier,X i q∈closedBall w r→b≤h i q→κ i q≤B)→
    ∃(z:ℕ→s.carrier)(ε T:ℕ→ℝ),Tendsto (fun i=>X i (z i)) atTop (𝓝 w) ∧
      Tendsto (fun i=>κ i (z i)) atTop atTop ∧ Tendsto ε atTop (𝓝 0) ∧ Tendsto T atTop atTop ∧
      ∀ᶠ i in atTop,0<ε i ∧ 0<T i ∧ T i≤κ i (z i) ∧ ∀q:s.carrier,X i q∈closedBall w r→T i≤κ i q→
        h i q-h i (z i)≤A/κ i q-A/κ i (z i)+ε i*dist (X i (z i)) (X i q) := by
  classical
  intro X h κ regular
  let M:=fun k:ℕ=>(k:ℝ)+1
  have mp(k:ℕ):0<M k:=by dsimp only [M];positivity
  let P:=fun (k i:ℕ)(x:s.carrier×ℝ)=>dist (X i x.1) w≤2/(M k) ∧ M k≤x.2 ∧ x.2≤κ i x.1 ∧
    ∀q:s.carrier,X i q∈closedBall w r→x.2≤κ i q→
      h i q-h i x.1≤A/κ i q-A/κ i x.1+(M k)⁻¹*dist (X i x.1) (X i q)
  have each(k:ℕ):∀ᶠ i in atTop,∃z,P k i z:=by
    let e:=(M k)⁻¹
    have ep:0<e:=inv_pos.mpr (mp k)
    let b:=e^2/4
    have bp:0<b:=div_pos (sq_pos_of_pos ep) (by norm_num)
    obtain ⟨B,_,bounds⟩:=regular b bp
    let T:=max (B+1) (M k)
    have posT:0<T:=(mp k).trans_le (le_max_right _ _)
    let δ:=min r (min b e)
    have dp:0<δ:=lt_min rp (lt_min bp ep)
    have seed:=D.singular w ws (ball w δ) (Metric.ball_mem_nhds _ dp) (max T (A/b))
    filter_upwards [bounds,seed] with i cap ⟨p,pw,hot⟩
    change X i p∈ball w δ at pw
    change max T (A/b)<κ i p at hot
    have posK:0<κ i p:=posT.trans ((le_max_left _ _).trans_lt hot)
    have localD:dist (X i p) w<δ:=mem_ball.mp pw
    let V:=X i ⁻¹' closedBall w r ∩ {q:s.carrier| T≤κ i q}
    have pp:p∈V:=⟨mem_closedBall.mpr (localD.le.trans (min_le_left _ _)),(le_max_left _ _).trans hot.le⟩
    have prop:IsProperMap (X i):=(Homeomorph.smulOfNeZero (a i) (D.marks.positive i).ne').isProperMap.comp (surfaceCartesianEquiv.symm.toHomeomorph.isProperMap.comp s.closedEmbedding.isProperMap)
    have cur(q:s.carrier):κ i q=surfaceCurvatureScale s.position q/a i:=by
      simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal (D.marks.positive i) 0 q
    have kc:Continuous (κ i):=by simpa only [funext cur] using (surfaceCurvatureScale_continuous s.regular_charts s.minimal).div_const (a i)
    have co:IsCompact V:=(prop.isCompact_preimage (isCompact_closedBall _ _)).inter_right (isClosed_le continuous_const kc)
    have roof(q:s.carrier)(qw:q∈V):h i q≤b:=by
      apply le_of_not_gt
      intro up
      have large:(B+1)≤κ i q:=(le_max_left _ _).trans qw.2
      linarith only [large,cap q qw.1 up.le]
    have small: A/κ i p≤b:=by
      apply (div_le_iff₀ posK).mpr
      have s: A<κ i p*b:=(div_lt_iff₀ bp).mp ((le_max_right _ _).trans_lt hot)
      simpa only [mul_comm (κ i p)] using s.le
    have floor:-b≤h i p:=by
      have bd:=real_inner_le_norm (w-X i p) n
      rw [inner_sub_left,wh,zero_sub,unit,mul_one,←dist_eq_norm,dist_comm] at bd
      change -b≤ inner ℝ (X i p) n
      linarith only [bd,localD.le.trans ((min_le_right _ _).trans (min_le_left _ _))]
    have room:b-h i p+A/κ i p≤3*b:=by linarith only [small,floor]
    have use:=a_compact_one_sided_material_window_has_a_penalized_height_minus_reciprocal_curvature_maximizer_with_explicit_localization_and_all_competitor_comparison
      (fun x y=>dist (X i x) (X i y)) (fun x=>continuous_const.dist prop.continuous)
      (fun _=>dist_self _) (fun _ _=>dist_nonneg) (fun _ _ _=>dist_triangle _ _ _)
      (h i) (κ i) (prop.continuous.inner continuous_const) kc co p pp Ap ep posK roof
    obtain ⟨z,zv,_,_,step,comp⟩:=use
    have move:dist (X i p) (X i z)≤e:=step.trans ((div_le_iff₀ ep).mpr (by dsimp only [b] at room ⊢; nlinarith only [room,sq_nonneg e]))
    refine ⟨(z,T),?_,le_max_right _ _,zv.2,?_⟩
    · have seedNear:dist (X i p) w≤e:=localD.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      have tri:=dist_triangle (X i z) (X i p) w
      rw [dist_comm (X i z) (X i p)] at tri
      change dist (X i z) w≤2/(M k)
      rw [div_eq_mul_inv]
      linarith only [tri,move,seedNear]
    · intro q near big
      exact comp q ⟨near,big⟩ (posT.trans_le big)
  obtain ⟨k,kg,found⟩:=diverging_diagonal_of_eventually_each (l:=atTop) le_rfl (fun j i=>∃z,P j i z) each
  let z:=fun i=>if yes:∃z,P (k i) i z then yes.choose else (core,0)
  have ok:∀ᶠ i in atTop,P (k i) i (z i):=by
    filter_upwards [found] with i hi
    simpa only [z,dite_eq_left hi] using hi.choose_spec
  have grow:Tendsto (fun i=>M (k i)) atTop atTop:=by
    apply tendsto_atTop_mono (fun i=>show (k i:ℝ)≤M (k i) by dsimp only [M];linarith)
    exact tendsto_natCast_atTop_atTop.comp kg
  have sz:Tendsto (fun i=>2/M (k i)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop grow
  refine ⟨fun i=>(z i).1,fun i=>(M (k i))⁻¹,fun i=>(z i).2,?_,tendsto_atTop_mono' _ (ok.mono (fun _ f=>f.2.1.trans f.2.2.1)) grow,tendsto_inv_atTop_zero.comp grow,tendsto_atTop_mono' _ (ok.mono (fun _ f=>f.2.1)) grow,?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro E hp
    exact (ok.and (sz.eventually_lt_const hp)).mono fun i row=>row.1.1.trans_lt row.2
  · exact ok.mono fun i row=>⟨inv_pos.mpr (mp _),(mp _).trans_le row.2.1,row.2.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_curvature_superlevels_at_the_boundary_of_a_regular_height_gap_have_extrinsic_variational_maximizers_with_a_collapsing_full_spatial_error
