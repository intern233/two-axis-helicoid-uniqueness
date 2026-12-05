import TwoAxisHelicoid.PaperAtEveryRegularBlowdownPointTheTrueIntrinsicLeafPrincipalCurvatureDominatesTheFullLowerBoundAlongAnyConvergingOriginalMaterialSequence
import TwoAxisHelicoid.PaperAtEveryNonzeroFirstMergerFlatLevelOneSetOfThresholdsForcesOriginalPositiveCurvatureOnThePositiveSideOfEveryNearbyCoreAtEveryIntermediateScale
import TwoAxisHelicoid.PaperEveryGenuineFirstMergerHasANonflatPositiveGapLeafArbitrarilyCloseToItsUniqueUnitContactWithNoInterveningActualPlaneAboveItsCentralFace
set_option maxHeartbeats 850000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Every small *fixed primary scale* already contains a regular leaf
point over the positive height gap with principal curvature proportional
to the inverse scale. This is the curvature of the limit leaf itself. -/
theorem above_the_unique_unit_contact_of_every_first_merger_the_primary_regular_atlas_leaves_have_genuine_intrinsic_principal_curvature_at_least_a_fixed_inverse_height_amount_on_every_sufficiently_small_spatial_scale:
    ∃C>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){m:E3},
      IsFlatBlowdownPlane D.atlas m 0→∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
      ∃n:E3,(n=m ∨ n= -m) ∧ IsFlatBlowdownPlane D.atlas n 0 ∧ ∃w∈D.P,inner ℝ w n=0 ∧ ‖w‖=1 ∧
      ∃H>0,(∀v∈D.P,inner ℝ v n∉Ioo (0:ℝ) H) ∧ (∀c∈Ioo (0:ℝ) H,¬IsFlatBlowdownPlane D.atlas n c) ∧
      ∃ρ>0,∃ε>0,∀t∈Ioo (0:ℝ) ρ,∃x:E3,∃xr:x∈D.L\D.P,
        dist x w≤C*t ∧ t/4≤ inner ℝ x n ∧ inner ℝ x n≤3*t ∧ inner ℝ x n<H ∧
        letI:=D.atlas.intrinsicLeafTopology xr
        letI:=D.atlas.intrinsicLeafChartedSpace xr
        ε≤t*surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian D.atlas (x:=x)) ⟨x,D.atlas.mem_leaf_self x⟩ := by
  classical
  obtain ⟨C,cp,all⟩:=all_original_material_centers_near_each_nonzero_first_merger_flat_level_have_a_positive_curvature_successor_of_definite_normal_height_at_every_intermediate_scale_with_common_constants
  refine ⟨C+1,by linarith,?_⟩
  intro s core a D m flat ν normal
  obtain ⟨n,sg,cn,w,ws,wh,wu,H,hp,noflat,clear,_⟩:=every_first_merger_has_a_one_sided_gap_with_regular_nonflat_leaf_points_at_every_small_positive_height_arbitrarily_near_its_unique_unit_contact D flat
  have nz:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
  obtain ⟨M,_,R,rp,E,ep,test⟩:=all D nz wh cn normal
  let ρ:=min R (H/4)
  have pos:0<ρ:=lt_min rp (div_pos hp (by norm_num))
  refine ⟨n,sg,cn,w,ws,wh,wu,H,hp,clear,noflat,ρ,pos,E,ep,?_⟩
  intro t scale
  have tp:=scale.1
  have small:t<R:=scale.2.trans_le (min_le_left _ _)
  have safe:3*t<H:=by linarith only [scale.2.trans_le (min_le_right R (H/4)),tp]
  let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
  let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
  let h:=fun y:E3=>inner ℝ y n
  let K:=closedBall w ((C+1)*t) ∩ {y:E3|t/4≤h y ∧ h y≤3*t}
  have hc:Continuous h:=continuous_id.inner continuous_const
  have ck:IsCompact K:=(isCompact_closedBall _ _).inter_right ((isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const))
  let V:=fun i (q:s.carrier)=>X i q∈K ∧ E≤t*κ i q
  have marks:∀ᶠ i in (D.l:Filter ℕ),∃q,V i q:=by
    let b:=t/4
    have bp:0<b:=div_pos tp (by norm_num)
    have seed:=D.singular w ws (ball w b) (Metric.ball_mem_nhds _ bp) (M/t)
    filter_upwards [test,D.finer seed] with i use ⟨p,inside,hot⟩
    change X i p∈ball w b at inside
    change M/t<κ i p at hot
    have near:dist (X i p) w<b:=mem_ball.mp inside
    have smaller:b<R:=by dsimp only [b]; linarith only [small,tp]
    have mh:M<t*κ i p:=by simpa only [mul_comm t] using (div_lt_iff₀ tp).mp hot
    obtain ⟨q,distQ,lo,hi,qk⟩:=use p (near.trans smaller) t tp small mh
    have bound:|h (X i p)|≤dist (X i p) w:=by
      have hh:=abs_real_inner_le_norm (X i p-w) n
      rwa [inner_sub_left,wh,sub_zero,cn.1,mul_one,←dist_eq_norm] at hh
    have pheight:=abs_le.mp (bound.trans near.le)
    have diff:inner ℝ n (X i q-X i p)=h (X i q)-h (X i p):=by rw [real_inner_comm,inner_sub_left]
    change t/2< inner ℝ n (X i q-X i p) at lo
    change inner ℝ n (X i q-X i p)<2*t at hi
    rw [diff] at lo hi
    change dist (X i q) (X i p)<C*t at distQ
    have length:=dist_triangle (X i q) (X i p) w
    refine ⟨q,⟨mem_closedBall.mpr ?_,?_,?_⟩,qk⟩
    · dsimp only [b] at near
      nlinarith only [length,distQ,near,tp]
    · dsimp only [b] at pheight
      linarith only [pheight.1,lo]
    · dsimp only [b] at pheight
      linarith only [pheight.2,hi,tp]
  let q:=fun i=>if good:∃q,V i q then good.choose else core
  have chosen:∀ᶠ i in (D.l:Filter ℕ),V i (q i):=by
    filter_upwards [marks] with i good
    simpa only [q,dite_eq_left good] using good.choose_spec
  obtain ⟨x,xk,xlim⟩:=ck.ultrafilter_le_nhds' (D.l.map (fun i=>X i (q i))) (chosen.mono fun _ row=>row.1)
  have cv:Tendsto (fun i=>X i (q i)) (D.l:Filter ℕ) (𝓝 x):=xlim
  have xl:x∈D.L:=limit_of_actual_points_mem_spatial_limit (X:=X) (p:=q) (fun y ys=>by
    obtain ⟨U,nb,miss⟩:=D.outside y ys
    exact ⟨U,nb,D.finer miss⟩) cv
  have lo:0<h x:=(div_pos tp (by norm_num : (0:ℝ)<4)).trans_le xk.2.1
  have hi:h x<H:=xk.2.2.trans_lt safe
  have xr:x∈D.L\D.P:=⟨xl,fun xs=>clear x xs ⟨lo,hi⟩⟩
  have low:∀ᶠ i in (D.l:Filter ℕ),E/t≤κ i (q i):=chosen.mono fun _ row=>(div_le_iff₀ tp).mpr (by simpa only [mul_comm t] using row.2)
  refine ⟨x,xr,mem_closedBall.mp xk.1,xk.2.1,xk.2.2,hi,?_⟩
  let _:=D.atlas.intrinsicLeafTopology xr
  let _:=D.atlas.intrinsicLeafChartedSpace xr
  have k:=the_full_limiting_principal_curvature_lower_bound_on_any_converging_sequence_of_original_marks_is_attained_by_the_actual_intrinsically_charted_leaf_at_its_limit_point D xr q cv low
  simpa only [mul_comm t] using (div_le_iff₀ tp).mp k
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.above_the_unique_unit_contact_of_every_first_merger_the_primary_regular_atlas_leaves_have_genuine_intrinsic_principal_curvature_at_least_a_fixed_inverse_height_amount_on_every_sufficiently_small_spatial_scale
