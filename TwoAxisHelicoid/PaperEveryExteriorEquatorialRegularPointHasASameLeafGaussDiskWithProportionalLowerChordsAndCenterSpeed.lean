import TwoAxisHelicoid.PaperAUniformCurvatureWindowAlongTheRawFilterProducesAnActualMacroscopicGaussPatchWithPrescribedPhysicalScale
import TwoAxisHelicoid.PaperEveryUnmarkedOriginalBlowdownHasAnExteriorEquatorialConeWithScaleInvariantOriginalCurvatureControl
import TwoAxisHelicoid.PaperQuadraticCenteredGaussDisks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Original curvature estimates on a proportional physical ball give a
normalized disk of the same limiting leaf with a proportional center speed. -/
theorem proportional_curvature_windows_give_same_leaf_gauss_disks_with_both_uniform_lower_chords_and_center_speed
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop){S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    (η C:ℝ)(ep:0<η):
    ∃d k:ℝ,0<d ∧ d<1/4096 ∧ 0<k ∧ ∀x∈L \ S,x≠0 →
      (∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,
        dist (a i • coordinateToEuclidean (s.position p)) x<η*‖x‖ →
          ‖x‖*surfaceCurvatureScale (fun q=>a i • s.position q) p≤C) →
      ∃Q:ActualRegularLimitPatch s a l L x,
        (∀w∈closedBall (0:ℂ) d,coordinateToEuclidean (Q.position w)∈A.leaf x) ∧
        (∀u∈closedBall (0:ℂ) d,∀v∈closedBall 0 d,(k*‖x‖)*dist u v≤dist (coordinateToEuclidean (Q.position u)) (coordinateToEuclidean (Q.position v))) ∧
        ∀w:ℂ,(k*‖x‖)*‖w‖≤‖coordinateToEuclidean (fderiv ℝ Q.position 0 w)‖ := by
  let k:ℝ:=(max 1 (max C (4/η)))⁻¹
  have kp:0<k:=inv_pos.mpr (zero_lt_one.trans_le (le_max_left _ _))
  have k1:k≤1:=inv_le_one_of_one_le₀ (le_max_left _ _)
  obtain ⟨δ,dp,ds,all⟩:=bounded_gauss_patches_uniform_bilipschitz_subdisk
  let d:=min δ (η/100)/2
  have dpos:0<d:=half_pos (lt_min dp (by positivity))
  have sub:d<δ:=by dsimp [d];linarith only [min_le_left δ (η/100),dp]
  refine ⟨d,k/4,dpos,sub.trans ds,by positivity,?_⟩
  intro x xr nz bound
  let c:=‖x‖⁻¹
  have xp:=norm_pos_iff.mpr nz
  have cp:0<c:=inv_pos.mpr xp
  let b(i:ℕ):=c*a i
  have bp(i:ℕ):0<b i:=mul_pos cp (A.positive i)
  obtain ⟨p,cv⟩:=local_set_hits_have_full_converging_selection (fun i q=>a i • coordinateToEuclidean (s.position q)) (hits x xr.1)
  have cv':Tendsto (fun i=>b i • coordinateToEuclidean (s.position (p i))) atTop (𝓝 (c • x)):=by
    simpa only [b,smul_smul] using (tendsto_const_nhds (x:=c)).smul cv
  have bd:∀ᶠ i in (l:Filter ℕ),∀q:s.carrier,b i • coordinateToEuclidean (s.position q)∈ball (c • x) η → surfaceCurvatureScale (fun w=>b i • s.position w) q≤C:=by
    filter_upwards [bound] with i ok q hq
    have dd:dist (a i • coordinateToEuclidean (s.position q)) x<η*‖x‖:=by
      change dist ((c*a i) • coordinateToEuclidean (s.position q)) (c • x)<η at hq
      rw [←smul_smul,dist_smul₀,Real.norm_of_nonneg cp.le] at hq
      change ‖x‖⁻¹*_ < _ at hq
      rwa [←div_eq_inv_mul,div_lt_iff₀ xp] at hq
    have h:=ok q dd
    have identity:surfaceCurvatureScale (fun w=>b i • s.position w) q=‖x‖*surfaceCurvatureScale (fun w=>a i • s.position w) q:=by
      rw [surface_curvature_under_raw_dilation s (bp i),surface_curvature_under_raw_dilation s (A.positive i)]
      dsimp [b,c]
      field_simp
    exact identity ▸ h
  obtain ⟨P,g,ag,gb,der⟩:=a_curvature_window_only_along_the_same_atlas_ultrafilter_still_produces_a_normalized_actual_bounded_gauss_patch s l finer b bp p cv' ep C bd (L:=univ) (by simp)
  obtain ⟨Q,eq⟩:=actual_limit_patch_undo_positive_dilation finer cp P outside
  let β:=k*‖x‖
  have βp:0<β:=mul_pos kp xp
  have βl:β≤‖x‖:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right k1 xp.le
  have dg (z:ℂ)(hz:z∈ball 0 (1/4096)):HasFDerivAt Q.position (β • nullRealDerivative (finiteGaussTriple (g z) 1)) z:=by
    rw [eq]
    have e:HasFDerivAt (fun v=>c⁻¹ • P.position v)
      (c⁻¹ • (k • nullRealDerivative (finiteGaussTriple (g z) 1))) z:=(der z hz).const_smul c⁻¹
    simpa only [c,inv_inv,smul_smul,mul_comm ‖x‖ k] using e
  let Y:=coordinateToEuclidean ∘ Q.position
  have derivative(z:ℂ)(hz:z∈ball 0 (1/4096)):HasFDerivAt Y
      (β • coordinateToEuclidean.comp (nullRealDerivative (finiteGaussTriple (g z) 1))) z:=by
    convert coordinateToEuclidean.hasFDerivAt.comp z (dg z hz) using 1
    apply ContinuousLinearMap.ext;intro w
    exact (map_smul coordinateToEuclidean β _).symm
  have chord:=all g Y β βp ag gb derivative
  have center:Y 0=x:=Q.center
  let D:=min δ (η/100)
  have Dp:0<D:=lt_min dp (by positivity)
  have Dδ:D≤δ:=min_le_left _ _
  have subs:ball (0:ℂ) D⊆ball 0 (1/4096):=ball_subset_ball (Dδ.trans ds.le)
  have reg(z:ℂ)(hz:z∈ball 0 D):Y z∈L \ S:=by
    refine ⟨Q.in_limit z (subs hz),?_⟩
    have dz:dist (Y z) x≤20*β*‖z‖:=by
      simpa only [center,dist_zero_right] using (chord z (ball_subset_closedBall (ball_subset_ball Dδ hz)) 0 (mem_closedBall_self dp.le)).2
    have zr:‖z‖<η/100:=(mem_ball_zero_iff.mp hz).trans_le (min_le_right _ _)
    have close:dist (Y z) x<η*‖x‖:=by nlinarith only [dz,mul_lt_mul_of_pos_right zr βp,mul_le_mul_of_nonneg_left βl ep.le,mul_pos ep xp]
    intro sy
    let ρ:=η*‖x‖-dist (Y z) x
    have ρp:0<ρ:=sub_pos.mpr close
    obtain ⟨i,ok,⟨q,near,high⟩⟩:=(bound.and (finer (blow _ sy (ball _ ρ) (ball_mem_nhds _ ρp) (C/‖x‖)))).exists
    have inside:dist (a i • coordinateToEuclidean (s.position q)) x<η*‖x‖:=by
      have near':dist (a i • coordinateToEuclidean (s.position q)) (Y z)<η*‖x‖-dist (Y z) x:=mem_ball.mp near
      linarith only [near',dist_triangle (a i • coordinateToEuclidean (s.position q)) (Y z) x]
    exact (not_lt_of_ge (ok q inside)) (by simpa only [mul_comm ‖x‖] using (div_lt_iff₀ xp).mp high)
  have member:=A.leaf_patch_connected_stays_in_leaf (A.mem_leaf_self x) Q isOpen_ball
    (convex_ball _ _).isPreconnected (mem_ball_self Dp) subs reg
  refine ⟨Q,fun w hw=>member w (closedBall_subset_ball (half_lt_self Dp) hw),?_,?_⟩
  · intro u hu v hv
    have eq:(k/4)*‖x‖=β/4:=by dsimp [β];ring
    rw [eq]
    exact (chord u (closedBall_subset_closedBall sub.le hu) v (closedBall_subset_closedBall sub.le hv)).1
  intro w
  have zero:(0:ℂ)∈ball 0 (1/4096):=mem_ball_self (by norm_num)
  rw [(dg 0 zero).fderiv,_root_.smul_apply,map_smul,norm_smul,Real.norm_of_nonneg βp.le,finite_gauss_differential_speed]
  have e:(k/4)*‖x‖=β/4:=by dsimp [β];ring
  rw [e]
  have nb:=normSq_nonneg (g 0)
  nlinarith [mul_nonneg (mul_nonneg βp.le nb) (norm_nonneg w),mul_nonneg βp.le (norm_nonneg w)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.proportional_curvature_windows_give_same_leaf_gauss_disks_with_both_uniform_lower_chords_and_center_speed
