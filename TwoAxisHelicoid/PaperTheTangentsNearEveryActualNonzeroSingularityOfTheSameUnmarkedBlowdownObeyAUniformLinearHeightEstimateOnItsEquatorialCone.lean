import TwoAxisHelicoid.PaperAnyCurvatureWindowOfAnUnmarkedBlowdownGivesASameLeafDiskWhoseCentralTangentSpeedIsProportionalToThatPrescribedPhysicalLength
import TwoAxisHelicoid.PaperAtEveryNonzeroSingularityOfOneSpecifiedOriginalBlowdownTheSameFullFilterHasUniformCurvatureOnAllProportionalWindowsAboutItsActualEquatorialCone
import TwoAxisHelicoid.PaperWholeDoublePlaneSeparatesLeaves
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

theorem on_equatorial_cones_at_every_nonzero_singularity_the_same_unmarked_blowdown_controls_tangent_tilt_by_relative_distance_to_each_flat_height
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V):
    ∃η K:ℝ,0<η ∧ 0<K ∧ ∀{n:E3}{o:E3},o∈S → o≠0 → IsFlatBlowdownPlane A n (inner ℝ o n) →
      ∀x∈L,x≠o → dist x o<‖o‖/4 → |inner ℝ (x-o) n|<η*dist x o →
      x∉S ∧ ∀c:ℝ,IsFlatBlowdownPlane A n c → ∀u∈A.tangentPlane x,
      dist x o*|inner ℝ (coordinateToEuclidean u) n|≤K*|inner ℝ x n-c| *‖coordinateToEuclidean u‖:=by
  obtain ⟨η,ep,ctl⟩:=every_nonzero_singularity_of_a_specified_unmarked_blowdown_has_proportional_original_curvature_windows_on_its_entire_equatorial_cone_around_the_true_level_normal s finer sh A blow regular hits outside
  obtain ⟨d,k,dp,ds,kp,patch⟩:=arbitrarily_centered_original_curvature_windows_produce_same_leaf_gauss_disks_with_tangent_speed_proportional_to_the_prescribed_window_length s finer A blow hits outside η 48 ep
  let K:=4/d/k
  have Kp:0<K:=by dsimp [K];positivity
  refine ⟨η,K,ep,Kp,?_⟩
  intro n o so no flat x xl ne small equ
  obtain ⟨ns,curv⟩:=ctl so no flat x ne small equ
  refine ⟨ns,?_⟩
  have xr:x∈L\S:=⟨xl,ns⟩
  intro c fc u hu
  by_cases equal:inner ℝ x n=c
  · simp only [fc.2.2.2 x xr equal x (A.mem_leaf_self x) u hu,abs_zero,mul_zero,equal,sub_self,zero_mul,le_refl]
  have xp:0<dist x o:=dist_pos.mpr ne
  obtain ⟨Q,member,speed⟩:=patch x xr (dist x o) xp curv
  have zz:(0:ℂ)∈ball 0 (1/4096):=mem_ball_self (by norm_num)
  rw [←A.tangentPlane_eq_of_patch xr Q zz Q.center] at hu
  obtain ⟨w,rfl⟩:=hu
  let F:=coordinateToEuclidean.comp (fderiv ℝ Q.position 0)
  let Y:=coordinateToEuclidean ∘ Q.position
  have dy:HasFDerivAt Y F 0:=coordinateToEuclidean.hasFDerivAt.comp 0 (Q.analytic 0 zz).differentiableAt.hasFDerivAt
  have upper(m:E3)(b:ℝ)(side:∀z∈A.leaf x,b< inner ℝ z m):
      dist x o*|inner ℝ (F w) m|≤K*(inner ℝ x m-b)*‖F w‖:=by
    let T:=innerSL ℝ m
    have act(v:E3):T v=inner ℝ v m:=by change inner ℝ m v=inner ℝ v m;exact real_inner_comm v m
    let h:=fun z:ℂ=>T (Y z)-b
    have harm:HarmonicOnNhd h (ball 0 d):=fun z hz=>
      (((Q.harmonic z (ball_subset_ball ds.le hz)).comp_CLM coordinateToEuclidean).comp_CLM T).sub (harmonicAt_const b)
    have center:Y 0=x:=Q.center
    have hh:h 0=inner ℝ x m-b:=by change T (Y 0)-b=_;rw [act,center]
    have hp:0< inner ℝ x m-b:=sub_pos.mpr (side _ (A.mem_leaf_self _))
    have grad:=positive_harmonic_disk_gradient dp harm (hh ▸ hp) (fun z hz=>by
      change 0≤T (Y z)-b;rw [act];exact (sub_pos.mpr (side _ (member z (ball_subset_closedBall hz)))).le) w
    have dh:HasFDerivAt h (T.comp F) 0:=(T.hasFDerivAt.comp 0 dy).sub_const _
    rw [dh.fderiv] at grad
    have bound:|inner ℝ (F w) m|≤(4*(inner ℝ x m-b)/d)*‖w‖:=by
      simpa only [ContinuousLinearMap.comp_apply,act,Real.norm_eq_abs,hh] using grad
    apply (mul_le_mul_of_nonneg_left bound xp.le).trans
    have eq:dist x o*((4*(inner ℝ x m-b)/d)*‖w‖)=(K*(inner ℝ x m-b))*((k*dist x o)*‖w‖):=by
      dsimp [K];field_simp
    rw [eq]
    exact mul_le_mul_of_nonneg_left (speed w) (mul_nonneg Kp.le hp.le)
  obtain ⟨q,qr,qc⟩:=fc.2.2.1
  have cnt:=flat_plane_singular_countable paper_unconditional_one_sided_disk_estimate s a sh finer A blow regular hits outside fc
  have full:A.leaf q={z:E3|inner ℝ z n=c}\S:=by
    rw [←qc] at cnt ⊢
    exact raw_single_flat_leaf_fills_plane_of_preconnected finer A regular hits outside qr fc.1
      (fc.2.2.2 q qr qc) (isPathConnected_plane_sdiff_of_countable_slice fc.1 cnt).isConnected.isPreconnected
  have diff:A.leaf x≠A.leaf q:=by intro eq;exact equal ((eq.trans full) ▸ A.mem_leaf_self x).1
  have sym(z:E3):inner ℝ n z=inner ℝ z n:=real_inner_comm z n
  change dist x o*|inner ℝ (F w) n|≤K*|inner ℝ x n-c| *‖F w‖
  have source:A.leaf q={z:E3|inner ℝ n z=inner ℝ n q}\S:=by
    rw [full];congr 1;ext y;change (inner ℝ y n=c) ↔ (inner ℝ n y=inner ℝ n q);rw [sym y,sym q,qc]
  rcases A.whole_punctured_plane_strictly_separates_other_leaves xr source diff with plus|minus
  · have side(z:E3)(hz:z∈A.leaf x):c< inner ℝ z n:=by simpa only [sym,qc] using plus _ hz
    rw [abs_of_pos (sub_pos.mpr (side _ (A.mem_leaf_self _)))]
    exact upper n c side
  · have side(z:E3)(hz:z∈A.leaf x):-c< inner ℝ z (-n):=by
      rw [inner_neg_right,neg_lt_neg_iff];simpa only [sym,qc] using minus _ hz
    have bound:=upper (-n) (-c) side
    rw [inner_neg_right,abs_neg,inner_neg_right,sub_neg_eq_add] at bound
    have low:inner ℝ x n<c:=by simpa only [sym,qc] using minus _ (A.mem_leaf_self _)
    rw [abs_of_neg (sub_neg.mpr low),neg_sub]
    simpa only [sub_eq_neg_add] using bound
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_equatorial_cones_at_every_nonzero_singularity_the_same_unmarked_blowdown_controls_tangent_tilt_by_relative_distance_to_each_flat_height
