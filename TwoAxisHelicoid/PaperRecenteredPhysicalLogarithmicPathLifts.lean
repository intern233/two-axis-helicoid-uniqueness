import TwoAxisHelicoid.PaperUnmarkedBlowdownSpiralHorizontalNormalization
import TwoAxisHelicoid.PaperSeparationByEveryAffineFlatHeightInTheTrueRecenteredCoordinatesAndSinglePathLiftsOfRelativeHeight
import TwoAxisHelicoid.PaperOrderedPositiveLogarithmicMinimalGraphPairOnEveryTranslatedPhysicalLeafWithQuarterTilt
import TwoAxisHelicoid.PaperEveryTransverseLinearProjectionOnTheSpatialSubtypeOfANonflatLeafOfAnArbitrarilyRecenteredBlowdownIsALocalHomeomorphism
noncomputable section
namespace TwoAxisHelicoid.Paper.RecenteredEndLimit

section
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem two_connected_continuous_spatial_lifts_on_one_nonflat_actual_primary_leaf_with_the_same_projection_and_one_common_mark_agree_if_one_lies_in_the_fixed_shallow_exterior_cone
    {T:Type*}[TopologicalSpace T][PreconnectedSpace T]{s:PaperSurface}{a:ℕ→ℝ}(D:RecenteredEndLimit s a){n:E3}
    (flat:D.flatPlane n 0){ν:E3→E3}(_normal:IsGeometricUnitNormalField s.image ν)
    (P:E3→L[ℝ]ℂ)(split:∀v,‖v‖≤‖P v‖+|inner ℝ v n|):
    ∃B>0,∃d>0,∀y∈D.L\D.P,¬D.flatPlane n (inner ℝ y n) → ∀f g:C(T,E3),
      (∀t,f t∈D.leaf y) → (∀t,g t∈D.leaf y) →
      (∀t,B<‖f t‖ ∧ |inner ℝ (f t) n|<d*‖f t‖) →
      (∀t,P (f t)=P (g t)) → ∀t₀,f t₀=g t₀ → ∀t,f t=g t := by
  obtain ⟨B,bp,d,dp,quarter⟩:=in_one_fixed_exterior_cone_the_true_tangent_planes_of_every_regular_primary_point_make_at_most_quarter_tilt_with_the_actual_flat_level D flat
  refine ⟨B,bp,d,dp,?_⟩
  intro y yr nf f g fl gl shallow proj t₀ start
  let M:=D.leaf y
  let X:M→E3:=Subtype.val
  have emb:Topology.IsEmbedding X:=IsEmbedding.subtypeVal
  let V:Set M:={q | B<‖X q‖ ∧ |inner ℝ (X q) n|<d*‖X q‖}
  have loc:IsLocalHomeomorphOn (fun q:M=>P (X q)) V:=by
    apply D.transverse_projection_is_local_homeomorph_on_spatial_leaf flat yr nf P V
    intro q qv v vt kill
    let u:=coordinateToEuclidean v
    have lo:‖u‖≤|inner ℝ u n|:=by simpa only [show P u=0 from kill,norm_zero,zero_add] using split u
    have hi:=quarter (X q) (D.leaf_subset_regular yr q.property) qv.1 qv.2 v vt
    have uz:‖u‖=0:=by linarith only [lo,show |inner ℝ u n|≤‖u‖/4 from hi,norm_nonneg u]
    simpa only [u,surfaceCartesian_toEuclidean,map_zero] using congrArg surfaceCartesianEquiv (norm_eq_zero.mp uz)
  let f':C(T,M):=⟨fun t=>⟨f t,fl t⟩,emb.continuous_iff.mpr f.continuous⟩
  let g':C(T,M):=⟨fun t=>⟨g t,gl t⟩,emb.continuous_iff.mpr g.continuous⟩
  exact fun t=>congrArg X (one_regular_lift_determines_every_other_lift_on_a_connected_parameter_space _ loc f' g' shallow proj t₀ (Subtype.ext start) t)
end

section
set_option maxHeartbeats 1200000
open Set Filter Metric Topology Function InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem every_equicontinuous_family_of_primary_paths_above_a_fixed_normalized_inner_radius_lifts_jointly_from_a_scale_invariant_cone
    {T:Type*}[TopologicalSpace T]{s:PaperSurface}{a:ℕ→ℝ}(D:RecenteredEndLimit s a){n:E3}
    (flat:D.flatPlane n 0){ν:E3→E3}(_normal:IsGeometricUnitNormalField s.image ν)
    (P:E3→L[ℝ]ℂ)(pn:∀v,‖P v‖≤‖v‖)(split:∀v,‖v‖≤‖P v‖+|inner ℝ v n|){σ:ℝ}(sp:0<σ):
    ∃B>0,∃ρ>0,∀τ>0,∃A≥(1:ℝ),∃d>0,∀β:C(unitInterval×T,ℂ),
    (∀z,β (0,z)=1) → (∀t z,σ≤‖β (t,z)‖) →
    (∀z,∀t u:unitInterval,dist t u<τ → dist (β (t,z)) (β (u,z))<ρ) →
    ∀y∈D.L\D.P,B<‖P y‖ → ¬D.flatPlane n (inner ℝ y n) → inner ℝ y n∈Ioo (0:ℝ) (d*‖P y‖) →
    ∃G:C(unitInterval×T,E3),(∀z,G (0,z)=y) ∧ (∀z,(∀t,β (t,z)=1) → ∀t,G (t,z)=y) ∧ ∀t z,G (t,z)∈D.leaf y ∧
      P (G (t,z))=β (t,z)*P y ∧ inner ℝ (G (t,z)) n≤A*inner ℝ y n := by
  classical
  obtain ⟨R,rp,ρ,ρp,lifts⟩:=one_time_modulus_controls_the_multiplicative_height_of_normalized_primary_path_lifts_above_any_fixed_positive_inner_radius D flat P pn split sp
  obtain ⟨S,_,κ,κp,quarter⟩:=in_one_fixed_exterior_cone_the_true_tangent_planes_of_every_regular_primary_point_make_at_most_quarter_tilt_with_the_actual_flat_level D flat
  let B:=max R (S/σ)
  refine ⟨B,rp.trans_le (le_max_left _ _),ρ,ρp,?_⟩
  intro τ τp
  obtain ⟨A,a1,δ,dp,lift⟩:=lifts τ τp
  have ap:0<A:=zero_lt_one.trans_le a1
  let d:=min δ ((κ*σ)/A)
  refine ⟨A,a1,d,lt_min dp (div_pos (mul_pos κp sp) ap),?_⟩
  intro β base exterior modulus y yr far nonflat yh
  let h:=fun v:E3=>inner ℝ v n
  have small:A*h y<κ*(σ*‖P y‖):=by
    have low:=yh.2.trans_le (mul_le_mul_of_nonneg_right (min_le_right δ ((κ*σ)/A)) (norm_nonneg (P y)))
    have swap:((κ*σ)/A)*‖P y‖=κ*(σ*‖P y‖)/A:=by ring
    rw [swap] at low
    simpa only [mul_comm A] using (lt_div_iff₀ ap).mp low
  have positive:∀v∈D.leaf y,0<h v:=(D.height_order flat yr yh.1.ne').resolve_right (fun bad=>yh.1.asymm (bad y (D.mem_leaf_self _)))
  let L:=D.leaf y
  let X:L→E3:=Subtype.val
  have emb:Topology.IsEmbedding X:=IsEmbedding.subtypeVal
  have projC:Continuous (fun q:L=>P (X q)):=P.continuous.comp emb.continuous
  have hC:Continuous (fun q:L=>h (X q)):=emb.continuous.inner continuous_const
  let V:Set L:={q | S<‖P (X q)‖ ∧ 0<h (X q) ∧ h (X q)<κ*‖P (X q)‖}
  have op:IsOpen V:=(isOpen_lt continuous_const projC.norm).inter ((isOpen_lt continuous_const hC).inter (isOpen_lt hC (continuous_const.mul projC.norm)))
  have loc:IsLocalHomeomorphOn (fun q:L=>P (X q)) V:=by
    apply D.transverse_projection_is_local_homeomorph_on_spatial_leaf flat yr nonflat P V
    intro q qv v vt kill
    let u:=coordinateToEuclidean v
    have lo:‖u‖≤|inner ℝ u n|:=by simpa only [show P u=0 from kill,norm_zero,zero_add] using split u
    have hi:=quarter (X q) (D.leaf_subset_regular yr q.property) (qv.1.trans_le (pn _)) (by
      change |h (X q)|<_
      rw [abs_of_pos qv.2.1]
      exact qv.2.2.trans_le (mul_le_mul_of_nonneg_left (pn _) κp.le)) v vt
    have uz:‖u‖=0:=by linarith only [lo,show |inner ℝ u n|≤‖u‖/4 from hi,norm_nonneg u]
    simpa only [u,surfaceCartesian_toEuclidean,map_zero] using congrArg surfaceCartesianEquiv (norm_eq_zero.mp uz)
  let b:C(unitInterval×T,ℂ):=⟨fun u=>β u*P y,β.continuous.mul continuous_const⟩
  let p:L:=⟨y,D.mem_leaf_self y⟩
  obtain ⟨G,start,all⟩:=independently_chosen_controlled_physical_lifts_give_a_continuous_family (fun q:L=>P (X q)) op loc b (fun _=>p) continuous_const (fun _ _ q=>h (X q)≤A*h y) (by
    intro z
    let f:C(unitInterval,ℂ):=⟨fun t=>β (t,z),β.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have large:R<‖P y‖:=(le_max_left _ _).trans_lt far
    have low:h y<δ*‖P y‖:=yh.2.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
    obtain ⟨g,g0,along⟩:=lift f (base z) (fun t=>exterior t z) (modulus z) y yr large ⟨yh.1,low⟩
    let g'(t:unitInterval):L:=⟨g t,(along t).1⟩
    have cg:Continuous g':=emb.continuous_iff.mpr g.continuous
    refine ⟨⟨g',cg⟩,Subtype.ext g0,?_⟩
    intro t
    have wide:σ*‖P y‖≤‖P (g t)‖:=by rw [(along t).2.1,norm_mul];exact mul_le_mul_of_nonneg_right (show σ≤‖f t‖ from exterior t z) (norm_nonneg _)
    have far':S<σ*‖P y‖:=by simpa only [mul_comm σ] using (div_lt_iff₀ sp).mp ((le_max_right _ _).trans_lt far)
    exact ⟨⟨far'.trans_le wide,positive _ (along t).1,((along t).2.2.trans_lt small).trans_le (mul_le_mul_of_nonneg_left wide κp.le)⟩,(along t).2.1,(along t).2.2⟩)
  refine ⟨⟨fun u=>X (G u),emb.continuous.comp G.continuous⟩,fun z=>congrArg X (start z),?_,fun t z=>⟨(G (t,z)).property,(all t z).2.1,(all t z).2.2⟩⟩
  intro z still t
  let curve:C(unitInterval,L):=⟨fun i=>G (i,z),G.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have eq:=one_regular_lift_determines_every_other_lift_on_a_connected_parameter_space (fun q:L=>P (X q)) loc curve (ContinuousMap.const _ p) (fun i=>(all i z).1) (fun i=>by change P (X (G (i,z)))=P y;rw [(all i z).2.1];change β (i,z)*P y=P y;rw [still,one_mul]) 0 (start z)
  exact congrArg X (eq t)
end

section
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem on_every_genuine_shallow_primary_logarithmic_disk_one_universal_harnack_factor_controls_the_height_on_its_central_fifth_independently_of_its_radius
    {s:PaperSurface}{a:ℕ→ℝ}(D:RecenteredEndLimit s a){n:E3}
    (flat:D.flatPlane n 0){ν:E3→E3}(_normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃B>0,∃d>0,∀x∈D.L\D.P,¬D.flatPlane n (h x) →
    ∀{L:ℝ},0<L → ∀F:C(closedBall (0:ℂ) L,E3),∀{c:ℂ},c≠0 →
    (∀t,F t∈D.leaf x ∧ P (F t)=Complex.exp t.val*c ∧ B<‖F t‖ ∧ h (F t)∈Ioo (0:ℝ) (d*‖F t‖)) →
    ∀t u:closedBall (0:ℂ) L,‖t.val‖≤L/5 → ‖u.val‖≤L/5 →
      h (F t)≤ minimalGraphSeparationHarnackConstant*h (F u):=by
  classical
  intro P h
  obtain ⟨B,bp,d,dp,quarter⟩:=in_one_fixed_exterior_cone_the_true_tangent_planes_of_every_regular_primary_point_make_at_most_quarter_tilt_with_the_actual_flat_level D flat
  refine ⟨B,bp,d,dp,?_⟩
  intro x xr nf L lp F c cn all
  let K:=closedBall (0:ℂ) L
  let b:=Complex.log c
  have eb:Complex.exp b=c:=Complex.exp_log cn
  let Y:ℂ→E3:=fun z=>if hz:z-b∈K then F ⟨z-b,hz⟩ else x
  have yk{z:ℂ}(hz:z-b∈K):Y z=F ⟨z-b,hz⟩:=dite_eq_left hz
  have inleaf(z:ℂ):Y z∈D.leaf x:=by
    by_cases hz:z-b∈K
    · rw [yk hz];exact (all _).1
    · rw [show Y z=x from dite_eq_right hz];exact D.mem_leaf_self _
  have cy:ContinuousOn Y ((fun z=>z-b) ⁻¹' K):=by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (F.continuous.comp (Continuous.subtype_mk (continuous_subtype_val.sub continuous_const) (fun z=>z.property))).congr (fun z=>(yk z.property).symm)
  let U:=ball b L
  have inc:U⊆(fun z=>z-b) ⁻¹' K:=fun z hz=>by
    change z-b∈closedBall 0 L
    simpa only [mem_closedBall,dist_zero_right,←dist_eq_norm] using (mem_ball.mp hz).le
  have pair:CMLogSeparationPair (fun _=>0) (fun z=>h (Y z)) U:=by
    apply D.log_pair_with_zero flat xr nf isOpen_ball Y inleaf (cy.mono inc)
    · intro z zu
      rw [yk (inc zu),(all _).2.1]
      change Complex.exp (z-b)*c=Complex.exp z
      rw [←eb,←Complex.exp_add,sub_add_cancel]
    · intro z zu
      change 0<h (Y z)
      rw [yk (inc zu)]
      exact (all (⟨z-b,inc zu⟩:K)).2.2.2.1
    · intro z zu v vt
      let t:K:=⟨z-b,inc zu⟩
      have yh:Y z=F t:=yk (inc zu)
      have tv:v∈D.tangentPlane (F t):=yh ▸ vt
      exact quarter _ (D.leaf_subset_regular xr (all t).1) (all t).2.2.1 (by rw [abs_of_pos (all t).2.2.2.1];exact (all t).2.2.2.2) v tv
  have halfSet:closedBall b (L/2)⊆U:=closedBall_subset_ball (half_lt_self lp)
  have central(t:K)(ht:‖t.val‖≤L/5):t.val+b∈ball b (L/2/2):=by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_right]
    linarith
  have eval(t:K):Y (t.val+b)=F t:=by
    rw [yk (show t.val+b-b∈K by rw [add_sub_cancel_right];exact t.property)]
    exact congrArg F (Subtype.ext (add_sub_cancel_right _ _))
  intro t u ht hu
  have cmp:=sector_harnack_log_ball pair.isOpen pair.lowSmooth pair.highSmooth pair.lowMinimal pair.highMinimal pair.lowSlope pair.highSlope (half_pos lp) halfSet (fun z hz=>pair.ordered z (halfSet (ball_subset_closedBall hz))) (central t ht) (central u hu)
  simpa only [sub_zero,eval] using cmp
end

section
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem on_every_connected_parameter_set_two_true_nonflat_primary_lifts_with_identical_plane_projection_preserve_the_strict_height_order_of_any_mark_in_a_single_exterior_transverse_cone
    {T:Type*}[TopologicalSpace T][PreconnectedSpace T]{s:PaperSurface}{a:ℕ→ℝ}(D:RecenteredEndLimit s a){n:E3}
    (flat:D.flatPlane n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃B>0,∃d>0,∀x∈D.L\D.P,¬D.flatPlane n (h x) → ∀f g:C(T,E3),
    (∀t,f t∈D.leaf x ∧ g t∈D.leaf x ∧ P (f t)=P (g t) ∧ B<‖f t‖ ∧ |h (f t)|<d*‖f t‖) →
    ∀t u:T,h (f t)<h (g t) → h (f u)<h (g u):=by
  intro P h
  have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map flat.1 (Or.inl (rfl:(1:ℝ)=1))).1
  have split(v:E3):‖v‖≤‖P v‖+|inner ℝ v n|:=by
    calc ‖v‖=‖concentrationPlaneInclusion flat.1 (P v)+inner ℝ v n • n‖:=congrArg norm (dec v).symm
         _≤_ := (norm_add_le _ _).trans_eq (by rw [(concentrationPlaneProjection_properties flat.1).2.2.2,norm_smul,flat.1,mul_one,Real.norm_eq_abs])
  obtain ⟨B,bp,d,dp,uni⟩:=two_connected_continuous_spatial_lifts_on_one_nonflat_actual_primary_leaf_with_the_same_projection_and_one_common_mark_agree_if_one_lies_in_the_fixed_shallow_exterior_cone (T:=T) D flat normal P split
  refine ⟨B,bp,d,dp,?_⟩
  intro x xr nf f g all t u lt
  have hf:Continuous (fun v=>h (f v)):=f.continuous.inner continuous_const
  have hg:Continuous (fun v=>h (g v)):=g.continuous.inner continuous_const
  by_contra! ge
  obtain ⟨v,eq⟩:=intermediate_value_univ₂ hf hg lt.le ge
  have same:f v=g v:=by calc
    f v=concentrationPlaneInclusion flat.1 (P (f v))+h (f v) • n:=(dec _).symm
    _ = _:=by rw [(all v).2.2.1,eq];exact dec _
  exact lt.ne (congrArg h (uni x xr nf f g (fun v=>(all v).1) (fun v=>(all v).2.1) (fun v=>(all v).2.2.2) (fun v=>(all v).2.2.1) v same t))
end

end TwoAxisHelicoid.Paper.RecenteredEndLimit
#print axioms TwoAxisHelicoid.Paper.RecenteredEndLimit.two_connected_continuous_spatial_lifts_on_one_nonflat_actual_primary_leaf_with_the_same_projection_and_one_common_mark_agree_if_one_lies_in_the_fixed_shallow_exterior_cone
#print axioms TwoAxisHelicoid.Paper.RecenteredEndLimit.every_equicontinuous_family_of_primary_paths_above_a_fixed_normalized_inner_radius_lifts_jointly_from_a_scale_invariant_cone
#print axioms TwoAxisHelicoid.Paper.RecenteredEndLimit.on_every_genuine_shallow_primary_logarithmic_disk_one_universal_harnack_factor_controls_the_height_on_its_central_fifth_independently_of_its_radius
#print axioms TwoAxisHelicoid.Paper.RecenteredEndLimit.on_every_connected_parameter_set_two_true_nonflat_primary_lifts_with_identical_plane_projection_preserve_the_strict_height_order_of_any_mark_in_a_single_exterior_transverse_cone
