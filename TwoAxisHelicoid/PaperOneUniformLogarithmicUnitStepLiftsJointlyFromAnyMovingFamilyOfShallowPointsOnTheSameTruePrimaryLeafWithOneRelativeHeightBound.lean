import TwoAxisHelicoid.PaperEveryContinuousFamilyOfSufficientlyShallowExteriorSeedsOnOneActualNonflatPrimaryLeafFlowsJointlyAlongAllOutwardRaysWithRelativeSquareRootHeightControl
import TwoAxisHelicoid.PaperEveryFiniteLogarithmicWindowAboutTheOriginIncludingInwardAndOutwardTravelHasAnActualJointSameLeafGraphThroughEverySufficientlyShallowExteriorSeed
set_option maxHeartbeats 950000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem each_uniform_logarithmic_unit_step_through_moving_shallow_marks_on_one_nonflat_primary_leaf_has_a_joint_continuous_endpoint_with_one_relative_height_bound
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃A≥(1:ℝ),∃B>0,∃d>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (h x) →
      ∀{T:Type*}[TopologicalSpace T],∀p:C(T,E3),∀v:C(T,ℂ),(∀t,‖v t‖≤1) →
      (∀t,p t∈D.atlas.leaf x ∧ B<‖P (p t)‖ ∧ h (p t)∈Ioo (0:ℝ) (d*‖P (p t)‖)) →
      ∃q:C(T,E3),(∀t,v t=0 → q t=p t) ∧ ∀t,q t∈D.atlas.leaf x ∧ P (q t)=Complex.exp (v t)*P (p t) ∧
        h (q t)∈Ioc (0:ℝ) (A*h (p t)):=by
  intro P h
  have pn:∀v,‖P v‖≤‖v‖:=(concentrationPlaneProjection_properties flat.1).2.2.1
  have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map flat.1 (Or.inl (rfl:(1:ℝ)=1))).1
  have split(v:E3):‖v‖≤‖P v‖+|inner ℝ v n|:=by
    calc ‖v‖=‖concentrationPlaneInclusion flat.1 (P v)+inner ℝ v n • n‖:=congrArg norm (dec v).symm
         _≤_ := (norm_add_le _ _).trans_eq (by rw [(concentrationPlaneProjection_properties flat.1).2.2.2,norm_smul,flat.1,mul_one,Real.norm_eq_abs])
  let K:=closedBall (0:ℂ) 1
  have left(z:ℂ)(hz:z∈K): -(1:ℝ)≤z.re:=by
    have norm:‖z‖≤1:=by simpa only [K,mem_closedBall,dist_zero_right] using hz
    linarith only [abs_le.mp ((Complex.abs_re_le_norm z).trans norm)]
  obtain ⟨R,_,A,a1,δ,δp,disk⟩:=every_compact_logarithmic_window_with_bounded_inward_travel_has_a_joint_actual_primary_leaf_section_with_uniform_relative_height_through_each_shallow_nonflat_seed D flat normal P pn split K (isCompact_closedBall _ _) (show (0:ℝ)≤1 by norm_num) left
  obtain ⟨S,sp,κ,κp,quarter⟩:=in_one_fixed_exterior_cone_the_true_tangent_planes_of_every_regular_primary_point_make_at_most_quarter_tilt_with_the_actual_flat_level D flat
  let b:=Real.exp (-1)
  have bp:0<b:=Real.exp_pos _
  have ap:0<A:=zero_lt_one.trans_le a1
  refine ⟨A,a1,max R (S/b),(div_pos sp bp).trans_le (le_max_right _ _),min δ (κ*b/A),lt_min δp (div_pos (mul_pos κp bp) ap),?_⟩
  intro x xr nf T _ p v size marks
  obtain ⟨nc,nu,no⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let N:=fun q:s.carrier=>ν (coordinateToEuclidean (s.position q))
  obtain ⟨single,_,_⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside N nc nu no flat xr nf
  let M:=IntrinsicBlowdownLeaf D.atlas x
  let _:=D.atlas.intrinsicLeafTopology xr
  let _:=D.atlas.intrinsicLeaf_hausdorff xr
  let X:=IntrinsicBlowdownLeaf.position (A:=D.atlas) (x:=x)
  have emb:=D.atlas.single_leaf_position_isEmbedding D.finer xr (fun q hq=>D.regular q hq.2) D.hits N nc nu no single
  let V:Set M:={q | S<‖X q‖ ∧ |h (X q)|<κ*‖X q‖}
  have op:IsOpen V:=(isOpen_lt continuous_const emb.continuous.norm).inter (isOpen_lt (emb.continuous.inner continuous_const).abs (continuous_const.mul emb.continuous.norm))
  have loc:IsLocalHomeomorphOn (fun q:M=>P (X q)) V:=by
    apply D.atlas.intrinsic_transverse_projection_locally_homeomorphic xr
    intro q qv v vt kill
    let u:=coordinateToEuclidean v
    have lo:‖u‖≤|inner ℝ u n|:=by simpa only [show P u=0 from kill,norm_zero,zero_add] using split u
    have hi:=quarter (X q) (D.atlas.leaf_subset_regular xr q.mem_leaf) qv.1 qv.2 v vt
    have uz:‖u‖=0:=by linarith only [lo,show |inner ℝ u n|≤‖u‖/4 from hi,norm_nonneg u]
    simpa only [u,surfaceCartesian_toEuclidean,map_zero] using congrArg surfaceCartesianEquiv (norm_eq_zero.mp uz)
  let β:C(unitInterval×T,ℂ):=⟨fun u=>Complex.exp ((u.1.val:ℂ)*v u.2)*P (p u.2),by fun_prop⟩
  let base:T→M:=fun q=>⟨p q,(marks q).1⟩
  have cb:Continuous base:=emb.continuous_iff.mpr p.continuous
  let good:=fun (q:T)(_t:unitInterval)(z:M)=>h (X z)∈Ioc (0:ℝ) (A*h (p q))
  obtain ⟨G,start,info⟩:=independently_chosen_controlled_physical_lifts_give_a_continuous_family _ op loc β base cb good (by
    intro q
    obtain ⟨leaf,large,pos,low⟩:=marks q
    have nf':¬IsFlatBlowdownPlane D.atlas n (h (p q)):=by
      intro fq
      by_cases e:h x=h (p q)
      · exact nf (by rwa [e])
      · rcases a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside fq xr e with up|dn
        · exact (lt_irrefl _) (up _ leaf)
        · exact (lt_irrefl _) (dn _ leaf)
    obtain ⟨F,center,all⟩:=disk (p q) (D.atlas.leaf_subset_regular xr leaf) ((le_max_left _ _).trans_lt large) nf' ⟨pos,low.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))⟩
    have eq:D.atlas.leaf (p q)=D.atlas.leaf x:=(D.atlas.leaf_eq_or_disjoint _ _).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) leaf
    let r:unitInterval→K:=fun t=>⟨((t.val:ℂ)*v q),by
      rw [mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg t.property.1]
      exact (mul_le_mul t.property.2 (size q) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)⟩
    have cr:Continuous r:=Continuous.subtype_mk (by fun_prop) _
    let f:unitInterval→M:=fun t=>⟨F (r t),eq ▸ (all _).1⟩
    have cf:Continuous f:=emb.continuous_iff.mpr (F.continuous.comp cr)
    have positive:∀z∈D.atlas.leaf (p q),0<h z:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat (D.atlas.leaf_subset_regular xr leaf) pos.ne').resolve_right (fun bad=>pos.asymm (bad _ (D.atlas.mem_leaf_self _)))
    refine ⟨⟨f,cf⟩,IntrinsicBlowdownLeaf.ext (center _ (by simp [r])),?_⟩
    intro t
    obtain ⟨fl,pr,ub⟩:=all (r t)
    have hp:=positive _ fl
    have wide:b*‖P (p q)‖≤‖X (f t)‖:=by
      apply le_trans _ (pn _)
      change b*‖P (p q)‖≤‖P (F (r t))‖
      rw [pr,norm_mul,Complex.norm_exp]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (left _ (r t).property)) (norm_nonneg _)
    have hi:A*h (p q)<κ*(b*‖P (p q)‖):=by
      have m:=low.trans_le (mul_le_mul_of_nonneg_right (min_le_right δ (κ*b/A)) (norm_nonneg (P (p q))))
      rw [show κ*b/A*‖P (p q)‖=κ*(b*‖P (p q)‖)/A by ring] at m
      simpa only [mul_comm A] using (lt_div_iff₀ ap).mp m
    exact ⟨⟨(by simpa only [mul_comm b] using (div_lt_iff₀ bp).mp ((le_max_right _ _).trans_lt large) : S<b*‖P (p q)‖).trans_le wide,(by change |h (X (f t))|<κ*‖X (f t)‖;rw [abs_of_pos (show 0<h (X (f t)) from hp)];exact (ub.trans_lt hi).trans_le (mul_le_mul_of_nonneg_left wide κp.le))⟩,pr,⟨hp,ub⟩⟩)
  let Q:C(T,E3):=⟨fun t=>X (G (1,t)),emb.continuous.comp (G.continuous.comp (continuous_const.prodMk continuous_id))⟩
  refine ⟨Q,?_,?_⟩
  · intro t zero
    let f:C(unitInterval,M):=⟨fun i=>G (i,t),G.continuous.comp (continuous_id.prodMk continuous_const)⟩
    exact congrArg X (one_regular_lift_determines_every_other_lift_on_a_connected_parameter_space _ loc f (ContinuousMap.const _ (base t)) (fun i=>(info i t).1) (fun i=>by change P (X (G (i,t)))=P (p t);rw [(info i t).2.1];simp [β,zero]) 0 (start t) 1)
  · intro t
    exact ⟨(G (1,t)).mem_leaf,by simpa [β,Q] using (info 1 t).2.1,(info 1 t).2.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_uniform_logarithmic_unit_step_through_moving_shallow_marks_on_one_nonflat_primary_leaf_has_a_joint_continuous_endpoint_with_one_relative_height_bound
