import TwoAxisHelicoid.PaperEverySufficientlyShallowNonflatExteriorPrimarySeedStartsOneActualInfiniteRadialLogarithmicStripOfEveryPrescribedFiniteAngularWidthWithSquareRootHeightGrowth
import TwoAxisHelicoid.PaperTwoContinuousSpatialLiftsOnTheSameActualNonflatPrimaryLeafAgreeOnAnyConnectedDomainIfOneStaysInTheShallowExteriorConeAndTheyMeetOnce
set_option maxHeartbeats 1250000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem every_continuous_family_of_shallow_exterior_points_on_one_nonflat_primary_leaf_has_one_joint_continuous_outward_radial_lift_at_all_radii_with_square_root_height_control_with_constants_independent_of_parameter_space
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃C:ℝ,0<C ∧ ∃B>0,∃d>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (h x) →
      ∀{T:Type*}[TopologicalSpace T],∀p:C(T,E3),(∀v,p v∈D.atlas.leaf x ∧ B<‖P (p v)‖ ∧ h (p v)∈Ioo (0:ℝ) (d*‖P (p v)‖)) →
      ∃F:C(Ici (0:ℝ)×T,E3),(∀v,F (⟨(0:ℝ),show (0:ℝ)≤0 from le_rfl⟩,v)=p v) ∧
        ∀u v,F (u,v)∈D.atlas.leaf x ∧ P (F (u,v))=(Real.exp u.val:ℂ)*P (p v) ∧
          h (F (u,v))∈Ioc (0:ℝ) (C*Real.exp (u.val/2)*h (p v)) := by
  classical
  intro P h
  obtain ⟨C,cp,R,_,d,dp,strip⟩:=every_sufficiently_shallow_nonflat_primary_seed_starts_one_joint_actual_leaf_section_on_the_entire_infinite_exterior_logarithmic_strip_of_any_prescribed_finite_angular_width_with_square_root_height_growth D flat normal (V:=1) (by norm_num)
  obtain ⟨S,sp,κ,κp,quarter⟩:=in_one_fixed_exterior_cone_the_true_tangent_planes_of_every_regular_primary_point_make_at_most_quarter_tilt_with_the_actual_flat_level D flat
  refine ⟨C,cp,max R S,sp.trans_le (le_max_right _ _),min d (κ/C),lt_min dp (div_pos κp cp),?_⟩
  intro x xr nf T _ p marks
  let half:=Ici (0:ℝ)
  let zero:half:=⟨0,show (0:ℝ)≤0 from le_rfl⟩
  let zeroA:Icc (-(1:ℝ)) 1:=⟨0,by norm_num⟩
  obtain ⟨nc,nu,no⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let N:=fun q:s.carrier=>ν (coordinateToEuclidean (s.position q))
  obtain ⟨single,_,_⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside N nc nu no flat xr nf
  let M:=IntrinsicBlowdownLeaf D.atlas x
  let _:=D.atlas.intrinsicLeafTopology xr
  let _:=D.atlas.intrinsicLeaf_hausdorff xr
  let X:=IntrinsicBlowdownLeaf.position (A:=D.atlas) (x:=x)
  have emb:=D.atlas.single_leaf_position_isEmbedding D.finer xr (fun q hq=>D.regular q hq.2) D.hits N nc nu no single
  have pn:∀v,‖P v‖≤‖v‖:=(concentrationPlaneProjection_properties flat.1).2.2.1
  have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map flat.1 (Or.inl (rfl:(1:ℝ)=1))).1
  have split(v:E3):‖v‖≤‖P v‖+|inner ℝ v n|:=by
    calc ‖v‖=‖concentrationPlaneInclusion flat.1 (P v)+inner ℝ v n • n‖:=congrArg norm (dec v).symm
         _≤_ := (norm_add_le _ _).trans_eq (by rw [(concentrationPlaneProjection_properties flat.1).2.2.2,norm_smul,flat.1,mul_one,Real.norm_eq_abs])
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
  have ray(v:T):∃g:C(half,M),X (g zero)=p v ∧ ∀u:half,g u∈V ∧ P (X (g u))=(Real.exp u.val:ℂ)*P (p v) ∧ h (X (g u))∈Ioc (0:ℝ) (C*Real.exp (u.val/2)*h (p v)):=by
    obtain ⟨leaf,large,pos,low⟩:=marks v
    have nf':¬IsFlatBlowdownPlane D.atlas n (h (p v)):=by
      intro fq
      by_cases e:h x=h (p v)
      · exact nf (by rwa [e])
      · rcases a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside fq xr e with up|dn
        · exact (lt_irrefl _) (up _ leaf)
        · exact (lt_irrefl _) (dn _ leaf)
    obtain ⟨F,center,all⟩:=strip (p v) (D.atlas.leaf_subset_regular xr leaf) ((le_max_left _ _).trans_lt large) nf' ⟨pos,low.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))⟩
    have eq:D.atlas.leaf (p v)=D.atlas.leaf x:=(D.atlas.leaf_eq_or_disjoint _ _).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) leaf
    let g:half→M:=fun u=>⟨F (u,zeroA),eq ▸ (all (u,zeroA)).1⟩
    have cg:Continuous g:=emb.continuous_iff.mpr (F.continuous.comp (continuous_id.prodMk continuous_const))
    refine ⟨⟨g,cg⟩,center,?_⟩
    intro u
    obtain ⟨_,pr,ps,up⟩:=all (u,zeroA)
    have pe:P (X (g u))=(Real.exp u.val:ℂ)*P (p v):=by simpa [g,zeroA,Complex.ofReal_exp] using pr
    have normp:‖P (X (g u))‖=Real.exp u.val*‖P (p v)‖:=by rw [pe,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    have bound:‖P (p v)‖≤‖X (g u)‖:=by
      apply le_trans _ (pn _)
      rw [normp];exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr u.property)
    have small:C*h (p v)<κ*‖P (p v)‖:=by
      have init:=low.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg (P (p v))))
      rw [show (κ/C)*‖P (p v)‖=κ*‖P (p v)‖/C by ring] at init
      simpa only [mul_comm C] using (lt_div_iff₀ cp).mp init
    refine ⟨⟨((le_max_right _ _).trans_lt large).trans_le bound,?_⟩,pe,ps,up⟩
    change |h (X (g u))|<κ*‖X (g u)‖
    rw [abs_of_pos (show 0<h (X (g u)) from ps)]
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (pn _) κp.le)
    rw [normp]
    calc h (X (g u)) ≤ _ :=up
         _ ≤ C*Real.exp u.val*h (p v) :=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (half_le_self u.property)) cp.le) pos.le
         _ = (C*h (p v))*Real.exp u.val :=by ring
         _ < (κ*‖P (p v)‖)*Real.exp u.val :=mul_lt_mul_of_pos_right small (Real.exp_pos _)
         _ = _ :=by ring
  choose g center all using ray
  let time:unitInterval×(half×T)→half:=fun u=>⟨u.1.val*u.2.1.val,mul_nonneg u.1.property.1 u.2.1.property⟩
  have ct:Continuous time:=Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))) _
  let β:C(unitInterval×(half×T),ℂ):=⟨fun u=>(Real.exp (time u).val:ℂ)*P (p u.2.2),(Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_subtype_val.comp ct))).mul (P.continuous.comp (p.continuous.comp (continuous_snd.comp continuous_snd)))⟩
  let base:half×T→M:=fun q=>⟨p q.2,(marks q.2).1⟩
  have cb:Continuous base:=emb.continuous_iff.mpr (p.continuous.comp continuous_snd)
  let good:=fun (q:half×T)(t:unitInterval)(z:M)=>h (X z)∈Ioc (0:ℝ) (C*Real.exp ((time (t,q)).val/2)*h (p q.2))
  obtain ⟨G,start,info⟩:=independently_chosen_controlled_physical_lifts_give_a_continuous_family _ op loc β base cb good (by
    intro q
    let f:C(unitInterval,M):=⟨fun t=>g q.2 (time (t,q)),(g q.2).continuous.comp (ct.comp (continuous_id.prodMk continuous_const))⟩
    have t0:time (0,q)=zero:=Subtype.ext (zero_mul _)
    exact ⟨f,IntrinsicBlowdownLeaf.ext (by change X (g _ (time (0,q)))=_;rw [t0,center]),fun t=>all q.2 (time (t,q))⟩)
  let F:C(half×T,E3):=⟨fun u=>X (G (1,u)),emb.continuous.comp (G.continuous.comp (continuous_const.prodMk continuous_id))⟩
  refine ⟨F,?_,?_⟩
  · intro v
    have same:∀i:unitInterval,β (i,(zero,v))=P (p v):=by intro i;simp [β,time,zero]
    let cv:C(unitInterval,M):=⟨fun t=>G (t,(zero,v)),G.continuous.comp (continuous_id.prodMk continuous_const)⟩
    exact congrArg X (one_regular_lift_determines_every_other_lift_on_a_connected_parameter_space _ loc cv (ContinuousMap.const _ (base (zero,v))) (fun t=>(info t (zero,v)).1) (fun t=>((info t (zero,v)).2.1).trans (same t)) 0 (start _) 1)
  · intro u v
    have tm:time (1,(u,v))=u:=Subtype.ext (one_mul _)
    have pe:= (info 1 (u,v)).2.1
    change P (F (u,v))=(Real.exp (time (1,(u,v))).val:ℂ)*P (p v) at pe
    have hi:= (info 1 (u,v)).2.2
    change h (F (u,v))∈Ioc (0:ℝ) (C*Real.exp ((time (1,(u,v))).val/2)*h (p v)) at hi
    rw [tm] at pe hi
    exact ⟨(G (1,(u,v))).mem_leaf,pe,hi⟩
theorem every_continuous_family_of_shallow_exterior_points_on_one_nonflat_primary_leaf_has_one_joint_continuous_outward_radial_lift_at_all_radii_with_square_root_height_control
    {T:Type*}[TopologicalSpace T]{s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃C:ℝ,0<C ∧ ∃B>0,∃d>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (h x) →
      ∀p:C(T,E3),(∀v,p v∈D.atlas.leaf x ∧ B<‖P (p v)‖ ∧ h (p v)∈Ioo (0:ℝ) (d*‖P (p v)‖)) →
      ∃F:C(Ici (0:ℝ)×T,E3),(∀v,F (⟨(0:ℝ),show (0:ℝ)≤0 from le_rfl⟩,v)=p v) ∧
        ∀u v,F (u,v)∈D.atlas.leaf x ∧ P (F (u,v))=(Real.exp u.val:ℂ)*P (p v) ∧
          h (F (u,v))∈Ioc (0:ℝ) (C*Real.exp (u.val/2)*h (p v)) := by
  obtain ⟨C,cp,B,bp,d,dp,all⟩:=every_continuous_family_of_shallow_exterior_points_on_one_nonflat_primary_leaf_has_one_joint_continuous_outward_radial_lift_at_all_radii_with_square_root_height_control_with_constants_independent_of_parameter_space D flat normal
  exact ⟨C,cp,B,bp,d,dp,fun x xr nf p=>all x xr nf p⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_continuous_family_of_shallow_exterior_points_on_one_nonflat_primary_leaf_has_one_joint_continuous_outward_radial_lift_at_all_radii_with_square_root_height_control
#print axioms TwoAxisHelicoid.Paper.every_continuous_family_of_shallow_exterior_points_on_one_nonflat_primary_leaf_has_one_joint_continuous_outward_radial_lift_at_all_radii_with_square_root_height_control_with_constants_independent_of_parameter_space
