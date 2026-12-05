import TwoAxisHelicoid.PaperAllTimeEquicontinuousNormalizedAnnularPathsAroundANonzeroCentralSingularityAdmitJointlyContinuousSameLeafLiftsWithUniformTwoSidedPhysicalHeightAtEverySmallRadius
import TwoAxisHelicoid.PaperEveryContinuousActualPrimaryLeafLogarithmicSectionWithQuarterTiltOverAnyOpenSetAndAnyPhysicalCenterFormsAnOrderedMinimalGraphPairWithItsHorizontalPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem every_fixed_logarithmic_disk_centered_exactly_at_a_true_low_nonflat_primary_seed_has_a_genuine_same_leaf_section_and_a_positive_minimal_separation_pair_through_that_seed
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)(L:ℝ)(lp:0<L):
    ∃B>0,∃δ>0,∀{n w:E3},w∈D.P → w≠0 → inner ℝ w n=0 → ∀flat:IsFlatBlowdownPlane D.atlas n 0,
      let P:=concentrationPlaneProjection flat.1
      let H:=fun z:E3=>inner ℝ (z-w) n
      ∀{x:E3},∀xr:x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (inner ℝ x n) →
      ∀b:ℂ,P (x-w)=Complex.exp b → B*Real.exp b.re<‖w‖ → H x∈Ioo (0:ℝ) (δ*Real.exp b.re) →
      letI:=D.atlas.intrinsicLeafTopology xr
      ∃Q:ℂ→IntrinsicBlowdownLeaf D.atlas x,(Q b).position=x ∧ ContinuousOn Q (ball b L) ∧
        (∀z∈ball b L,P ((Q z).position-w)=Complex.exp z) ∧
        CMLogSeparationPair (fun _=>0) (fun z=>H (Q z).position) (ball b L):=by
  classical
  let T:=closedBall (0:ℂ) L
  let Z:=fun z:unitInterval×T=>Complex.exp ((L:ℂ)+(z.1.val:ℂ)*z.2.val)
  have zc:Continuous Z:=by dsimp only [Z];fun_prop
  obtain ⟨c,cp,family⟩:=every_time_equicontinuous_family_of_normalized_paths_in_a_bounded_annulus_around_a_true_nonzero_central_singularity_has_a_jointly_continuous_two_sided_height_controlled_lift_on_the_same_nonflat_primary_leaf_at_every_small_radius (T:=T) D
  obtain ⟨τ,τp,time⟩:=Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous zc) c cp
  obtain ⟨A,Ap,δ,dp,total⟩:=family τ τp
  let E:=Real.exp L
  have Ep:0<E:=Real.exp_pos _
  have E1:1≤E:=Real.one_le_exp lp.le
  refine ⟨8*(E+1),by positivity,δ/E,div_pos dp Ep,?_⟩
  intro n w ws nz plane flat P H x xr gap b pr small low
  let _:=D.atlas.intrinsicLeafTopology xr
  let σ:=Real.exp (b.re-L)
  have sp:0<σ:=Real.exp_pos _
  have sigma:σ=Real.exp b.re/E:=Real.exp_sub _ _
  have identity:σ*E=Real.exp b.re:=by rw [sigma,div_mul_cancel₀ _ Ep.ne']
  have one:σ≤Real.exp b.re:=by rw [←identity];exact le_mul_of_one_le_right sp.le E1
  have big:σ*(Real.exp (2*L)+1)<‖w‖/8:=by
    have two:Real.exp (2*L)=E*E:=by rw [two_mul,Real.exp_add]
    rw [two,mul_add,←mul_assoc,identity,mul_one]
    nlinarith only [small,one]
  have start:H x∈Ioo (0:ℝ) (δ*σ):=by rw [sigma];exact ⟨low.1,by convert low.2 using 1;ring⟩
  let u:=Complex.exp ((b.im:ℂ)*I)
  have up:‖u‖=1:=by simp [u,Complex.norm_exp]
  let β:C(unitInterval×T,ℂ):=⟨fun p=>u*Z p,continuous_const.mul zc⟩
  let b₀:=u*Complex.exp (L:ℂ)
  have angle(q:T):|q.val.re|≤L:=(Complex.abs_re_le_norm _).trans (by simpa only [T,mem_closedBall,dist_zero_right] using q.property)
  have bounds(t:unitInterval)(q:T):0≤L+t.val*q.val.re ∧ L+t.val*q.val.re≤2*L:=by
    have l: t.val*(-L)≤t.val*q.val.re:=mul_le_mul_of_nonneg_left (abs_le.mp (angle q)).1 t.property.1
    have h:t.val*q.val.re≤t.val*L:=mul_le_mul_of_nonneg_left (abs_le.mp (angle q)).2 t.property.1
    constructor <;> nlinarith only [l,h,mul_le_of_le_one_left lp.le t.property.2]
  have scale:Complex.exp b=σ • b₀:=by
    rw [Complex.real_smul]
    have re:(σ:ℂ)=Complex.exp ((b.re-L:ℝ):ℂ):=Complex.ofReal_exp _
    rw [re,←mul_assoc,←Complex.exp_add,←Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp
  obtain ⟨F,at0,static,law⟩:=total ws nz plane flat (Real.exp (2*L)) σ sp big β b₀ (fun q=>by simp [β,Z,b₀])
    (fun t q=>by
      change 1≤‖u*Complex.exp ((L:ℂ)+(t.val:ℂ)*q.val)‖ ∧ ‖u*Complex.exp ((L:ℂ)+(t.val:ℂ)*q.val)‖≤_
      simp only [norm_mul,up,one_mul,Complex.norm_exp,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      exact ⟨Real.one_le_exp (bounds t q).1,Real.exp_le_exp.mpr (bounds t q).2⟩)
    (fun q t v near=>by
      change dist (u*Z (t,q)) (u*Z (v,q))<c
      rw [dist_eq_norm,←mul_sub,norm_mul,up,one_mul,←dist_eq_norm]
      exact time (by simpa only [dist_prod_same_right] using near))
    x xr gap (pr.trans scale) start
  obtain ⟨N,nc,nu,no⟩:=punctured_minimal_immersion_continuous_unit_normal s.topologicalType s.smooth s.immersion s.minimal
  obtain ⟨single,_,_⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside N nc nu no flat xr gap
  have emb:=D.atlas.single_leaf_position_isEmbedding D.finer xr (fun v hv=>D.regular v hv.2) D.hits N nc nu no single
  let f:C(T,IntrinsicBlowdownLeaf D.atlas x):=⟨fun q=>⟨F (1,q),(law 1 q).1⟩,emb.continuous_iff.mpr (F.continuous.comp (continuous_const.prodMk continuous_id))⟩
  let Q:=fun z:ℂ=>if hz:z-b∈T then f ⟨z-b,hz⟩ else ⟨x,D.atlas.mem_leaf_self _⟩
  have valid(z:ℂ)(hz:z∈ball b L):z-b∈T:=by simpa only [T,mem_closedBall,dist_zero_right,←dist_eq_norm] using (mem_ball.mp hz).le
  have qeq(z:ℂ)(hz:z∈ball b L):Q z=f ⟨z-b,valid z hz⟩:=dite_eq_left _
  have through:(Q b).position=x:=by
    rw [qeq b (mem_ball_self lp)]
    exact static _ (fun t=>by simp [β,Z,b₀]) 1
  have con:ContinuousOn Q (ball b L):=by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (f.continuous.comp (Continuous.subtype_mk (continuous_subtype_val.sub continuous_const) (fun q:ball b L=>valid q q.property))).congr (fun z=>(qeq _ z.property).symm)
  have inv(z:ℂ)(hz:z∈ball b L):P ((Q z).position-w)=Complex.exp z:=by
    rw [qeq z hz]
    refine (law 1 ⟨z-b,valid z hz⟩).2.1.trans ?_
    change σ • (u*Complex.exp ((L:ℂ)+((1:unitInterval).val:ℂ)*(z-b)))=Complex.exp z
    rw [show ((1:unitInterval).val:ℂ)=1 by norm_num,one_mul,Complex.exp_add,←mul_assoc]
    change σ • (b₀*Complex.exp (z-b))=_
    rw [←smul_mul_assoc,←scale,←Complex.exp_add];congr 1;abel
  refine ⟨Q,through,con,inv,?_⟩
  apply D.atlas.the_positive_height_of_a_continuous_actual_leaf_section_in_exponential_plane_coordinates_at_any_physical_center_forms_an_ordered_minimal_logarithmic_pair_with_zero xr flat.1 w isOpen_ball Q con inv
  · intro z hz
    rw [qeq z hz]
    exact (div_pos low.1 Ap).trans_le (law 1 ⟨z-b,valid z hz⟩).2.2.1
  · intro z hz
    rw [qeq z hz]
    exact (law 1 ⟨z-b,valid z hz⟩).2.2.2.2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_fixed_logarithmic_disk_centered_exactly_at_a_true_low_nonflat_primary_seed_has_a_genuine_same_leaf_section_and_a_positive_minimal_separation_pair_through_that_seed
