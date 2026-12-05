import TwoAxisHelicoid.PaperAllTimeEquicontinuousNormalizedAnnularPathsAroundANonzeroCentralSingularityAdmitJointlyContinuousSameLeafLiftsWithUniformTwoSidedPhysicalHeightAtEverySmallRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem every_finite_logarithmic_wedge_around_a_true_central_singularity_has_one_jointly_continuous_intrinsic_same_leaf_graph_on_the_whole_closed_wedge_at_every_small_physical_radius
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    (L W:ℝ):
    ∃A>0,∃δ>0,∀{n w:E3},w∈D.P → w≠0 → inner ℝ w n=0 → ∀flat:IsFlatBlowdownPlane D.atlas n 0,
      let P:=concentrationPlaneProjection flat.1
      let H:=fun z:E3=>inner ℝ (z-w) n
      ∀σ θ:ℝ,0<σ → σ*(Real.exp L+1)<‖w‖/8 →
      ∀x:E3,∀xr:x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (inner ℝ x n) →
      P (x-w)=σ • Complex.exp ((θ:ℂ)*I) → H x∈Ioo (0:ℝ) (δ*σ) →
      letI:=D.atlas.intrinsicLeafTopology xr
      let Ω:={z:ℂ|z.re∈Icc (Real.log σ) (Real.log σ+L) ∧ z.im∈Icc (θ-W) (θ+W)}
      ∃G:C(Ω,IntrinsicBlowdownLeaf D.atlas x),(∀z:Ω,z.val.re=Real.log σ → z.val.im=θ → (G z).position=x) ∧
        ∀z:Ω,P ((G z).position-w)=Complex.exp z.val ∧ H x/A≤H (G z).position ∧ H (G z).position≤A*H x ∧
          ∀v∈D.atlas.tangentPlane (G z).position,|inner ℝ (coordinateToEuclidean v) n|≤‖coordinateToEuclidean v‖/4:=by
  classical
  let T:=Icc (0:ℝ) L × Icc (-W) W
  let V:=fun q:T=>(q.1.val:ℂ)+(q.2.val:ℂ)*I
  let Z:=fun p:unitInterval×T=>Complex.exp ((p.1.val:ℂ)*V p.2)
  have zc:Continuous Z:=by dsimp only [Z,V,T];fun_prop
  obtain ⟨c,cp,family⟩:=every_time_equicontinuous_family_of_normalized_paths_in_a_bounded_annulus_around_a_true_nonzero_central_singularity_has_a_jointly_continuous_two_sided_height_controlled_lift_on_the_same_nonflat_primary_leaf_at_every_small_radius (T:=T) D
  obtain ⟨τ,τp,time⟩:=Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous zc) c cp
  obtain ⟨A,Ap,δ,dp,total⟩:=family τ τp
  refine ⟨A,Ap,δ,dp,?_⟩
  intro n w ws nz plane flat P H σ θ sp small x xr gap pr low
  let _:=D.atlas.intrinsicLeafTopology xr
  intro Ω
  let u:=Complex.exp ((θ:ℂ)*I)
  have up:‖u‖=1:=by simp [u,Complex.norm_exp]
  let β:C(unitInterval×T,ℂ):=⟨fun p=>u*Z p,continuous_const.mul zc⟩
  have norm(t:unitInterval)(z:T):‖β (t,z)‖=Real.exp (t.val*z.1.val):=by
    change ‖u*Complex.exp ((t.val:ℂ)*V z)‖=_
    rw [norm_mul,up,one_mul,Complex.norm_exp]
    simp [V]
  obtain ⟨F,f0,static,all⟩:=total ws nz plane flat (Real.exp L) σ sp small β u (fun z=>by simp [β,Z]) (fun t z=>by
    rw [norm]
    refine ⟨Real.one_le_exp (mul_nonneg t.property.1 z.1.property.1),Real.exp_le_exp.mpr ?_⟩
    exact (mul_le_of_le_one_left z.1.property.1 t.property.2).trans z.1.property.2) (fun z t b near=>by
      change dist (u*Z (t,z)) (u*Z (b,z))<c
      rw [dist_eq_norm,←mul_sub,norm_mul,up,one_mul,←dist_eq_norm]
      exact time (by simpa only [dist_prod_same_right] using near)) x xr gap pr low
  let K:Ω→T:=fun z=>(⟨z.val.re-Real.log σ,by constructor <;> linarith only [z.property.1.1,z.property.1.2]⟩,⟨z.val.im-θ,by constructor <;> linarith only [z.property.2.1,z.property.2.2]⟩)
  have kc:Continuous K:=by
    apply Continuous.prodMk
    · exact Continuous.subtype_mk ((continuous_re.comp continuous_subtype_val).sub continuous_const) _
    · exact Continuous.subtype_mk ((continuous_im.comp continuous_subtype_val).sub continuous_const) _
  let Y:=fun z:Ω=>F (1,K z)
  have yc:Continuous Y:=F.continuous.comp (continuous_const.prodMk kc)
  obtain ⟨N,nc,nu,no⟩:=punctured_minimal_immersion_continuous_unit_normal s.topologicalType s.smooth s.immersion s.minimal
  obtain ⟨single,_,_⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside N nc nu no flat xr gap
  have emb:=D.atlas.single_leaf_position_isEmbedding D.finer xr (fun v hv=>D.regular v hv.2) D.hits N nc nu no single
  let G:C(Ω,IntrinsicBlowdownLeaf D.atlas x):=⟨fun z=>⟨Y z,(all 1 (K z)).1⟩,emb.continuous_iff.mpr yc⟩
  refine ⟨G,?_,?_⟩
  · intro z re im
    apply static (K z) _ 1
    intro t
    change u*Complex.exp ((t.val:ℂ)*V (K z))=u
    simp [V,K,re,im]
  · intro z
    have v:=all 1 (K z)
    refine ⟨v.2.1.trans ?_,v.2.2.1,v.2.2.2.1,v.2.2.2.2⟩
    change σ • (u*Complex.exp ((1:unitInterval).val*V (K z)))=Complex.exp z.val
    have split:z.val=(Real.log σ:ℂ)+(θ:ℂ)*I+V (K z):=by
      apply Complex.ext <;> simp [K,V]
    rw [show ((1:unitInterval).val:ℂ)=1 by norm_num,one_mul,Complex.real_smul]
    rw [show (σ:ℂ)=Complex.exp (Real.log σ:ℂ) by rw [←Complex.ofReal_exp,Real.exp_log sp]]
    dsimp only [u]
    rw [←mul_assoc,←Complex.exp_add,←Complex.exp_add,←split]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_finite_logarithmic_wedge_around_a_true_central_singularity_has_one_jointly_continuous_intrinsic_same_leaf_graph_on_the_whole_closed_wedge_at_every_small_physical_radius
