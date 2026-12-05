import TwoAxisHelicoid.PaperEveryNormalizedAnnularPathAboutANonzeroFirstMergerSingularityLiftsOnTheSamePositivePrimaryLeafWithUniformTwoSidedHeightControlAtEverySmallPhysicalRadius
import TwoAxisHelicoid.PaperEveryContinuousMaterialSectionOfAPlanarProjectionOnAnOpenDomainIsAnOpenEmbeddingAndItsEntireImageIsATrueLocalHomeomorphismRegionForTheProjection
import TwoAxisHelicoid.PaperArbitraryPointwiseChosenControlledLiftsGlueIntoOneOriginalMaterialFamily
import TwoAxisHelicoid.PaperOneRegularPhysicalLiftForcesUniquenessOnTheEntireConnectedParameterSet
import TwoAxisHelicoid.PaperEveryActualSingleLeafThroughANonflatHeightHasAGlobalEmbeddedHarmonicConformalUnitDiskParameter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem every_time_equicontinuous_family_of_normalized_paths_in_a_bounded_annulus_around_a_true_nonzero_central_singularity_has_a_jointly_continuous_two_sided_height_controlled_lift_on_the_same_nonflat_primary_leaf_at_every_small_radius
    {T:Type*}[TopologicalSpace T]{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a):
    ∃c>0,∀τ>0,∃A>0,∃δ>0,∀{n w:E3},w∈D.P → w≠0 → inner ℝ w n=0 →
      ∀flat:IsFlatBlowdownPlane D.atlas n 0,
      let P:=concentrationPlaneProjection flat.1
      let H:=fun z:E3=>inner ℝ (z-w) n
      ∀M σ:ℝ,0<σ → σ*(M+1)<‖w‖/8 →
      ∀β:C(unitInterval×T,ℂ),∀b:ℂ,(∀z,β (0,z)=b) → (∀t z,1≤‖β (t,z)‖ ∧ ‖β (t,z)‖≤M) →
      (∀z,∀t u:unitInterval,dist t u<τ → dist (β (t,z)) (β (u,z))<c) →
      ∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (inner ℝ x n) →
      P (x-w)=σ • b → H x∈Ioo (0:ℝ) (δ*σ) →
      ∃G:C(unitInterval×T,E3),(∀z,G (0,z)=x) ∧ (∀z,(∀t,β (t,z)=b) → ∀t,G (t,z)=x) ∧ ∀t z,G (t,z)∈D.atlas.leaf x ∧
        P (G (t,z)-w)=σ • β (t,z) ∧ H x/A≤H (G (t,z)) ∧ H (G (t,z))≤A*H x ∧
        ∀v∈D.atlas.tangentPlane (G (t,z)),|inner ℝ (coordinateToEuclidean v) n|≤‖coordinateToEuclidean v‖/4:=by
  classical
  obtain ⟨η,ep,r,rp,B,bp,chart⟩:=every_positive_sufficiently_shallow_primary_leaf_seed_near_one_nonzero_true_singularity_has_a_same_leaf_graph_of_proportional_radius_with_two_sided_height_and_small_tangent_slope D
  obtain ⟨c,cp,paths⟩:=any_fixed_time_modulus_for_normalized_annular_paths_around_a_nonzero_central_singularity_gives_proportional_two_sided_height_control_for_actual_lifts_at_every_sufficiently_small_radius D
  refine ⟨c,cp,?_⟩
  intro τ τp
  obtain ⟨A,Ap,δ,dp,paths⟩:=paths τ τp
  let ρ:=min η 1
  have ρp:0<ρ:=lt_min ep zero_lt_one
  refine ⟨A,Ap,min δ (ρ/A),lt_min dp (div_pos ρp Ap),?_⟩
  intro n w ws nz plane flat P H M σ sp far β b β0 dims modulus x xr gap start small
  have atw:IsFlatBlowdownPlane D.atlas n (inner ℝ w n):=plane ▸ flat
  obtain ⟨j,Z,_,_⟩:=every_leaf_through_a_nonflat_height_of_an_arbitrary_original_blowdown_is_an_embedded_harmonic_conformal_unit_disk_in_three_space s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat xr gap
  let J:ℂ≃ₜ(D.atlas.leaf x):=cm1BallHomeomorphComplex.symm.trans j
  let X:=fun z:ℂ=>(J z:E3)
  have xc:Continuous X:=continuous_subtype_val.comp J.continuous
  let proj:=fun z:ℂ=>P (X z-w)
  let h:=fun z:ℂ=>H (X z)
  let d:=fun z:ℂ=>dist (X z) w
  have hc:Continuous h:=(xc.sub continuous_const).inner continuous_const
  have dc:Continuous d:=xc.dist continuous_const
  let V:Set ℂ:={q|0<h q ∧ h q<η*d q ∧ d q<‖w‖/8}
  have vo:IsOpen V:=(isOpen_lt continuous_const hc).inter ((isOpen_lt hc (continuous_const.mul dc)).inter (isOpen_lt dc continuous_const))
  have loc:IsLocalHomeomorphOn proj V:=by
    apply IsLocalHomeomorphOn.mk
    intro q qv
    have same:D.atlas.leaf (X q)=D.atlas.leaf x:=(D.atlas.leaf_eq_or_disjoint _ _).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) (J q).property
    obtain ⟨F,inv,center,good⟩:=chart ws nz atw (X q) (D.atlas.leaf_subset_regular xr (J q).property) qv.2.2 qv.1 qv.2.1
    let U:=ball (proj q) (r*d q)
    let f:=fun z:U=>J.symm ⟨F z,same ▸ (good z).1⟩
    have fc:Continuous f:=J.symm.continuous.comp (F.continuous.subtype_mk _)
    have pos:0<r*d q:=mul_pos rp ((dist_pos.mpr fun e=>by have p:=qv.1;change 0< inner ℝ (X q-w) n at p;rw [e,sub_self,inner_zero_left] at p;exact lt_irrefl _ p))
    let v:U:=⟨proj q,mem_ball_self pos⟩
    have atf(z:U):X (f z)=F z:=congrArg Subtype.val (J.apply_symm_apply _)
    have sec(z:U):proj (f z)=z.val:=by change P (X (f z)-w)=_;rw [atf];exact inv z
    obtain ⟨_,e,src,_,eq,_⟩:=every_continuous_material_right_inverse_on_a_nonempty_open_plane_domain_is_an_open_chart_for_the_original_projection_on_its_entire_image isOpen_ball ⟨v.val,v.property⟩ proj f fc sec
    refine ⟨e,src ▸ ⟨v,?_⟩,eq⟩
    apply J.injective
    apply Subtype.ext
    exact (atf v).trans (center v rfl)
  let G₀:C(unitInterval×T,ℂ):=⟨fun v=>σ • β v,(continuous_const (y:=σ)).smul β.continuous⟩
  let p:=J.symm ⟨x,D.atlas.mem_leaf_self _⟩
  have px:X p=x:=congrArg Subtype.val (J.apply_symm_apply _)
  have lim:A*H x<ρ*σ:=by
    have h₀:=small.2.trans_le (mul_le_mul_of_nonneg_right (min_le_right δ (ρ/A)) sp.le)
    have h₁:H x<(ρ*σ)/A:=by linarith only [h₀,show (ρ/A)*σ=(ρ*σ)/A by ring]
    simpa only [mul_comm A] using (lt_div_iff₀ Ap).mp h₁
  obtain ⟨F,origin,cover⟩:=independently_chosen_controlled_physical_lifts_give_a_continuous_family proj vo loc G₀ (fun _=>p) continuous_const (fun _ _ q=>H x/A≤h q ∧ h q≤A*H x) (by
    intro z
    let path:C(unitInterval,ℂ):=⟨fun t=>β (t,z),β.continuous.comp (continuous_id.prodMk continuous_const)⟩
    obtain ⟨γ,g0,all⟩:=paths ws nz atw M σ sp far path (fun t=>dims t z) (modulus z) x xr (by change P (x-w)=σ • β (0,z);rw [β0];exact start) ⟨small.1,small.2.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) sp.le)⟩
    let l:C(unitInterval,ℂ):=⟨fun t=>J.symm ⟨γ t,(all t).1⟩,J.symm.continuous.comp (γ.continuous.subtype_mk _)⟩
    have atL(t:unitInterval):X (l t)=γ t:=congrArg Subtype.val (J.apply_symm_apply _)
    refine ⟨l,?_,?_⟩
    · apply J.injective;apply Subtype.ext;exact (atL 0).trans (g0.trans px.symm)
    · intro t
      have e:=all t
      have pr:proj (l t)=G₀ (t,z):=by change P (X (l t)-w)=_;rw [atL];exact e.2.1
      have estimate:H x/A≤h (l t) ∧ h (l t)≤A*H x:=by dsimp only [h];rw [atL];exact e.2.2
      have pos:0<h (l t):=(div_pos small.1 Ap).trans_le estimate.1
      have sh:h (l t)<ρ*σ:=estimate.2.trans_lt lim
      have norm:‖P (X (l t)-w)‖=σ*‖β (t,z)‖:=by change ‖proj (l t)‖=_;rw [pr];change ‖σ • β (t,z)‖=_;rw [norm_smul,Real.norm_of_nonneg sp.le]
      have lower:σ≤d (l t):=by
        have v:=mul_le_mul_of_nonneg_left (dims t z).1 sp.le
        have v2:=((concentrationPlaneProjection_properties flat.1).2.2.1 (X (l t)-w))
        change ‖P (X (l t)-w)‖≤‖X (l t)-w‖ at v2
        rw [norm] at v2
        simpa only [mul_one,d,dist_eq_norm] using v.trans v2
      have upper:d (l t)<‖w‖/8:=by
        have q:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 (X (l t)-w) 0
        change dist (X (l t)-w) 0≤dist (P (X (l t)-w)) (P 0)+|inner ℝ n (X (l t)-w)-inner ℝ n 0| at q
        rw [map_zero,inner_zero_right,sub_zero,dist_zero_right,dist_zero_right,show inner ℝ n (X (l t)-w)=h (l t) from real_inner_comm _ _,abs_of_pos pos,norm] at q
        change ‖X (l t)-w‖<_
        nlinarith only [q,mul_le_mul_of_nonneg_left (dims t z).2 sp.le,mul_le_mul_of_nonneg_right (min_le_right η (1:ℝ)) sp.le,sh,far]
      exact ⟨⟨pos,sh.trans_le ((mul_le_mul_of_nonneg_right (min_le_left _ _) sp.le).trans (mul_le_mul_of_nonneg_left lower ep.le)),upper⟩,pr,estimate⟩)
  let G:C(unitInterval×T,E3):=⟨X ∘ F,xc.comp F.continuous⟩
  refine ⟨G,fun z=>(congrArg X (origin z)).trans px,?_,?_⟩
  · intro z still t
    let curve:C(unitInterval,ℂ):=⟨fun t=>F (t,z),F.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have eq:=one_regular_lift_determines_every_other_lift_on_a_connected_parameter_space proj loc curve (ContinuousMap.const _ p) (fun t=>(cover t z).1) (fun t=>by
      change proj (F (t,z))=proj p
      rw [(cover t z).2.1]
      change σ • β (t,z)=P (X p-w)
      rw [still,px,start]) 0 (origin z)
    exact (congrArg X (eq t)).trans px
  intro t z
  have v:=cover t z
  let y:=X (F (t,z))
  have yl:y∈D.atlas.leaf x:=(J (F (t,z))).property
  refine ⟨yl,v.2.1,v.2.2.1,v.2.2.2,?_⟩
  obtain ⟨K,_,atBase,data⟩:=chart ws nz atw y (D.atlas.leaf_subset_regular xr yl) v.1.2.2 v.1.1 v.1.2.1
  have ne:y≠w:=by intro eq;have p:=v.1.1;change 0< inner ℝ (y-w) n at p;rw [eq,sub_self,inner_zero_left] at p;exact lt_irrefl _ p
  let b:ball (P (y-w)) (r*dist y w):=⟨_,mem_ball_self (mul_pos rp (dist_pos.mpr ne))⟩
  have cap:=(data b).2.2.2.2
  rw [atBase b rfl] at cap
  exact fun v hv=>(cap v hv).2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_time_equicontinuous_family_of_normalized_paths_in_a_bounded_annulus_around_a_true_nonzero_central_singularity_has_a_jointly_continuous_two_sided_height_controlled_lift_on_the_same_nonflat_primary_leaf_at_every_small_radius
