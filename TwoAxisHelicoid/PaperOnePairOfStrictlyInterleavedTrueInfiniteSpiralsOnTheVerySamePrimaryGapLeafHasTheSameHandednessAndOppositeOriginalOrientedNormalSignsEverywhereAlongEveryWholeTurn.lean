import TwoAxisHelicoid.PaperAroundAnyRegularCentralFaceLoopTheSkippedInteriorFiberCrossingBelongsToTheSameTruePrimaryLeafAndItsOriginalPhysicalOrientedUnitNormalHasStrictlyOppositeVerticalSignThroughoutTheWholeTurn
import TwoAxisHelicoid.PaperTwoOrderedFamiliesOfCompleteDescendingTurnsStartingFromStrictlyInterleavedFiberSeedsHaveTheSameHandednessAndRemainStrictlyInterleavedAtEveryTimeOfEveryTurn
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff
/-- From every sufficiently low specified seed on a fixed actual leaf one obtains two infinite spirals of that very same leaf winding about a prescribed nonzero singularity. Both descend to the floor in one and the same orientation and are strictly interleaved at every physical angle. The physical continuously oriented normal points in opposite vertical directions along the two full spirals. -/
theorem FirstMergerRawBlowdown.every_low_seed_of_a_fixed_positive_primary_gap_leaf_over_a_regular_round_loop_enclosing_a_nonzero_singularity_begins_two_uniformly_descending_strictly_interleaved_cooriented_infinite_spirals_with_everywhere_opposite_original_normal_signs
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n w:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)(ws:w∈D.P)(nz:w≠0)(wh:inner ℝ w n=0)
    {x:E3}(xr:x∈D.L\D.P)(xp:0 < inner ℝ x n)(gap:∀h∈Ioc (0:ℝ) (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n h):
    let P:=concentrationPlaneProjection flat.1
    let H:=innerSL ℝ n
    let τ(t:unitInterval):Circle:=orientationCircleHomeomorph (t.val:OrientationCircle)
    ∀{R:ℝ}{c:ℂ},‖P w-c‖<R→∀σ:C(Circle,E3),(∀u,σ u∉D.P)→(∀u,H (σ u)=0)→(∀u,P (σ u)=c+R • (u:ℂ))→
    let A:=D.atlas.leaf x∩{v:E3|H v∈Ioo (0:ℝ) (inner ℝ x n)}
    ∃(N:E3→E3)(Ω:TopologicalSpace.Opens ℂ)(e:Ω≃ₜ↥A)(Z:ℂ→E3),
      (∀p:Ω,(e p).val=Z p ∧ N (Z p)=euclideanUnitChartNormal (surfaceCartesianEquiv ∘ Z) p ∧
          ContDiffAt ℝ ∞ Z p ∧ Injective (fderiv ℝ Z p)) ∧ ContinuousOn N A ∧
      ∃d:ℝ,0<d ∧ (∀δ:ℝ,0<δ→∃p∈D.atlas.leaf x,P p=P (σ 1) ∧ H p∈Ioo (0:ℝ) (min δ d)) ∧
      ∀p∈D.atlas.leaf x,P p=P (σ 1)→H p<d→∃(z u:ℕ→E3)(γ χ:ℕ→C(unitInterval,E3)),
        z 0=p ∧ (∀k:ℕ,z k∈D.atlas.leaf x ∧ u k∈D.atlas.leaf x ∧ P (z k)=P (σ 1) ∧ P (u k)=P (σ 1)) ∧
        StrictAnti (H ∘ z) ∧ StrictAnti (H ∘ u) ∧ Tendsto (H ∘ z) atTop (𝓝 0) ∧ Tendsto (H ∘ u) atTop (𝓝 0) ∧
        ((∀i:ℕ,γ i 0=z i ∧ γ i 1=z (i+1) ∧ χ i 0=u i ∧ χ i 1=u (i+1)) ∨
         (∀i:ℕ,γ i 1=z i ∧ γ i 0=z (i+1) ∧ χ i 1=u i ∧ χ i 0=u (i+1))) ∧
        (∀(k:ℕ)(t:unitInterval),γ k t∈D.atlas.leaf x ∧ χ k t∈D.atlas.leaf x ∧ P (γ k t)=c+R • (τ t:ℂ) ∧ P (χ k t)=c+R • (τ t:ℂ) ∧
          0<H (γ (k+1) t) ∧ H (γ (k+1) t)<H (χ k t) ∧ H (χ k t)<H (γ k t) ∧
          (inner ℝ n (N (γ k t)))*(inner ℝ n (N (χ k t)))<0) ∧
        ∀δ:ℝ,0<δ→∀ᶠ k:ℕ in atTop,∀t:unitInterval,dist (γ k t) (σ (τ t))<δ ∧ dist (χ k t) (σ (τ t))<δ:=by
  classical
  intro P H τ R c inside σ regular level circle A
  let β:C(unitInterval,E3):=⟨fun t=>σ (τ t),σ.continuous.comp (orientationCircleHomeomorph.continuous.comp ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val))⟩
  have τ0:τ 0=1:=by simp [τ,orientationCircleHomeomorph,AddCircle.homeomorphCircle_apply]
  have τ1:τ 1=1:=(congrArg orientationCircleHomeomorph (show ((1:ℝ):OrientationCircle)=0 by simp)).trans τ0
  have β0:β 0=σ 1:=congrArg σ τ0
  have lp:β 1=β 0:=(congrArg σ τ1).trans β0.symm
  have xf:¬IsFlatBlowdownPlane D.atlas n (H x):=by change ¬IsFlatBlowdownPlane D.atlas n (inner ℝ n x);rw [real_inner_comm x n];exact gap _ ⟨xp,le_rfl⟩
  obtain ⟨r₁,rp₁,skip⟩:=D.every_sufficiently_low_actual_nonclosed_return_on_one_fixed_primary_leaf_skips_a_strictly_opposite_crossing_for_one_continuous_original_physical_unit_normal_chosen_once_for_the_whole_leaf_slab flat β lp (fun t=>regular _) (fun t=>level _) xp (fun h hh=>gap h ⟨hh.1,hh.2.le⟩)
  obtain ⟨N,Ω,e,Z,spec,nc,nonzero,mate⟩:=skip x xr xf
  obtain ⟨r₂,rp₂,localInj⟩:=D.over_every_compact_regular_central_face_piece_the_projection_is_locally_injective_on_the_whole_primary_support_at_every_sufficiently_low_positive_nonflat_seed flat (isCompact_range β.continuous) (by rintro _ ⟨t,rfl⟩;exact regular _)
  obtain ⟨C,cp,d,dp,seeds,turns⟩:=D.every_regular_round_face_circuit_surrounding_a_nonzero_genuine_singularity_has_infinitely_many_coherent_whole_turns_on_each_fixed_positive_gap_leaf_converging_uniformly_to_its_exact_physical_circle flat ws nz wh xr xp gap inside σ regular level circle
  let η:=min (min r₁ r₂) (inner ℝ x n)
  have ηp:0<η:=lt_min (lt_min rp₁ rp₂) xp
  let d':=min d (η/C)
  have d'p:0<d':=lt_min dp (div_pos ηp cp)
  refine ⟨N,Ω,e,Z,spec,nc,d',d'p,?_,?_⟩
  · intro δ δp
    obtain ⟨p,pl,pr,pos,low⟩:=seeds (min δ d') (lt_min δp d'p)
    exact ⟨p,pl,pr,pos,low.trans_le (min_le_left _ _)⟩
  intro p pl pr small
  obtain ⟨z,γ,z0,zl,zd,lim,zt,ze,zu⟩:=turns p pl pr (small.trans_le (min_le_left _ _))
  let Good(g:C(unitInterval,E3)):=∀t,g t∈D.atlas.leaf x ∧ P (g t)=P (β t) ∧ H (g t)∈Ioo (0:ℝ) η
  have zg(k:ℕ):Good (γ k):=by
    intro t
    obtain ⟨mem,proj,pos,top⟩:=zt k t
    have ht:H (z k)≤H p:=z0 ▸ zd.antitone (Nat.zero_le k)
    have hi:C*H p<η:=by simpa only [mul_comm] using (lt_div_iff₀ cp).mp (small.trans_le (min_le_right _ _))
    exact ⟨mem,proj.trans (circle _).symm,pos,top.trans_lt ((mul_le_mul_of_nonneg_left ht cp.le).trans_lt hi)⟩
  have h₁:η≤r₁:=(min_le_left _ _).trans (min_le_left _ _)
  have h₂:η≤r₂:=(min_le_left _ _).trans (min_le_right _ _)
  have hx:η≤ inner ℝ x n:=min_le_right _ _
  let dN:=fun y:E3=>inner ℝ n (N y)
  have makePartner:∃v∈D.atlas.leaf x,P v=P (σ 1) ∧ H (z 1)<H v ∧ H v<H (z 0) ∧ dN (z 0)*dN v<0:=by
    have data(t:unitInterval):γ 0 t∈D.atlas.leaf x ∧ P (γ 0 t)=P (β t) ∧ H (γ 0 t)∈Ioo (0:ℝ) r₁:=⟨(zg 0 t).1,(zg 0 t).2.1,(zg 0 t).2.2.1,(zg 0 t).2.2.2.trans_le h₁⟩
    have cut:H (z 1)<H (z 0):=zd (show 0<1 by decide)
    rcases ze with f|b
    · obtain ⟨v,mem,proj,bds,opp⟩:=mate (γ 0) data (by rw [(f 0).1,(f 0).2];exact cut.ne')
      rw [(f 0).1,(f 0).2,min_eq_right cut.le,max_eq_left cut.le] at bds
      exact ⟨v,mem,proj.trans (congrArg P β0),bds.1,bds.2,(f 0).1 ▸ opp 0⟩
    · obtain ⟨v,mem,proj,bds,opp⟩:=mate (γ 0) data (by rw [(b 0).1,(b 0).2];exact cut.ne)
      rw [(b 0).1,(b 0).2,min_eq_left cut.le,max_eq_right cut.le] at bds
      exact ⟨v,mem,proj.trans (congrArg P β0),bds.1,bds.2,(b 0).1 ▸ opp 1⟩
  obtain ⟨v,vm,vpr,vl,vh,opposite⟩:=makePartner
  have vsmall:H v<d':=vh.trans (z0 ▸ small)
  obtain ⟨u,χ,u0,ul,ud,ulim,ut,ue,uu⟩:=turns v vm vpr (vsmall.trans_le (min_le_left _ _))
  have ug(k:ℕ):Good (χ k):=by
    intro t
    obtain ⟨mem,proj,pos,top⟩:=ut k t
    have ht:H (u k)≤H v:=u0 ▸ ud.antitone (Nat.zero_le k)
    have hi:C*H v<η:=by simpa only [mul_comm] using (lt_div_iff₀ cp).mp (vsmall.trans_le (min_le_right _ _))
    exact ⟨mem,proj.trans (circle _).symm,pos,top.trans_lt ((mul_le_mul_of_nonneg_left ht cp.le).trans_lt hi)⟩
  have trans(g j:C(unitInterval,E3))(a:Good g)(b:Good j):∀s t,H (g s)<H (j s) ↔ H (g t)<H (j t):=by
    apply on_any_two_lifts_in_a_spatial_support_with_locally_injective_projection_the_strict_height_order_at_one_time_is_equivalent_to_the_same_order_at_any_other_time P H H.continuous D.L g j (fun t=>⟨(D.atlas.leaf_subset_regular xr (a t).1).1,(D.atlas.leaf_subset_regular xr (b t).1).1⟩) (fun t=>(a t).2.1.trans (b t).2.1.symm)
    · intro t
      have le:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 (j t) (β t)
      change _≤dist (P (j t)) (P (β t))+|H (j t)-H (β t)| at le
      rw [(b t).2.1,dist_self,zero_add,show H (β t)=0 from level _,sub_zero,abs_of_pos (b t).2.2.1] at le
      exact localInj (β t) (mem_range_self _) _ (D.atlas.leaf_subset_regular xr (b t).1) (le.trans_lt ((b t).2.2.2.trans_le h₂)) (b t).2.2.1 ((b t).2.2.2.trans_le h₂) (gap _ ⟨(b t).2.2.1,(b t).2.2.2.le.trans hx⟩)
    · intro y _ w _ proj eq
      have bound:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 y w
      change dist y w≤dist (P y) (P w)+|H y-H w| at bound
      exact dist_le_zero.mp (by simpa only [proj,eq,dist_self,sub_self,abs_zero,add_zero] using bound)
  obtain ⟨ends,inter⟩:=two_coherent_descending_turn_families_with_one_initially_interleaved_seed_and_two_way_strict_order_transport_have_the_same_orientation_and_interleave_through_every_whole_turn H z u (fun k=>(γ k).toFun) (fun k=>(χ k).toFun) ud (u0 ▸ vl) (u0 ▸ vh) ze ue (fun k j=>trans _ _ (zg k) (ug j)) (fun k j=>trans _ _ (ug j) (zg k))
  have same(g:C(unitInterval,E3))(good:Good g)(a b:unitInterval):0<dN (g a) ↔ 0<dN (g b):=by
    have mem(t:unitInterval):g t∈A:=⟨(good t).1,(good t).2.2.1,(good t).2.2.2.trans_le hx⟩
    let f:=dN ∘ g
    have fc:Continuous f:=continuous_const.inner (nc.comp_continuous g.continuous mem)
    have no(t:unitInterval):f t≠0:=nonzero t _ (mem t) (good t).2.1 ((good t).2.2.2.trans_le h₁)
    have dir(a b:unitInterval)(ha:0<f a):0<f b:=by
      by_contra! bad
      obtain ⟨t,t0⟩:=intermediate_value_univ (f:=f) b a fc (show (0:ℝ)∈Icc (f b) (f a) from ⟨bad,ha.le⟩)
      exact no t t0
    exact ⟨dir a b,dir b a⟩
  have whole(ζ:ℕ→E3)(g:ℕ→C(unitInterval,E3))(gg:∀k,Good (g k))(ends:(∀i,g i 0=ζ i ∧ g i 1=ζ (i+1)) ∨ (∀i,g i 1=ζ i ∧ g i 0=ζ (i+1))):
      ∀k t,0<dN (g k t) ↔ 0<dN (ζ 0):=by
    have h(k:ℕ): (∀t,0<dN (g k t) ↔ 0<dN (ζ k)) ∧ (0<dN (ζ (k+1)) ↔ 0<dN (ζ k)):=by
      rcases ends with f|b
      · exact ⟨fun t=>(f k).1 ▸ same _ (gg k) t 0,(f k).2 ▸ (f k).1 ▸ same _ (gg k) 1 0⟩
      · exact ⟨fun t=>(b k).1 ▸ same _ (gg k) t 1,(b k).2 ▸ (b k).1 ▸ same _ (gg k) 0 1⟩
    have inductionH(k:ℕ):0<dN (ζ k) ↔ 0<dN (ζ 0):=by induction k with | zero=>rfl | succ k ih=>exact (h k).2.trans ih
    exact fun k t=>((h k).1 t).trans (inductionH k)
  have stay(g:C(unitInterval,E3))(good:Good g)(t:unitInterval):dN (g t)≠0:=nonzero t _ ⟨(good t).1,(good t).2.2.1,(good t).2.2.2.trans_le hx⟩ (good t).2.1 ((good t).2.2.2.trans_le h₁)
  have spin(k:ℕ)(t:unitInterval):dN (γ k t)*dN (χ k t)<0:=by
    have a:=whole z γ zg ze k t
    have b:=whole u χ ug ue k t
    rw [u0] at b
    rcases mul_neg_iff.mp opposite with ⟨pos,neg⟩|⟨neg,pos⟩
    · exact mul_neg_of_pos_of_neg (a.mpr pos) (lt_of_le_of_ne (not_lt.mp (fun h=>neg.not_gt (b.mp h))) (stay _ (ug k) t))
    · exact mul_neg_of_neg_of_pos (lt_of_le_of_ne (not_lt.mp (fun h=>neg.not_gt (a.mp h))) (stay _ (zg k) t)) (b.mpr pos)
  refine ⟨z,u,γ,χ,z0,fun k=>⟨(zl k).1,(ul k).1,(zl k).2,(ul k).2⟩,zd,ud,lim,ulim,ends,fun k t=>⟨(zt k t).1,(ut k t).1,(zt k t).2.1,(ut k t).2.1,(zt (k+1) t).2.2.1,(inter k t).1,(inter k t).2,spin k t⟩,?_⟩
  intro δ hp
  filter_upwards [zu δ hp,uu δ hp] with k a b t
  exact ⟨a t,b t⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.every_low_seed_of_a_fixed_positive_primary_gap_leaf_over_a_regular_round_loop_enclosing_a_nonzero_singularity_begins_two_uniformly_descending_strictly_interleaved_cooriented_infinite_spirals_with_everywhere_opposite_original_normal_signs

