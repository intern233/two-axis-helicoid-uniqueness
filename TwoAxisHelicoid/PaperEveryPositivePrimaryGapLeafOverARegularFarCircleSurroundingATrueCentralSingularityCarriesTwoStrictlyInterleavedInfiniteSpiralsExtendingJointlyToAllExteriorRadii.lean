import TwoAxisHelicoid.PaperTheEntireShallowExteriorPartOfOneActualNonflatPrimaryLeafHasAJointInjectiveRadialTransportAtEveryDilationWithStrictFiberOrderAndSquareRootHeightControl
import TwoAxisHelicoid.PaperTheCanonicalNormalPlaneOfEveryFirstMergerContainsRegularOriginCenteredRoundCircuitsOfArbitrarilyLargeExactRadii
import TwoAxisHelicoid.PaperOnePairOfStrictlyInterleavedTrueInfiniteSpiralsOnTheVerySamePrimaryGapLeafHasTheSameHandednessAndOppositeOriginalOrientedNormalSignsEverywhereAlongEveryWholeTurn
set_option maxHeartbeats 2800000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem each_genuine_positive_gap_leaf_carries_two_whole_interleaved_descending_spirals_at_arbitrarily_large_starting_radii_extending_jointly_to_every_exterior_radius_and_converging_to_the_plane_on_every_bounded_radial_window
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n w:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (ws:w∈D.P)(nz:w≠0)(wh:inner ℝ w n=0){x:E3}(xr:x∈D.L\D.P)(xp:0< inner ℝ x n)
    (gap:∀b∈Ioc (0:ℝ) (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n b)(T:ℝ){δ:ℝ}(δp:0<δ):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    let τ(t:unitInterval):Circle:=orientationCircleHomeomorph (t.val:OrientationCircle)
    ∃R>max T 0,∃G Q:ℕ→C(Ici (0:ℝ)×unitInterval,E3),
      (∀k u t,G k (u,t)∈D.atlas.leaf x ∧ Q k (u,t)∈D.atlas.leaf x ∧
        P (G k (u,t))=(Real.exp u.val*R) • (τ t:ℂ) ∧ P (Q k (u,t))=(Real.exp u.val*R) • (τ t:ℂ) ∧
        0<h (G (k+1) (u,t)) ∧ h (G (k+1) (u,t))<h (Q k (u,t)) ∧ h (Q k (u,t))<h (G k (u,t)) ∧ h (G k (u,t))<δ*R*Real.exp (u.val/2)) ∧
      ((∀k u,G k (u,1)=G (k+1) (u,0) ∧ Q k (u,1)=Q (k+1) (u,0)) ∨
       (∀k u,G k (u,0)=G (k+1) (u,1) ∧ Q k (u,0)=Q (k+1) (u,1))) ∧
      ∀M:ℝ,∀ε>0,∀ᶠ k:ℕ in atTop,∀u:Ici (0:ℝ),u.val≤M → ∀t:unitInterval,h (G k (u,t))<ε ∧ h (Q k (u,t))<ε := by
  classical
  intro P h τ
  obtain ⟨C,cp,B,bp,d,dp,transport⟩:=the_whole_shallow_exterior_domain_of_each_actual_nonflat_primary_leaf_has_one_continuous_radial_transport_injective_at_every_dilation_and_strictly_ordered_on_all_fibers D flat normal
  let bound:=max T (max B ‖P w‖)
  obtain ⟨R,large,σ,regular⟩:=the_canonical_central_plane_of_any_first_merger_has_regular_origin_centered_round_circuits_at_arbitrarily_large_physical_radii D flat bound
  have r0:0<R:=(le_max_right _ _).trans_lt large
  have rb:B<R:=((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans_lt large
  have rw':‖P w‖<R:=((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans_lt large
  let H:=innerSL ℝ n
  have hh(q:E3):H q=h q:=real_inner_comm q n
  obtain ⟨_,_,_,_,_,_,a₀,ap,seeds,draw⟩:=D.every_low_seed_of_a_fixed_positive_primary_gap_leaf_over_a_regular_round_loop_enclosing_a_nonzero_singularity_begins_two_uniformly_descending_strictly_interleaved_cooriented_infinite_spirals_with_everywhere_opposite_original_normal_signs flat ws nz wh xr xp gap (c:=0) (by simpa only [sub_zero] using rw') σ (fun t=>(regular t).1) (fun t=>(regular t).2.1) (fun t=>by simpa only [zero_add] using (regular t).2.2)
  obtain ⟨p,pl,pp,hp⟩:=seeds 1 zero_lt_one
  obtain ⟨z,v,γ,χ,_,_,_,_,_,_,orientation,along,close⟩:=draw p pl pp (hp.2.trans_le (min_le_right _ _))
  let S:Set E3:={q | q∈D.atlas.leaf x ∧ B<‖P q‖ ∧ h q∈Ioo (0:ℝ) (d*‖P q‖)}
  obtain ⟨F,_,flow,ord⟩:=transport x xr (gap _ ⟨xp,le_rfl⟩)
  have normc(t:unitInterval):‖R • (τ t:ℂ)‖=R:=by rw [norm_smul,Real.norm_of_nonneg r0.le];simp
  have bare(k:ℕ)(t:unitInterval):γ k t∈D.atlas.leaf x ∧ χ k t∈D.atlas.leaf x ∧
      P (γ k t)=R • (τ t:ℂ) ∧ P (χ k t)=R • (τ t:ℂ) ∧
      0<h (γ (k+1) t) ∧ h (γ (k+1) t)<h (χ k t) ∧ h (χ k t)<h (γ k t):=by
    obtain ⟨g,q,pg,pq,pos,lo,hi,_⟩:=along k t
    rw [zero_add] at pg pq
    exact ⟨g,q,pg,pq,(hh _ ▸ pos),by simpa only [←hh] using lo,by simpa only [←hh] using hi⟩
  have low:∀ε>0,∀ᶠ k in atTop,∀t:unitInterval,h (γ k t)<ε ∧ h (χ k t)<ε:=by
    intro ε ep
    filter_upwards [close ε ep] with k hk
    intro t
    have est(q:E3)(c:dist q (σ (τ t))<ε):h q<ε:=by
      have ht:inner ℝ (σ (τ t)) n=0:=(real_inner_comm n (σ (τ t))).trans (regular _).2.1
      have qe:=abs_real_inner_le_norm (q-σ (τ t)) n
      rw [inner_sub_left,ht,sub_zero,flat.1,mul_one,←dist_eq_norm] at qe
      exact (le_abs_self _).trans_lt (qe.trans_lt c)
    exact ⟨est _ (hk t).1,est _ (hk t).2⟩
  obtain ⟨k₀,small⟩:=eventually_atTop.mp (low (min (d*R) ((δ*R)/C)) (lt_min (mul_pos dp r0) (div_pos (mul_pos δp r0) cp)))
  have member(k:ℕ)(t:unitInterval):γ (k₀+k) t∈S ∧ χ (k₀+k) t∈S:=by
    obtain ⟨g,q,pg,pq,pos,lo,hi⟩:=bare (k₀+k) t
    have lim:=small (k₀+k) (Nat.le_add_right _ _) t
    refine ⟨⟨g,?_,(pos.trans lo).trans hi,?_⟩,⟨q,?_,pos.trans lo,?_⟩⟩
    · rwa [pg,normc]
    · simpa only [pg,normc] using lim.1.trans_le (min_le_left _ _)
    · rwa [pq,normc]
    · simpa only [pq,normc] using lim.2.trans_le (min_le_left _ _)
  let g(k:ℕ):C(unitInterval,S):=⟨fun t=>⟨γ (k₀+k) t,(member k t).1⟩,(γ _).continuous.subtype_mk _⟩
  let q(k:ℕ):C(unitInterval,S):=⟨fun t=>⟨χ (k₀+k) t,(member k t).2⟩,(χ _).continuous.subtype_mk _⟩
  let half:=Ici (0:ℝ)
  let G(k:ℕ):C(half×unitInterval,E3):=⟨fun p=>F (p.1,g k p.2),F.continuous.comp (continuous_fst.prodMk ((g k).continuous.comp continuous_snd))⟩
  let Q(k:ℕ):C(half×unitInterval,E3):=⟨fun p=>F (p.1,q k p.2),F.continuous.comp (continuous_fst.prodMk ((q k).continuous.comp continuous_snd))⟩
  refine ⟨R,(max_lt (((le_max_left _ _).trans (le_max_left _ _)).trans_lt large) r0),G,Q,?_,?_,?_⟩
  · intro k u t
    obtain ⟨_,_,pg,pq,pos,lo,hi⟩:=bare (k₀+k) t
    have gl:=flow u (g k t)
    have ql:=flow u (q k t)
    have gn:=flow u (g (k+1) t)
    have next:P (g (k+1) t).val=P (q k t).val:=((bare (k₀+(k+1)) t).2.2.1).trans pq.symm
    have compose(a:ℂ):((Real.exp u.val:ℂ)*(R • a))=(Real.exp u.val*R) • a:=by simp only [Complex.real_smul,Complex.ofReal_mul];ring
    have initial:=((small (k₀+k) (Nat.le_add_right _ _) t).1).trans_le (min_le_right _ _)
    have sup:C*h (g k t).val<δ*R:=by
      change C*h (γ (k₀+k) t)<δ*R
      simpa only [mul_comm C] using (lt_div_iff₀ cp).mp initial
    have height:h (G k (u,t))<δ*R*Real.exp (u.val/2):=by
      calc h (G k (u,t)) ≤ _ :=gl.2.2.2
           _ = C*h (g k t).val*Real.exp (u.val/2):=by ring
           _ < _ :=mul_lt_mul_of_pos_right sup (Real.exp_pos _)
    exact ⟨gl.1,ql.1,gl.2.1.trans (by rw [show P (g k t).val=_ from pg,compose]),ql.2.1.trans (by rw [show P (q k t).val=_ from pq,compose]),gn.2.2.1,((ord u).2 (g (k+1) t) (q k t) next).mpr lo,((ord u).2 (q k t) (g k t) (pq.trans pg.symm)).mpr hi,height⟩
  · rcases orientation with up|down
    · left;intro k u
      obtain ⟨_,g₁,_,q₁⟩:=up (k₀+k)
      obtain ⟨g₀,_,q₀,_⟩:=up (k₀+(k+1))
      exact ⟨congrArg (fun v:S=>F (u,v)) (Subtype.ext (g₁.trans g₀.symm)),congrArg (fun v:S=>F (u,v)) (Subtype.ext (q₁.trans q₀.symm))⟩
    · right;intro k u
      obtain ⟨_,g₀,_,q₀⟩:=down (k₀+k)
      obtain ⟨g₁,_,q₁,_⟩:=down (k₀+(k+1))
      exact ⟨congrArg (fun v:S=>F (u,v)) (Subtype.ext (g₀.trans g₁.symm)),congrArg (fun v:S=>F (u,v)) (Subtype.ext (q₀.trans q₁.symm))⟩
  · intro M ε ep
    let K:=C*Real.exp (M/2)
    have kp:0<K:=mul_pos cp (Real.exp_pos _)
    obtain ⟨j,decay⟩:=eventually_atTop.mp (low (ε/K) (div_pos ep kp))
    refine eventually_atTop.mpr ⟨j,?_⟩
    intro k jk u bound t
    have init:=decay (k₀+k) (jk.trans (Nat.le_add_left _ _)) t
    have e:C*Real.exp (u.val/2) ≤ K:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right bound (by norm_num))) cp.le
    have endb(y:E3)(pos:0<h y)(ss:h y<ε/K):C*Real.exp (u.val/2)*h y<ε:=(mul_le_mul_of_nonneg_right e pos.le).trans_lt (by simpa only [mul_comm K] using (lt_div_iff₀ kp).mp ss)
    have vals:=bare (k₀+k) t
    have pos:=vals.2.2.2.2
    exact ⟨(flow u (g k t)).2.2.2.trans_lt (endb _ ((pos.1.trans pos.2.1).trans pos.2.2) init.1),(flow u (q k t)).2.2.2.trans_lt (endb _ (pos.1.trans pos.2.1) init.2)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_genuine_positive_gap_leaf_carries_two_whole_interleaved_descending_spirals_at_arbitrarily_large_starting_radii_extending_jointly_to_every_exterior_radius_and_converging_to_the_plane_on_every_bounded_radial_window
