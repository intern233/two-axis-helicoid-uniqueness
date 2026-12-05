import TwoAxisHelicoid.PaperEveryRegularRoundCircuitSurroundingAnyNonzeroCentralSingularityHasInfinitelyManyCoherentlyOrientedWholeTurnsOnEachFixedPositiveGapLeafConvergingUniformlyToThatExactPhysicalCircle
import TwoAxisHelicoid.PaperADecreasingCofinalOrderedReturnOrbitForcesAllLowerSeedsToHaveTheVerySameHandednessAndTransportsEachCompleteSemiopenFiberBandBijectivelyOntoTheNext
import TwoAxisHelicoid.PaperAllLowPositiveSheetsOfTheWholePrimarySupportOverAnyRegularClosedFacePathHaveBidirectionalTrueLeafReturnsWithOneCommonThresholdAndStrictTransportOfTheirEntireHeightOrder
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology
/-- The returning sheet rank counts the full support between successive turns on the normal fiber, including sheets lying on other primary leaves. Every lower seed has the same handedness in the chosen band. -/
theorem FirstMergerRawBlowdown.the_turns_of_a_fixed_positive_primary_gap_leaf_about_any_nonzero_singularity_force_one_handedness_on_the_whole_lower_support_and_preserve_one_exact_positive_finite_full_fiber_rank_at_all_depths
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n w:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)(ws:w∈D.P)(nz:w≠0)(wh:inner ℝ w n=0)
    {x:E3}(xr:x∈D.L\D.P)(xp:0 < inner ℝ x n)(gap:∀h∈Ioc (0:ℝ) (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n h):
    let P:=concentrationPlaneProjection flat.1
    let H:=fun z:E3=>inner ℝ n z
    let τ(t:unitInterval):Circle:=orientationCircleHomeomorph (t.val:OrientationCircle)
    ∀{R:ℝ}{c:ℂ},‖P w-c‖<R→∀σ:C(Circle,E3),(∀u,σ u∉D.P)→(∀u,H (σ u)=0)→(∀u,P (σ u)=c+R • (u:ℂ))→
    let β:C(unitInterval,E3):=⟨fun t=>σ (τ t),σ.continuous.comp (orientationCircleHomeomorph.continuous.comp ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val))⟩
    let S:={q:E3|q∈D.L ∧ P q=P (σ 1) ∧ 0<H q}
    ∃η>0,∀δ>0,∃z:ℕ→E3,H (z 0)<δ ∧ (∀k,z k∈D.atlas.leaf x ∧ z k∈S) ∧ StrictAnti (H ∘ z) ∧ Tendsto (H ∘ z) atTop (𝓝 0) ∧
      ∃E:E3→E3→Prop,(E=D.positiveFacePathReturn flat β η ∨ E=Function.swap (D.positiveFacePathReturn flat β η)) ∧ (∀k,E (z k) (z (k+1))) ∧
       (∀p∈S,H p≤H (z 0)→(∃q∈S,E p q) ∧ ∀q,E p q→H q<H p) ∧
       let B:=fun i:ℕ=>{q:E3|q∈S ∧ H (z (i+1))≤H q ∧ H q<H (z i)}
       ∃N:ℕ,0<N ∧ (∀i,(B i).Finite ∧ Nat.card (B i)=N) ∧
        (∀i,∃F:B i ≃ B (i+1),(∀q,E q.val (F q).val) ∧ ∀q v:B i,H q.val<H v.val ↔ H (F q).val<H (F v).val) ∧
        ∀p∈S,H p<H (z 0)→∃!i:ℕ,p∈B i:=by
  classical
  intro P H τ R c inside σ regular level circle β S
  have τ0:τ 0=1:=by simp [τ,orientationCircleHomeomorph,AddCircle.homeomorphCircle_apply]
  have τ1:τ 1=1:=(congrArg orientationCircleHomeomorph (show ((1:ℝ):OrientationCircle)=0 by simp)).trans τ0
  have β0:β 0=σ 1:=congrArg σ τ0
  have lp:β 1=β 0:=(congrArg σ τ1).trans β0.symm
  obtain ⟨η,ep,d,dp,_,_,both,strict,count⟩:=D.every_regular_closed_central_face_path_transports_the_entire_ordered_low_positive_support_fiber_by_genuine_bidirectional_leaf_turns flat β lp (fun t=>regular _) (fun t=>level _) xp gap
  let T:=D.positiveFacePathReturn flat β η
  let S':={q:E3|q∈D.L ∧ P q=P (β 0) ∧ 0<H q}
  have ss:S'=S:=by dsimp only [S',S];rw [β0]
  have sep:InjOn H S:=by
    intro v vs q qs eq
    have pr:P v=P q:=vs.2.1.trans qs.2.1.symm
    have line:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 v q
    change dist v q≤dist (P v) (P q)+|H v-H q| at line
    exact dist_le_zero.mp (by simpa only [pr,eq,dist_self,sub_self,abs_zero,add_zero] using line)
  obtain ⟨C,cp,g,gp,seeds,turns⟩:=D.every_regular_round_face_circuit_surrounding_a_nonzero_genuine_singularity_has_infinitely_many_coherent_whole_turns_on_each_fixed_positive_gap_leaf_converging_uniformly_to_its_exact_physical_circle flat ws nz wh xr xp gap inside σ regular level circle
  refine ⟨η,ep,?_⟩
  intro δ δp
  let a:=min δ (min d (η/C))
  have ap:0<a:=lt_min δp (lt_min dp (div_pos ep cp))
  obtain ⟨p,pl,proj,pos,low⟩:=seeds a ap
  have pa:H p<a:=low.trans_le (min_le_left _ _)
  have pd:H p<d:=pa.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have pη:C*H p<η:=by simpa only [mul_comm] using (lt_div_iff₀ cp).mp (pa.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨z,γ,start,marks,dec,lim,tracks,ends,_⟩:=turns p pl proj (low.trans_le (min_le_right _ _))
  have top(k:ℕ):H (z k)≤H p:=start ▸ dec.antitone (Nat.zero_le k)
  have positive(v:E3)(mem:v∈D.atlas.leaf x):0<H v:=by
    have all:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat xr xp.ne').resolve_right (fun bad=>xp.asymm (bad x (D.atlas.mem_leaf_self _)))
    change 0 < inner ℝ n v;rw [real_inner_comm];exact all _ mem
  have zs(k:ℕ):z k∈S:=⟨(D.atlas.leaf_subset_regular xr (marks k).1).1,(marks k).2,positive _ (marks k).1⟩
  have turn(k:ℕ):T (γ k 0) (γ k 1):=by
    have own:D.atlas.leaf (γ k 0)=D.atlas.leaf x:=(D.atlas.leaf_eq_or_disjoint _ _).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) (tracks k 0).1
    refine ⟨γ k,rfl,rfl,?_⟩
    intro t
    obtain ⟨member,pr,height,bound⟩:=tracks k t
    exact ⟨D.atlas.leaf_subset_regular xr member,own.symm ▸ member,pr.trans (circle (τ t)).symm,height,bound.trans_lt ((mul_le_mul_of_nonneg_left (top k) cp.le).trans_lt pη)⟩
  have full(v:E3)(vs:v∈S)(hv:H v≤H (z 0)):(∃q∈S,T v q) ∧ (∃q∈S,T q v):=by
    have vs':v∈S':=ss.symm ▸ vs
    obtain ⟨⟨u,us,ue⟩,q,qs,qe⟩:=both v vs' (hv.trans_lt (start ▸ pd))
    exact ⟨⟨u,ss ▸ us,ue⟩,q,ss ▸ qs,qe⟩
  have oriented:∃E:E3→E3→Prop,(E=T ∨ E=Function.swap T) ∧ (∀k,E (z k) (z (k+1))) ∧
      (∀v∈S,H v≤H (z 0)→(∃q∈S,E v q) ∧ (∃q∈S,E q v)) ∧
      (∀{u v u' v'},E u v→E u' v'→(H u<H u' ↔ H v<H v')):=by
    rcases ends with fwd|back
    · exact ⟨T,Or.inl rfl,fun k=>(fwd k).1 ▸ (fwd k).2 ▸ turn k,full,fun e f=>strict e f⟩
    · exact ⟨Function.swap T,Or.inr rfl,fun k=>(back k).2 ▸ (back k).1 ▸ turn k,fun v vs hv=>(full v vs hv).symm,fun e f=>(strict e f).symm⟩
  obtain ⟨E,which,edges,allSteps,order⟩:=oriented
  let B(i:ℕ):={q:E3|q∈S ∧ H (z (i+1))≤H q ∧ H q<H (z i)}
  obtain ⟨desc,covers,partition⟩:=a_cofinal_descending_orbit_of_an_ordered_return_forces_every_lower_seed_to_descend_and_transports_each_whole_semiopen_fiber_band_bijectively_to_the_next H S E z (fun v vs=>vs.2.2) sep dec lim edges (fun v vs hv=>(allSteps v vs hv).1) (fun v vs hv=>(allSteps v vs hv).2) (fun e f=>order e f)
  have finite(i:ℕ):(B i).Finite:=by
    by_contra fail
    have inst:Infinite (B i):=Set.infinite_coe_iff.mpr fail
    let f:=Infinite.natEmbedding (B i)
    obtain ⟨N,limit⟩:=count (H (z (i+1))) (zs (i+1)).2.2
    let u:=fun j:Fin (N+1)=>((f j.val).val:E3)
    have ui:Injective u:=Subtype.val_injective.comp (f.injective.comp Fin.val_injective)
    have impossible:=limit (N+1) u ui (fun j=>⟨by change u j∈S';rw [ss];exact (f j.val).property.1,(f j.val).property.2.1,(f j.val).property.2.2.le.trans ((top i).trans pd.le)⟩)
    omega
  have non(i:ℕ):(B i).Nonempty:=⟨z (i+1),zs _,le_rfl,dec (Nat.lt_succ_self i)⟩
  have card(i:ℕ):Nat.card (B i)=Nat.card (B 0):=by
    induction i with
    | zero=>rfl
    | succ i ih=>
      obtain ⟨F,_,_⟩:=covers i
      exact (Nat.card_congr F).symm.trans ih
  have first:0<Nat.card (B 0):=by
    let _:= (finite 0).fintype
    let _ : Nonempty (B 0):=(non 0).to_subtype
    exact Nat.card_pos
  refine ⟨z,start ▸ pa.trans_le (min_le_left _ _),fun k=>⟨(marks k).1,zs k⟩,dec,lim,E,which,edges,?_,Nat.card (B 0),first,fun i=>⟨finite i,card i⟩,covers,partition⟩
  exact fun v vs hv=>⟨(allSteps v vs hv).1,desc v vs hv⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.the_turns_of_a_fixed_positive_primary_gap_leaf_about_any_nonzero_singularity_force_one_handedness_on_the_whole_lower_support_and_preserve_one_exact_positive_finite_full_fiber_rank_at_all_depths

