import TwoAxisHelicoid.PaperOneTrueCoherentSameLeafSpiralAboveEveryRegularRoundColumnOfAFixedPrimaryGapLeafRevisitsEveryCompanionHeightInANontrivialIntervalAtArbitrarilyLargeNumbersOfTurns
import TwoAxisHelicoid.PaperAnyCoherentlyOrientedPhysicalRoundReturnHistoryHasAnExactMarkedSequenceOfContinuousFullAngularTurnsWithOneSignedTwoPiIncrement
import TwoAxisHelicoid.PaperEverySpecifiedLowDescendingHistoryOfGenuineFullPrimaryTurnsExtendsInItsOriginalOrderToASeamlessFamilyOfEntireRadialStripsRetainingEachOriginalMarkAtItsNumberedTurn
import TwoAxisHelicoid.PaperGluingMarkedContinuousRadialTurnsProducesOneTrueLogarithmicQuadrantWithTheOriginalPhysicalTurnIndexAndPointwiseHeightControlledByItsExactInitialSeed
import TwoAxisHelicoid.PaperTheCanonicalNormalPlaneOfEveryFirstMergerContainsRegularOriginCenteredRoundCircuitsOfArbitrarilyLargeExactRadii
set_option maxHeartbeats 1100000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem each_fixed_primary_gap_leaf_has_a_genuine_ordered_exterior_log_spiral_retaining_on_its_exact_full_turn_marks_a_nonempty_interval_of_cluster_values_of_its_global_harmonic_conjugate
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n w:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (ws:w∈D.P)(nz:w≠0)(wh:inner ℝ w n=0){x:E3}(xr:x∈D.L\D.P)(xp:0< inner ℝ x n)
    (gap:∀b∈Ioc (0:ℝ) (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n b):
    let P:=concentrationPlaneProjection flat.1
    let H:=innerSL ℝ n
    let Λ:=D.atlas.leaf x
    ∃(V:ℂ→E3)(f:ℂ→ℂ)(φ:E3→ℝ),Topology.IsEmbedding (fun w:complexUnitDisk=>V (w:ℂ)) ∧ range (fun w:complexUnitDisk=>V (w:ℂ))=Λ ∧
      (∀w∈complexUnitDisk,HarmonicAt V w ∧ (inner ℝ (fderiv ℝ V w 1) (fderiv ℝ V w I)=0 ∧ ‖fderiv ℝ V w 1‖=‖fderiv ℝ V w I‖) ∧ Injective (fderiv ℝ V w)) ∧
      AnalyticOnNhd ℂ f complexUnitDisk ∧ (∀w∈complexUnitDisk,(f w).re=H (V w) ∧ (f w).im=φ (V w)) ∧ ContinuousOn φ Λ ∧
    ∀T:ℝ,∀ε>0,∃R>max T 0,∃k:ℝ,|k|=2*Real.pi ∧ ∃Y:C(ℂ,E3),∃C>0,
    let m:=fun i:ℕ=>Y ⟨0,k*(i:ℝ)⟩
    (∀z,Y z∈Λ) ∧ StrictAnti (H ∘ m) ∧ Tendsto (H ∘ m) atTop (𝓝 0) ∧
    (∀z:ℂ,0≤z.re → 0≤z.im/k → P (Y z)=Complex.exp z*(R:ℂ) ∧ 0<H (Y (z+k • I)) ∧ H (Y (z+k • I))<H (Y z) ∧
      H (Y z)<ε*R*Real.exp (z.re/2) ∧ H (Y z)≤C*Real.exp (z.re/2)*H (m ⌊z.im/k⌋₊)) ∧
    ∃b r:ℝ,0<r ∧ ∀v∈ball b r,∃j:ℕ→ℕ,StrictMono j ∧ Tendsto (fun i=>φ (m (j i))) atTop (𝓝 v):=by
  intro P H Λ
  have act(q:E3):inner ℝ q n=H q:=real_inner_comm n q
  obtain ⟨V,f,φ,emb,ran,geo,an,rep,cφ,rec⟩:=D.on_every_regular_round_column_one_genuine_descending_orbit_of_the_fixed_primary_leaf_has_a_nonempty_open_interval_of_distinct_finite_cluster_values_of_its_single_global_physical_conjugate flat xr xp gap
  refine ⟨V,f,φ,emb,ran,geo,an,rep,cφ,?_⟩
  intro T ε ep
  obtain ⟨B,bp,d,dp,C,cp,extend⟩:=any_prescribed_sufficiently_low_descending_sequence_of_genuine_full_angular_turns_extends_as_a_coherent_strictly_ordered_family_of_marked_exterior_strips D flat normal
  let S:=max T (max B ‖P w‖)
  obtain ⟨R,far,σ,circ⟩:=the_canonical_central_plane_of_any_first_merger_has_regular_origin_centered_round_circuits_at_arbitrarily_large_physical_radii D flat S
  have br:B<R:=((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans_lt far
  have wn:‖P w‖<R:=((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans_lt far
  have rp:=bp.trans br
  let δ:=min (inner ℝ x n) (min (d*R) (ε*R/C))
  have δp:0<δ:=lt_min xp (lt_min (mul_pos dp rp) (div_pos (mul_pos ep rp) cp))
  let τ(t:unitInterval):Circle:=orientationCircleHomeomorph (t.val:OrientationCircle)
  let β:C(unitInterval,E3):=⟨fun t=>σ (τ t),σ.continuous.comp (orientationCircleHomeomorph.continuous.comp ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val))⟩
  obtain ⟨η,_,y,y0,ym,decr,null,returns,cl⟩:=rec w ws nz wh (c:=0) (by simpa using wn) σ (fun u=>(circ u).1) (fun u=>(circ u).2.1) (fun u=>by simpa only [zero_add] using (circ u).2.2) δ δp
  obtain ⟨k,ak,γ,turns⟩:=any_coherently_oriented_round_return_history_on_one_true_leaf_has_marked_continuous_full_turns_with_one_fixed_signed_angular_increment D flat β y (fun i=>(ym i).1) (fun t=>(circ (τ t)).2.2) returns
  have kn:k≠0:=by intro z;rw [z,abs_zero] at ak;linarith only [Real.pi_pos,ak]
  have phase:Complex.exp ((k:ℂ)*I)=1:=by
    rcases le_or_gt 0 k with pos|neg
    · rw [abs_of_nonneg pos] at ak
      rw [ak];push_cast;exact Complex.exp_two_pi_mul_I
    · rw [abs_of_neg neg] at ak
      have eq:k= -(2*Real.pi):=by linarith
      rw [eq];push_cast;rw [neg_mul,Complex.exp_neg,Complex.exp_two_pi_mul_I,inv_one]
  have lim(i:ℕ):H (y i)<δ:=(decr.antitone (Nat.zero_le i)).trans_lt y0
  have ceiling(i:ℕ):C*H (y i)<ε*R:=by
    have z:=(lim i).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    simpa only [mul_comm C] using (lt_div_iff₀ cp).mp z
  obtain ⟨G,start,edge,field⟩:=extend x xr (gap _ ⟨xp,le_rfl⟩) br ak γ (fun i t=>(turns i).2.2 t) (fun i=>⟨(turns i).2.1.trans (turns (i+1)).1.symm,by change inner ℝ (γ (i+1) 0) n < inner ℝ (γ i 0) n;rw [(turns (i+1)).1,(turns i).1,act,act];exact decr (Nat.lt_succ_self i)⟩) (by
    intro i
    change ¬IsFlatBlowdownPlane D.atlas n (inner ℝ (γ i 0) n) ∧ inner ℝ (γ i 0) n∈Ioo (0:ℝ) (d*R)
    rw [(turns i).1,act]
    exact ⟨gap _ ⟨(ym i).2.2,((lim i).trans_le (min_le_left _ _)).le⟩,(ym i).2.2,(lim i).trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩)
  obtain ⟨Y,land,marks,all⟩:=matched_strictly_ordered_radial_turns_glue_to_a_single_logarithmic_quadrant_retaining_the_original_index_of_every_full_turn_and_every_seed_dependent_height_bound P H kn phase (H ∘ y) G edge (by
    intro i u t
    simpa only [act,(turns i).1,Function.comp_apply] using field i u t)
  have yz(i:ℕ):Y ⟨0,k*(i:ℝ)⟩=y i:=by
    have hh:=((marks i ⟨0,show 0≤(0:ℝ) from le_rfl⟩ 0).trans (start i 0)).trans (turns i).1
    simpa using hh
  refine ⟨R,max_lt (((le_max_left _ _).trans (le_max_left _ _)).trans_lt far) rp,k,ak,Y,C,cp,?_⟩
  intro m
  have me:m=y:=funext yz
  rw [me]
  refine ⟨land,decr,null,?_,cl⟩
  intro z a b
  obtain ⟨p,pos,ord,ht⟩:=all z a b
  exact ⟨p,pos,ord,ht.trans_lt (by
    change C*Real.exp (z.re/2)*H (y ⌊z.im/k⌋₊)<ε*R*Real.exp (z.re/2)
    calc
      _=(C*H (y ⌊z.im/k⌋₊))*Real.exp (z.re/2):=by ring
      _< _:=mul_lt_mul_of_pos_right (ceiling _) (Real.exp_pos _)),ht⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_fixed_primary_gap_leaf_has_a_genuine_ordered_exterior_log_spiral_retaining_on_its_exact_full_turn_marks_a_nonempty_interval_of_cluster_values_of_its_global_harmonic_conjugate
