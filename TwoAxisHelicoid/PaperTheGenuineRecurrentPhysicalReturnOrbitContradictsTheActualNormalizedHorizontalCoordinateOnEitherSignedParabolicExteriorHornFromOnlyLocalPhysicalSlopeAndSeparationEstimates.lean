import TwoAxisHelicoid.PaperTheOnePhysicalNormalizedHorizontalCoordinateOnTheWholeFixedEmbeddedMaterialDiskProducesAGenuineHolomorphicHeightOnTheEntireTargetWithExactlyItsOriginalPhysicalConjugateUpToOneSign
import TwoAxisHelicoid.PaperPurelyPhysicalLocalHeightAndHorizontalErrorEstimatesForceStrictOrderOfTheActualHolomorphicallyAlignedHeightOnEveryReturnOfTheWholeSignedTarget
import TwoAxisHelicoid.PaperEveryQuarterUnitPerturbationOfTheSameTrueHalfPhaseReturnColumnPreservesTheOriginalPhysicalConjugateClusterForEitherSignWithoutChangingTheReturnSubsequence
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
/-- End-to-end material obstruction on either winding sign. This uses the same actual disk, height, physical companion, graph, turns, and recurrent subsequence. All analytic normalizations, inverse branches, imaginary signs and Herglotz measures are constructed inside the proof. The width cost is tested only at points of the original physical graph. -/
theorem the_recurrent_true_physical_spiral_and_its_same_leaf_horizontal_conjugates_rule_out_a_signed_exterior_horn_using_only_the_true_local_slope_and_one_turn_height_separation_budget
    (Z E Y:ℂ→E3)(P:E3→ℂ)(H φ:E3→ℝ)(F W:ℂ→ℂ)(U₀:E3→ℂ)(p:ℂ→ℂ)(b:ℂ){R:ℝ}(rp:0<R)
    (Ω:Set ℂ)(op:IsOpen Ω)(B A L k:ℝ)(ap:0<A)(lp:0<L)(deep:1/4<B+L)(turn:|k|=2*Real.pi)
    (room:∀w∈signedMaterialHorn B A k,closedBall w 1⊆Ω)
    (emb:Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)))(geo:∀w∈complexUnitDisk,HarmonicAt Z w ∧ Injective (fderiv ℝ Z w))
    (ce:ContinuousOn E Ω)(land:∀z∈Ω,E z∈range (fun w:complexUnitDisk=>Z (w:ℂ)))(sm:∀z∈Ω,ContDiffAt ℝ ∞ E z)
    (af:AnalyticOnNhd ℂ F complexUnitDisk)(aw:AnalyticOnNhd ℂ W complexUnitDisk)
    (hgt:∀w∈complexUnitDisk,(F w).re=H (Z w) ∧ (F w).im=φ (Z w))
    (ori:(∀w∈complexUnitDisk,W w=P (Z w)-U₀ (Z w)) ∨ ∀w∈complexUnitDisk,starRingEnd ℂ (W w)=P (Z w)-U₀ (Z w))
    (proj:∀z∈Ω,P (E z)=materialHorizontalLogProjection R z)(positive:∀z∈Ω,0<H (E z))
    (estimate:∀z∈Ω,‖b-U₀ (E z)‖≤‖materialHorizontalLogProjection R z‖/16 ∧ ‖p z‖≤1/4 ∧ DifferentiableAt ℝ (U₀∘E) z ∧
      ∀v,fderiv ℝ (U₀∘E) z v=horizontalGraphConjugateError (p z) (v*materialHorizontalLogProjection R z))
    (phys:∀w∈signedMaterialHorn B A k,∀z∈closedBall w (1/4),
      H (E (z+(k:ℂ)*I))<H (E z) ∧ ∃C:ℝ,0≤C ∧
      (∀u∈closedBall (w+(k:ℂ)*I) (1/4),|H (E u)-H (E (z+(k:ℂ)*I))|≤C*‖u-(z+(k:ℂ)*I)‖) ∧
      8*C*‖U₀ (E (z+(k:ℂ)*I))-U₀ (E z)‖≤‖materialHorizontalLogProjection R z‖*(H (E z)-H (E (z+(k:ℂ)*I))))
    (agree:∀z∈Ω,0≤z.im/k→E z=Y z)
    (recurrence:∃(j:ℕ→ℕ)(v:ℝ),StrictMono j ∧ ∀{S:ℝ}(u t:ℕ→ℝ),(∀i,0<u i ∧ u i≤S ∧ t i∈Icc (0:ℝ) 1)→
      Tendsto (fun i=>φ (Y ⟨u (j i),k*((j i:ℝ)+t (j i))⟩)) atTop (𝓝 v)):False:=by
  let V:=signedMaterialHorn B A k
  let τ:ℂ:=(k:ℂ)*I
  let h:=H∘E
  let U:=U₀∘E
  let S:=materialNormalizedLogHorizontalShift U b R
  have kn:k≠0:=by intro e;rw [e,abs_zero] at turn;linarith [Real.pi_pos]
  have big:1≤|k|:=by rw [turn];linarith [Real.pi_gt_three]
  have full:Complex.exp τ=1:=by
    rcases le_or_gt 0 k with g|g
    · rw [abs_of_nonneg g] at turn
      dsimp only [τ];rw [turn];push_cast;exact Complex.exp_two_pi_mul_I
    · rw [abs_of_neg g] at turn
      have e:k= -(2*Real.pi):=by linarith
      dsimp only [τ];rw [e];push_cast;rw [neg_mul,Complex.exp_neg,Complex.exp_two_pi_mul_I,inv_one]
  have per(z:ℂ):materialHorizontalLogProjection R (z+τ)=materialHorizontalLogProjection R z:=by simp only [materialHorizontalLogProjection,Complex.exp_add,full,mul_one]
  have shift(w:ℂ)(hw:w∈V):w+τ∈V:=signedMaterialHorn_one_turn kn hw
  obtain ⟨G,g,σ,_,_,ag,data,lip⟩:=a_single_actual_embedded_disk_and_its_global_normalized_horizontal_coordinate_produce_a_genuinely_holomorphic_physical_height_on_the_entire_true_target_with_one_fixed_conjugate_sign Z E P H φ F W U₀ p b rp Ω V op (signedMaterialHorn_open _ _ _) room emb geo ce land sm af aw hgt ori proj estimate
  have gm(w:ℂ)(hw:w∈V):G w∈Ω:=by
    apply room w hw
    rw [mem_closedBall,dist_eq_norm]
    linarith [(data w hw).1]
  have dec:=physical_one_turn_height_and_horizontal_correction_estimates_on_unit_neighborhoods_force_strict_order_on_the_actual_normalized_global_lifts h U b G V rp τ shift per (fun w hw=>⟨(data w hw).1,(data w hw).2.1⟩) (fun w hw z hz=>(estimate z (room w hw hz)).1) lip phys
  have gre(w:ℂ)(hw:w∈V):(g w).re=h (G w):=(data w hw).2.2.2.1
  have gim(w:ℂ)(hw:w∈V):(g w).im=σ*φ (E (G w)):=(data w hw).2.2.2.2
  have gpos(w:ℂ)(hw:w∈V):0<(g w).re:=by rw [gre _ hw];exact positive _ (gm _ hw)
  have gdrop(w:ℂ)(hw:w∈V):(g (w+(k:ℂ)*I)).re<(g w).re:=by rw [gre _ (shift _ hw),gre _ hw];exact (dec _ hw).1
  have limit:=strict_one_turn_order_of_a_positive_holomorphic_height_on_either_signed_true_horn_forces_its_conjugate_to_escape_on_the_original_halfphase_return_index_sequence g B A L k ap lp kn ag gpos gdrop
  let z:=signedMaterialHalfTurnColumn B L k
  have zin(i:ℕ):z i∈V:=every_fixed_halfphase_return_column_lies_in_its_true_signed_exterior_horn B A L k ap lp kn i
  obtain ⟨j,v,jinc,rec⟩:=recurrence
  have cluster:=the_original_physical_conjugate_recurrence_under_bounded_radial_and_unit_phase_displacements_survives_every_quarter_unit_displacement_of_the_same_signed_halfphase_return_column Y E φ Ω B L k v deep big j agree rec (G∘z) (fun i=>gm _ (zin i)) (fun i=>(data (z i) (zin i)).1)
  have trueCluster:Tendsto (fun i=>(g (z (j i))).im) atTop (𝓝 (σ*v)):=((tendsto_const_nhds (x:=σ)).mul cluster).congr (fun i=>(gim _ (zin (j i))).symm)
  obtain up|down:=limit
  · have ub:∀ᶠi in atTop,(g (z (j i))).im<σ*v+1:=trueCluster.eventually_lt_const (by linarith)
    have lb:∀ᶠi in atTop,σ*v+1≤(g (z (j i))).im:=(up.comp jinc.tendsto_atTop).eventually_ge_atTop _
    exact (ub.and lb).exists.elim (fun _ h=>h.1.not_ge h.2)
  · have lb:∀ᶠi in atTop,σ*v-1<(g (z (j i))).im:=trueCluster.eventually (lt_mem_nhds (show σ*v-1<σ*v by linarith))
    have ub:∀ᶠi in atTop,(g (z (j i))).im≤σ*v-1:=(down.comp jinc.tendsto_atTop).eventually_le_atBot _
    exact (lb.and ub).exists.elim (fun _ h=>h.1.not_ge h.2)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_recurrent_true_physical_spiral_and_its_same_leaf_horizontal_conjugates_rule_out_a_signed_exterior_horn_using_only_the_true_local_slope_and_one_turn_height_separation_budget
