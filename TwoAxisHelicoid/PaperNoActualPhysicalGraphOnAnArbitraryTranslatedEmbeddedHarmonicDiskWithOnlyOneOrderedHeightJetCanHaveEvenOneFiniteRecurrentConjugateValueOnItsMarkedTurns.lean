import TwoAxisHelicoid.PaperOneOrderedGraphOfAnArbitraryTranslatedHarmonicDiskCannotHaveAFiniteRecurrentConjugateClusterEvenWhenOnlyTheUnshiftedPhysicalHeightIsGivenWithItsActualMinimalJet
import TwoAxisHelicoid.PaperAnOrderedPositiveSublinearLogarithmicHeightWithItsOwnRelativeGradientAndZeroMeanCurvatureAutomaticallyGivesBothTrueSmallSlopeMinimalSeparationPairsOnADeeperSignedDomain
set_option maxHeartbeats 2000000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
/-- The graph, its marked returns, the height companion and the horizontal coordinates live on one embedded harmonic disk in Euclidean space, allowing the physical disk and observation plane to be translated together beforehand. -/
theorem any_actual_sublinear_ordered_logarithmic_height_in_a_genuine_embedded_harmonic_disk_already_excludes_finite_physical_companion_recurrence_from_the_single_unshifted_jet_without_separation_pair_inputs
    {n:E3}(unit:‖n‖=1)(Z E Y:ℂ→E3)(φ:E3→ℝ)(F:ℂ→ℂ)
    {L R k ε X K:ℝ}(lp:0<L)(rp:0<R)(ak:|k|=2*Real.pi)(kp:0≤K)
    (emb:Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)))
    (geo:∀w∈complexUnitDisk,HarmonicAt Z w ∧ (inner ℝ (fderiv ℝ Z w 1) (fderiv ℝ Z w I)=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖) ∧ Injective (fderiv ℝ Z w))
    (af:AnalyticOnNhd ℂ F complexUnitDisk)
    (rep:∀w∈complexUnitDisk,(F w).re=innerSL ℝ n (Z w) ∧ (F w).im=φ (Z w)):
    let U:=primarySignedAngularDomain L k
    let h(z:ℂ):=innerSL ℝ n (E z)
    let g(z:ℂ):=h z/R
    ContinuousOn E U →
    (∀z∈U,E z∈range (fun w:complexUnitDisk=>Z (w:ℂ)) ∧ concentrationPlaneProjection unit (E z)=Complex.exp z*(R:ℂ) ∧ h z∈Ioc (0:ℝ) (ε*R*Real.exp (5*z.re/8))) →
    (∀z∈U,h (z+k • I)<h z) →
    (∀z∈U,X<z.re → ContDiffAt ℝ ∞ g z ∧ coordinateMeanCurvature (logarithmicGraph g) z=0 ∧ ∀d:ℂ,|fderiv ℝ g z d|≤K*g z*‖d‖) →
    (∀z∈U,0≤z.im/k → E z=Y z) →
    (∃(j:ℕ→ℕ)(v:ℝ),StrictMono j ∧ ∀{M:ℝ}(u t:ℕ→ℝ),(∀i,0<u i ∧ u i≤M ∧ t i∈Icc (0:ℝ) 1)→Tendsto (fun i=>φ (Y ⟨u (j i),k*((j i:ℝ)+t (j i))⟩)) atTop (𝓝 v)) → False:=by
  intro U h g ce ef order jet agree rec
  have kn:k≠0:=by intro e;rw [e,abs_zero] at ak;linarith only [ak,Real.pi_pos]
  have per:Complex.exp ((k:ℂ)*I)=1:=by
    rcases le_or_gt 0 k with pos|neg
    · rw [abs_of_nonneg pos] at ak
      rw [ak];push_cast;exact Complex.exp_two_pi_mul_I
    · rw [abs_of_neg neg] at ak
      have eq:k= -(2*Real.pi):=by linarith
      rw [eq];push_cast;rw [neg_mul,Complex.exp_neg,Complex.exp_two_pi_mul_I,inv_one]
  have scalar(z:ℂ)(hz:z∈U):0<g z ∧ g z ≤ ε*Real.exp (5*z.re/8) ∧ g (z+k • I)<g z:=by
    refine ⟨div_pos (ef z hz).2.2.1 rp,(div_le_iff₀ rp).mpr ((ef z hz).2.2.2.trans_eq (by ring)),div_lt_div_of_pos_right (order z hz) rp⟩
  obtain ⟨Q,qp,inc,pair,zero⟩:=one_positive_sublinear_ordered_logarithmic_graph_with_its_actual_normalized_minimal_jet_generates_both_minimal_separation_pairs_on_a_single_deeper_signed_domain g lp kn per kp scalar jet
  exact a_recurrent_actual_ordered_signed_spiral_in_any_embedded_harmonic_disk_is_impossible_using_the_smooth_minimal_equation_and_relative_gradient_only_for_its_unshifted_height unit Z E Y φ F qp rp ak kp emb geo af rep (ce.mono inc) (fun z hz=>ef z (inc hz)) pair zero (fun z hz=>jet z (inc hz)) (fun z hz=>agree z (inc hz)) rec
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_actual_sublinear_ordered_logarithmic_height_in_a_genuine_embedded_harmonic_disk_already_excludes_finite_physical_companion_recurrence_from_the_single_unshifted_jet_without_separation_pair_inputs
