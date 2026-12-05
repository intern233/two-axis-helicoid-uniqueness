import TwoAxisHelicoid.PaperAnyActualTranslatedEmbeddedHarmonicDiskCarryingOneGenuineOrderedSignedDomainGraphWithARecurrentPhysicalConjugateIsImpossibleFromItsNormalizedMinimalGraphEquations
import TwoAxisHelicoid.PaperAnActualMinimalLogGraphAndItsExactFullTurnTranslateHaveTheSamePhysicalMeanCurvatureAndBothNormalizedJetsFollowFromTheSingleUnshiftedGraph
set_option maxHeartbeats 2000000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
/-- The graph, its marked returns, the height companion and the horizontal coordinates live on one embedded harmonic disk in Euclidean space, allowing the physical disk and observation plane to be translated together beforehand. -/
theorem a_recurrent_actual_ordered_signed_spiral_in_any_embedded_harmonic_disk_is_impossible_using_the_smooth_minimal_equation_and_relative_gradient_only_for_its_unshifted_height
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
    CMLogSeparationPair (fun z=>g (z+k • I)) g U → CMLogSeparationPair (fun _=>0) g U →
    (∀z∈U,X<z.re → ContDiffAt ℝ ∞ g z ∧ coordinateMeanCurvature (logarithmicGraph g) z=0 ∧ ∀d:ℂ,|fderiv ℝ g z d|≤K*g z*‖d‖) →
    (∀z∈U,0≤z.im/k → E z=Y z) →
    (∃(j:ℕ→ℕ)(v:ℝ),StrictMono j ∧ ∀{M:ℝ}(u t:ℕ→ℝ),(∀i,0<u i ∧ u i≤M ∧ t i∈Icc (0:ℝ) 1)→Tendsto (fun i=>φ (Y ⟨u (j i),k*((j i:ℝ)+t (j i))⟩)) atTop (𝓝 v)) → False:=by
  intro U h g ce ef pair zero jet agree rec
  have kn:k≠0:=by intro e;rw [e,abs_zero] at ak;linarith only [ak,Real.pi_pos]
  have per:Complex.exp ((k:ℂ)*I)=1:=by
    rcases le_or_gt 0 k with pos|neg
    · rw [abs_of_nonneg pos] at ak
      rw [ak];push_cast;exact Complex.exp_two_pi_mul_I
    · rw [abs_of_neg neg] at ak
      have eq:k= -(2*Real.pi):=by linarith
      rw [eq];push_cast;rw [neg_mul,Complex.exp_neg,Complex.exp_two_pi_mul_I,inv_one]
  exact an_actual_ordered_signed_domain_spiral_on_any_embedded_harmonic_disk_cannot_have_a_finite_recurrent_physical_conjugate_cluster_under_bounded_radial_and_angular_displacements unit Z E Y φ F lp rp ak kp emb geo af rep ce ef pair zero (the_actual_whole_turn_translate_of_a_logarithmic_graph_inherits_its_exact_mean_curvature_and_relative_height_derivative_from_the_unshifted_graph_on_the_same_signed_domain g kn per jet) agree rec
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_recurrent_actual_ordered_signed_spiral_in_any_embedded_harmonic_disk_is_impossible_using_the_smooth_minimal_equation_and_relative_gradient_only_for_its_unshifted_height
