import TwoAxisHelicoid.PaperInAnyEmbeddedHarmonicDiskAMarkedReturnOfItsTrueHorizontalCircleWithHeightTendingToTheObservationPlaneRetainsItsPhysicalConjugateClusterAtEveryBoundedLogarithmicDisplacement
import TwoAxisHelicoid.PaperNoActualPhysicalGraphOnAnArbitraryTranslatedEmbeddedHarmonicDiskWithOnlyOneOrderedHeightJetCanHaveEvenOneFiniteRecurrentConjugateValueOnItsMarkedTurns
set_option maxHeartbeats 2000000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
/-- The graph, its marked returns, the height companion and the horizontal coordinates live on one embedded harmonic disk in Euclidean space, allowing the physical disk and observation plane to be translated together beforehand. -/
theorem a_sublinear_ordered_logarithmic_graph_in_any_translated_embedded_harmonic_disk_is_impossible_if_its_original_circle_marks_approach_the_observation_plane_and_their_true_conjugates_frequently_remain_in_a_compact_interval
    {n:E3}(unit:‖n‖=1)(Z E:ℂ→E3)(Y:C(ℂ,E3))(φ:E3→ℝ)(F:ℂ→ℂ)
    {L R k ε X K Kq:ℝ}(lp:0<L)(rp:0<R)(ak:|k|=2*Real.pi)(kp:0≤K)(kqp:0≤Kq)
    (emb:Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)))
    (geo:∀w∈complexUnitDisk,HarmonicAt Z w ∧ (inner ℝ (fderiv ℝ Z w 1) (fderiv ℝ Z w I)=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖) ∧ Injective (fderiv ℝ Z w))
    (af:AnalyticOnNhd ℂ F complexUnitDisk)
    (rep:∀w∈complexUnitDisk,(F w).re=innerSL ℝ n (Z w) ∧ (F w).im=φ (Z w)):
    let y(z:ℂ):=innerSL ℝ n (Y z)
    let U:=primarySignedAngularDomain L k
    let h(z:ℂ):=innerSL ℝ n (E z)
    let g(z:ℂ):=h z/R
    ContinuousOn E U →
    (∀z∈U,E z∈range (fun w:complexUnitDisk=>Z (w:ℂ)) ∧ concentrationPlaneProjection unit (E z)=Complex.exp z*(R:ℂ) ∧ h z∈Ioc (0:ℝ) (ε*R*Real.exp (5*z.re/8))) →
    (∀z∈U,h (z+k • I)<h z) →
    (∀z∈U,X<z.re → ContDiffAt ℝ ∞ g z ∧ coordinateMeanCurvature (logarithmicGraph g) z=0 ∧ ∀d:ℂ,|fderiv ℝ g z d|≤K*g z*‖d‖) →
    (∀z∈U,0≤z.im/k → E z=Y z) →
    (∀t,Y t∈range (fun w:complexUnitDisk=>Z (w:ℂ))) →
    (∀z:ℂ,0<z.re → 0<z.im/k → concentrationPlaneProjection unit (Y z)=Complex.exp z*(R:ℂ) ∧ 0≤y z ∧ ContDiffAt ℝ ∞ y z ∧ ∀b:ℂ,|fderiv ℝ y z b|≤Kq*y z*‖b‖) →
    Tendsto (fun i:ℕ=>y ⟨0,k*(i:ℝ)⟩) atTop (𝓝 0) →
    (∃a b:ℝ,∃ᶠ i:ℕ in atTop,φ (Y ⟨0,k*(i:ℝ)⟩)∈Icc a b) → False:=by
  intro y U h g ce ef order jet agree land base null recurrent
  obtain ⟨a,b,hb⟩:=recurrent
  obtain ⟨w,_,j,inc,cl⟩:=isCompact_Icc.tendsto_subseq' hb
  have kn:k≠0:=by intro e;rw [e,abs_zero] at ak;linarith only [ak,Real.pi_pos]
  refine any_actual_sublinear_ordered_logarithmic_height_in_a_genuine_embedded_harmonic_disk_already_excludes_finite_physical_companion_recurrence_from_the_single_unshifted_jet_without_separation_pair_inputs unit Z E Y φ F lp rp ak kp emb geo af rep ce ef order jet agree ⟨j,w,inc,?_⟩
  intro M u t bounds
  exact the_actual_conjugate_cluster_at_the_marked_circle_of_an_arbitrary_embedded_harmonic_disk_persists_at_all_bounded_radial_and_angular_displacements_on_the_same_return_subsequence unit Z Y φ F rp kn kqp emb geo af rep land base j inc w (null.comp inc.tendsto_atTop) cl u t bounds
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_sublinear_ordered_logarithmic_graph_in_any_translated_embedded_harmonic_disk_is_impossible_if_its_original_circle_marks_approach_the_observation_plane_and_their_true_conjugates_frequently_remain_in_a_compact_interval
