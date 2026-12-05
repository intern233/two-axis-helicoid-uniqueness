import TwoAxisHelicoid.PaperEveryPaidNormalizedOrderedLogarithmicSectionOfAGenuineEmbeddedHarmonicDiskHasAnActualUniformHorizontalHolomorphicCoordinateBudgetForItsOriginalProjectedFullTurn
import TwoAxisHelicoid.PaperTheGlobalDiskHorizontalCoordinateAndPaidActualSpiralBudgetsOnOneDeepPhysicalSignedDomainContradictEveryFiniteClusterOfItsSameOriginalMaterialReturnOrbit
set_option maxHeartbeats 2000000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
/-- The graph, its marked returns, the height companion and the horizontal coordinates live on one embedded harmonic disk in Euclidean space, allowing the physical disk and observation plane to be translated together beforehand. -/
theorem an_actual_ordered_signed_domain_spiral_on_any_embedded_harmonic_disk_cannot_have_a_finite_recurrent_physical_conjugate_cluster_under_bounded_radial_and_angular_displacements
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
    (∀a∈({fun z=>g (z+k • I),g}:Set (ℂ→ℝ)),∀z∈U,X<z.re → ContDiffAt ℝ ∞ a z ∧ coordinateMeanCurvature (logarithmicGraph a) z=0 ∧ ∀d:ℂ,|fderiv ℝ a z d|≤K*a z*‖d‖) →
    (∀z∈U,0≤z.im/k → E z=Y z) →
    (∃(j:ℕ→ℕ)(v:ℝ),StrictMono j ∧ ∀{M:ℝ}(u t:ℕ→ℝ),(∀i,0<u i ∧ u i≤M ∧ t i∈Icc (0:ℝ) 1)→Tendsto (fun i=>φ (Y ⟨u (j i),k*((j i:ℝ)+t (j i))⟩)) atTop (𝓝 v)) → False:=by
  intro U h g ce ef pair zero jet agree rec
  let P:=concentrationPlaneProjection unit
  have act(q:E3):inner ℝ q n=innerSL ℝ n q:=real_inner_comm n q
  have kn:k≠0:=by intro e;rw [e,abs_zero] at ak;linarith only [ak,Real.pi_pos]
  have per:Complex.exp ((k:ℂ)*I)=1:=by
    rcases le_or_gt 0 k with pos|neg
    · rw [abs_of_nonneg pos] at ak
      rw [ak];push_cast;exact Complex.exp_two_pi_mul_I
    · rw [abs_of_neg neg] at ak
      have eq:k= -(2*Real.pi):=by linarith
      rw [eq];push_cast;rw [neg_mul,Complex.exp_neg,Complex.exp_two_pi_mul_I,inv_one]
  obtain ⟨W,U₀,Q,q1,b,η,C,ηp,cp,η8,budget,aw,ori,data⟩:=an_ordered_sublinear_logarithmic_graph_on_any_embedded_harmonic_disk_has_a_true_global_holomorphic_horizontal_coordinate_and_pays_its_relative_turn_budget_from_the_actual_minimal_jets (ε:=ε) (X:=X) unit (range (fun w:complexUnitDisk=>Z (w:ℂ))) kp lp rp kn per Z E emb rfl geo ce
    (by simpa only [U,h,act,materialHorizontalLogProjection] using ef) (by simpa only [act] using pair) (by simpa only [act] using zero) (by simpa only [act] using jet)
  apply the_actual_global_disk_horizontal_coordinate_and_the_paid_true_spiral_budgets_on_any_deep_physical_signed_domain_exclude_every_finite_cluster_along_its_same_original_return_orbit Z E Y P (innerSL ℝ n) φ F W U₀ b rp U Q k (zero_lt_one.trans_le q1) ak η C ηp cp η8 budget emb (fun z hz=>⟨(geo z hz).1,(geo z hz).2.2⟩) af aw rep ori ce
  · exact fun z hz=>⟨(ef z hz).1,(ef z hz).2.1,(ef z hz).2.2.1⟩
  · simpa only [U,act,Function.comp_def] using! data
  · exact agree
  · exact rec
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_actual_ordered_signed_domain_spiral_on_any_embedded_harmonic_disk_cannot_have_a_finite_recurrent_physical_conjugate_cluster_under_bounded_radial_and_angular_displacements
