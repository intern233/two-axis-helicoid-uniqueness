import TwoAxisHelicoid.PaperAlongEveryOutgoingRayOfAnOrderedTrueFullTurnLogGraphBothTheActualCartesianSlopeAndItsTurnDifferenceDecayWithExponentThreeQuartersRelativeToTheInitialHeightAndSeparation
import TwoAxisHelicoid.PaperEverySublinearPositivePhysicalSectionInExponentialProjectionCoordinatesSatisfiesTheActualAnalyticMinimalGraphEquationAboveAUniformLogarithmicRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
theorem on_a_genuine_positive_sublinear_primary_spiral_and_its_full_turn_pair_the_actual_cartesian_slope_and_cartesian_turn_difference_have_uniform_three_quarters_radial_decay_with_no_jet_assumptions
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {x:E3}(xr:x∈D.L\D.P)(nf:¬IsFlatBlowdownPlane D.atlas n (inner ℝ x n))
    {L R k τ ε:ℝ}(lp:0<L)(rp:0<R)(ep:0<ε)(sg:τ=1 ∨ τ= -1)(tk:0<τ/k)(period:Complex.exp ((k:ℂ)*I)=1)(E:ℂ→E3):
    let P:=concentrationPlaneProjection flat.1
    let U:=primarySignedAngularDomain L k
    let h(z:ℂ):=inner ℝ (E z) n
    let g(z:ℂ):=h z/R
    let f(z:ℂ):=g (z+k • I)
    let p:=materialCartesianSlopeOfLogHeight h R
    ContinuousOn E U →
    (∀z∈U,E z∈D.atlas.leaf x ∧ P (E z)=Complex.exp z*(R:ℂ) ∧ h z∈Ioc (0:ℝ) (ε*R*Real.exp (5*z.re/8))) →
    CMLogSeparationPair f g U → CMLogSeparationPair (fun _=>0) g U →
    ∃X≥(2:ℝ),∃C>0,∀z:ℂ,X<z.re → -(z.re^2/(640*L^2))<τ*z.im → ∀t≥(0:ℝ),
      let w:=z+(t:ℂ)
      ‖p w‖≤(C*g z/Real.exp z.re)*Real.exp (-(3/4)*t) ∧
      ‖p w-p (w+k • I)‖≤(C*(g z-f z)/Real.exp z.re)*Real.exp (-(3/4)*t):=by
  intro P U h g f p ce all pair zero
  have kn:k≠0:=by intro e;rw [e,div_zero] at tk;exact lt_irrefl _ tk
  obtain ⟨X,K,kp,field⟩:=every_positive_physical_primary_section_with_a_strictly_sublinear_power_height_bound_is_analytic_and_has_zero_log_graph_mean_curvature_above_a_uniform_logarithmic_radius D flat normal rp ep (by norm_num:(5/8:ℝ)<1)
  apply on_a_signed_domain_the_genuine_cartesian_slope_and_its_actual_full_turn_difference_decay_at_three_quarters_rate_relative_to_the_separate_initial_height_and_separation (X₀:=X) lp sg tk rp kp.le period h pair zero
  let shift(z:ℂ):=z+k • I
  have inc:MapsTo shift U U:=fun _ hz=>primarySignedAngularDomain_turn kn hz
  have data(A:ℂ→E3)(which:A=E ∨ A=E ∘ shift):
      ∀z∈U,X<z.re → let a:=fun w=>inner ℝ (A w) n/R
        ContDiffAt ℝ ∞ a z ∧ coordinateMeanCurvature (logarithmicGraph a) z=0 ∧ ∀v:ℂ,|fderiv ℝ a z v|≤K*a z*‖v‖:=by
    have ca:ContinuousOn A U:=by rcases which with rfl|rfl;exact ce;exact ce.comp (continuous_id.add continuous_const).continuousOn inc
    have fields:=field x xr nf (primarySignedAngularDomain_open L k) A ca (by
      intro w hw
      rcases which with rfl|rfl
      · obtain ⟨m,proj,ht⟩:=all w hw
        exact ⟨m,proj,by simpa only [show (5/8)*w.re=5*w.re/8 by ring] using ht⟩
      · obtain ⟨m,proj,ht⟩:=all _ (inc hw)
        have re:(shift w).re=w.re:=by simp [shift]
        have per:Complex.exp (shift w)=Complex.exp w:=by simp [shift,Complex.exp_add,Complex.real_smul,period]
        exact ⟨m,proj.trans (by rw [per]),by change h (shift w)∈Ioc (0:ℝ) (ε*R*Real.exp ((5/8)*w.re));simpa only [re,show (5/8)*w.re=5*w.re/8 by ring] using ht⟩)
    intro z hz zx a
    obtain ⟨an,mean,grad⟩:=fields z hz zx
    exact ⟨an.contDiffAt,mean,grad⟩
  intro b mem
  rcases Set.mem_insert_iff.mp mem with rfl|e
  · exact data (E ∘ shift) (Or.inr rfl)
  · rw [Set.mem_singleton_iff.mp e];exact data E (Or.inl rfl)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_a_genuine_positive_sublinear_primary_spiral_and_its_full_turn_pair_the_actual_cartesian_slope_and_cartesian_turn_difference_have_uniform_three_quarters_radial_decay_with_no_jet_assumptions
