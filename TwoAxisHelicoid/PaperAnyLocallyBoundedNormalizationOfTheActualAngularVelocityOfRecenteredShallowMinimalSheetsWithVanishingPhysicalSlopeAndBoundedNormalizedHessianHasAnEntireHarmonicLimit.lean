import TwoAxisHelicoid.PaperRecenteringAndDividingTheGenuineAngularVelocityOfASmoothPhysicalMinimalGraphByAnyFixedScalePreservesItsExactLinearizedLogarithmicSheetEquation
import TwoAxisHelicoid.PaperUniformlySmallTrueCartesianSlopeAndBoundedRadiusScaledLogarithmicHessianOnActualMovingMinimalGraphsForceTheirAngularLinearizedOperatorsToConvergeToTheEuclideanLaplacian
import TwoAxisHelicoid.PaperContinuousLocallyUniformLimitsOfTrueLogarithmicSheetEquationsWithVanishingDriftAndAsymptoticallyEuclideanPrincipalCoefficientsAreGenuinelyHarmonic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology ContDiff
theorem genuine_normalized_angular_velocities_of_minimal_physical_logarithmic_sheets_with_vanishing_scale_normalized_slopes_and_bounded_normalized_hessians_have_an_entire_harmonic_locally_uniform_limit
    (l:Ultrafilter ℕ)(h:ℕ→ℂ→ℝ)(w:ℕ→ℂ)(a:ℕ→ℝ)(pos:∀i,0<a i):
    let F:=fun i=>normalizedMaterialAngularVelocity (h i) (w i) (a i)
    (∀R:ℝ,∃M:ℝ,∀ᶠ i in (l:Filter ℕ),∀z∈ball (0:ℂ) R,
       ContDiffAt ℝ ∞ (h i) (w i+z) ∧ coordinateMeanCurvature (logarithmicGraph (h i)) (w i+z)=0 ∧ |F i z|≤M) →
    (∀R:ℝ,∃B:ℝ,0≤B ∧ ∀s>0,∀ᶠ t in (l:Filter ℕ),∀z∈ball (0:ℂ) R,
      (∀j,|parabolicD j (h t) (w t+z)|≤ s * Real.exp (w t+z).re) ∧
         ∀i j,|parabolicD i (parabolicD j (h t)) (w t+z)|≤ B * Real.exp (w t+z).re) →
    ∃f:ℂ→ℝ,HarmonicOnNhd f univ ∧ TendstoLocallyUniformlyOn F f (l:Filter ℕ) univ:=by
  intro F model jets
  have shallow(R:ℝ):∀ᶠ i in (l:Filter ℕ),∀z∈ball (0:ℂ) R,sublinearSepGradSq (h i) (w i+z)≤Real.exp (2*(w i+z).re)/4:=by
    obtain ⟨_,_,bd⟩:=jets R
    filter_upwards [bd (1/4) (by norm_num)] with i bound z hz
    let v:=w i+z
    let e:=Real.exp v.re
    have d₀:|fderiv ℝ (h i) v 1|≤(1/4)*e:=(bound z hz).1 0
    have d₁:|fderiv ℝ (h i) v I|≤(1/4)*e:=(bound z hz).1 1
    have nn:0≤(1/4:ℝ)*e:=by dsimp only [e];positivity
    have sq₀:=(sq_le_sq₀ (abs_nonneg _) nn).mpr d₀
    have sq₁:=(sq_le_sq₀ (abs_nonneg _) nn).mpr d₁
    rw [sq_abs] at sq₀ sq₁
    change (fderiv ℝ (h i) v 1)^2+(fderiv ℝ (h i) v I)^2≤Real.exp (2*v.re)/4
    rw [show 2*v.re=v.re+v.re by ring,Real.exp_add,←sq]
    change _≤e^2/4
    nlinarith only [sq₀,sq₁,sq_nonneg e]
  obtain ⟨f,cf,conv⟩:=any_locally_bounded_normalization_of_true_angular_velocities_on_recentered_shallow_minimal_sheets_has_a_continuous_locally_uniform_limit_without_higher_jet_assumptions l h w a pos (by
    intro x
    let R:=‖x‖+1
    obtain ⟨M,modl⟩:=model R
    refine ⟨1,M,zero_lt_one,?_⟩
    filter_upwards [modl,shallow R] with i fi si z hz
    have inside:z∈ball (0:ℂ) R:=by
      change dist z 0<‖x‖+1
      have tri:=dist_triangle z x 0
      simp only [dist_zero_right] at tri ⊢
      linarith only [tri,mem_ball.mp hz]
    exact ⟨(fi _ inside).1.of_le (by norm_num),(fi _ inside).2.1,si _ inside,(fi _ inside).2.2⟩)
  refine ⟨f,?_,conv⟩
  intro p _
  let R:=‖p‖+1
  have rp:0<R:=by dsimp [R];positivity
  let A(i:ℕ)(x:ℂ):=logSheetPrincipal (h i) (w i+x)
  let B(i:ℕ)(x:ℂ):=logSheetDrift (h i) (h i) (w i+x)
  have eqs:∀ᶠ i in (l:Filter ℕ),ContinuousOn (F i) (closedBall 0 R) ∧ ∀z∈ball (0:ℂ) R,ContDiffAt ℝ 2 (F i) z ∧ parabolicOp (A i) (B i) (F i) z=0:=by
    obtain ⟨_,field⟩:=model (R+1)
    filter_upwards [field] with i good
    let U:=ball (w i) (R+1)
    have geom(z:ℂ)(hz:z∈U):ContDiffAt ℝ ∞ (h i) z ∧ coordinateMeanCurvature (logarithmicGraph (h i)) z=0:=by
      have d: z-w i∈ball (0:ℂ) (R+1):=by rw [mem_ball_zero_iff];simpa only [dist_eq_norm] using (show dist z (w i)<R+1 from hz)
      have eq:w i+(z-w i)=z:=by abel
      have fs:=good _ d
      rw [eq] at fs
      exact ⟨fs.1,fs.2.1⟩
    have both(z:ℂ)(hz:z∈closedBall (0:ℂ) R):ContDiffAt ℝ ∞ (F i) z ∧ parabolicOp (A i) (B i) (F i) z=0:=by
      have mem:w i+z∈U:=by
        change dist (w i+z) (w i)<R+1
        rw [dist_eq_norm,add_sub_cancel_left]
        exact (mem_closedBall_zero_iff.mp hz).trans_lt (lt_add_one _)
      exact the_recentered_normalized_physical_angular_velocity_satisfies_the_exact_translated_linearized_minimal_sheet_equation (h i) (w i) (a i) isOpen_ball geom z mem
    exact ⟨fun z hz=>(both z hz).1.continuousAt.continuousWithinAt,fun z hz=>⟨(both z (ball_subset_closedBall hz)).1.of_le (by norm_num),(both z (ball_subset_closedBall hz)).2⟩⟩
  have uc: TendstoUniformlyOn F f (l:Filter ℕ) (closedBall (0:ℂ) R):=(tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall _ _)).mp (conv.mono (subset_univ _))
  have lap:=the_uniform_limit_on_a_closed_disk_of_actual_solutions_of_linear_logarithmic_sheet_equations_with_coefficients_converging_to_the_laplacian_is_genuinely_harmonic_in_the_disk l (0:ℂ) rp F f A B cf.continuousOn eqs (fun ε ep=>(Metric.tendstoUniformlyOn_iff.mp uc ε ep).mono (fun i h z hz=>by simpa only [Real.dist_eq,abs_sub_comm] using h z hz)) (fun q z _ lim=>vanishing_true_scale_normalized_first_logarithmic_jets_and_bounded_normalized_second_jets_make_the_actual_angular_operator_euclidean_at_every_convergent_sequence_of_material_marks l h w jets q z lim)
  exact lap p (mem_ball_zero_iff.mpr (lt_add_one _))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.genuine_normalized_angular_velocities_of_minimal_physical_logarithmic_sheets_with_vanishing_scale_normalized_slopes_and_bounded_normalized_hessians_have_an_entire_harmonic_locally_uniform_limit
