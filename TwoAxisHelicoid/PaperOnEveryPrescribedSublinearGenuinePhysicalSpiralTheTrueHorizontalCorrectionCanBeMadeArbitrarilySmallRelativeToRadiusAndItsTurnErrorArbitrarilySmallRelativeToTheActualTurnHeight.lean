import TwoAxisHelicoid.PaperEveryDeepSignedPhysicalSpiralWithTrueThreeQuartersSlopeDecayHasOneGlobalHorizontalCoordinateNormalizationAndOneUniformQuadraticErrorRelativeToItsInitialRadius
import TwoAxisHelicoid.PaperOnTheEntireDeepSignedSpiralTheActualHorizontalHolomorphicCorrectionChangesInOneFullTurnByTheTrueSeparationSlopeTimesTheTruePhysicalSheetSlope
import TwoAxisHelicoid.PaperARealPrimarySpiralOnTheSignedQuadraticDomainWithItsActualFullTurnMinimalPairAutomaticallyHasTheNormalizedCartesianSlopeAndRelativeTurnSlopeDecayWithoutAnyJetHypothesis
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
theorem primarySignedAngularDomain_antitone {L S k τ:ℝ}(lp:0<L)(ls:L≤S)(sg:τ=1 ∨ τ= -1)(tk:0<τ/k):
    primarySignedAngularDomain S k⊆primarySignedAngularDomain L k:=by
  intro z hz
  obtain ⟨r,i⟩:=(primarySignedAngularDomain_iff_signed_bound (lp.trans_le ls) sg tk z).mp hz
  have e:z.re^2/(80*S^2)≤z.re^2/(80*L^2):=div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr)
  exact (primarySignedAngularDomain_iff_signed_bound lp sg tk z).mpr ⟨by linarith,by linarith only [e,i]⟩
theorem for_any_chosen_physical_spiral_with_the_true_horizontal_differential_its_slope_and_normalized_horizontal_error_can_be_made_uniformly_small_and_the_turn_displacement_is_relative_to_the_actual_turn_height_gap
    {s:PaperSurface}{o:s.carrier}{a₀:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a₀){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {x:E3}(xr:x∈D.L\D.P)(nf:¬IsFlatBlowdownPlane D.atlas n (inner ℝ x n))
    {L S R k τ ε:ℝ}(lp:0<L)(sp:0<S)(rp:0<R)(ep:0<ε)(sg:τ=1 ∨ τ= -1)(tk:0<τ/k)(period:Complex.exp ((k:ℂ)*I)=1)(E:ℂ→E3)(U₀:E3→ℂ):
    let P:=concentrationPlaneProjection flat.1
    let U:=primarySignedAngularDomain L k
    let h(z:ℂ):=inner ℝ (E z) n
    let g(z:ℂ):=h z/R
    let p:=materialCartesianSlopeOfLogHeight h R
    let f:=U₀∘E
    ContinuousOn E U → (∀z∈U,E z∈D.atlas.leaf x ∧ P (E z)=Complex.exp z*(R:ℂ) ∧ h z∈Ioc (0:ℝ) (ε*R*Real.exp (5*z.re/8))) →
    CMLogSeparationPair (fun z=>g (z+k • I)) g U → CMLogSeparationPair (fun _=>0) g U →
    (∀z∈primarySignedAngularDomain S k,DifferentiableAt ℝ f z ∧ ∀v,fderiv ℝ f z v=horizontalGraphConjugateError (p z) (v*materialHorizontalLogProjection R z)) →
    ∃C>0,∀η>0,η≤1 → ∃Q≥(1:ℝ),∃b:ℂ,∀z∈primarySignedAngularDomain Q k,
      z∈U ∧ z∈primarySignedAngularDomain S k ∧ ‖p z‖≤η ∧
      ‖f z-b‖≤4*η^2*‖materialHorizontalLogProjection R z‖ ∧
      ‖f z-f (z+k • I)‖≤8*η*C*(h z-h (z+k • I)):=by
  intro P U h g p f ce all pair zero law
  obtain ⟨X₀,_,C,cp,slope⟩:=on_a_genuine_positive_sublinear_primary_spiral_and_its_full_turn_pair_the_actual_cartesian_slope_and_cartesian_turn_difference_have_uniform_three_quarters_radial_decay_with_no_jet_assumptions D flat normal xr nf lp rp ep sg tk period E ce all pair zero
  refine ⟨C,cp,?_⟩
  intro η ηp η1
  have limit:Tendsto (fun t:ℝ=>C*ε*Real.exp (-(3/8)*t)) atTop (𝓝 0):=by
    have high:Tendsto (fun t:ℝ=>(3/8:ℝ)*t) atTop atTop:=tendsto_id.const_mul_atTop (by norm_num)
    have low:=tendsto_neg_atTop_atBot.comp high
    simpa only [Function.comp_def,neg_mul,mul_zero] using (tendsto_const_nhds (x:=C*ε)).mul (Real.tendsto_exp_atBot.comp low)
  obtain ⟨B,bound⟩:=eventually_atTop.1 (limit.eventually_lt_const ηp)
  let X:=max (max X₀ (4*L)) B
  have x0:X₀≤X:=(le_max_left _ _).trans (le_max_left _ _)
  have xl:4*L≤X:=(le_max_right _ _).trans (le_max_left _ _)
  have xb:B≤X:=le_max_right _ _
  let d(z:ℂ):=C*(g z-g (z+k • I))/Real.exp z.re
  have both(z:ℂ)(zx:X<z.re)(side: -(z.re^2/(640*L^2))<τ*z.im)(t:ℝ)(t0:0≤t):
      ‖p (z+(t:ℂ))‖≤η*Real.exp (-(3/4)*t) ∧ ‖p (z+(t:ℂ))-p ((z+(t:ℂ))+k • I)‖≤d z*Real.exp (-(3/4)*t):=by
    have src:=slope z (x0.trans_lt zx) side t t0
    have eu:z.re^2/(640*L^2)≤z.re^2/(80*L^2):=div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith only [sq_nonneg L])
    have zu:z∈U:=(primarySignedAngularDomain_iff_signed_bound lp sg tk z).mpr ⟨xl.trans_lt zx,by linarith⟩
    have gh:g z≤ε*Real.exp (5*z.re/8):=by
      apply (div_le_iff₀ rp).mpr
      exact (all z zu).2.2.2.trans_eq (by ring)
    have eq:C*(ε*Real.exp (5*z.re/8))/Real.exp z.re=C*ε*Real.exp (-(3/8)*z.re):=by
      have ex:-(3/8)*z.re=5*z.re/8-z.re:=by ring
      rw [ex,Real.exp_sub]; ring
    have init:C*g z/Real.exp z.re≤η:=by
      apply le_trans (b:=C*(ε*Real.exp (5*z.re/8))/Real.exp z.re)
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left gh cp.le) (Real.exp_pos _).le
      · rw [eq];exact (bound _ (xb.trans zx.le)).le
    exact ⟨src.1.trans (mul_le_mul_of_nonneg_right init (Real.exp_pos _).le),src.2⟩
  obtain ⟨T₁,t1,b,_,nb⟩:=on_a_deep_signed_spiral_the_exact_horizontal_correction_and_three_quarters_slope_decay_give_one_global_normalization_with_uniform_relative_quadratic_error (R:=R) lp sp sg tk X f p (fun _=>η) law (fun z zx side t t0=>(both z zx side t t0).1)
  obtain ⟨T₂,t2,eb⟩:=on_the_whole_deep_signed_spiral_the_actual_one_turn_horizontal_displacement_is_at_most_eight_times_radius_times_initial_sheet_slope_budget_times_initial_turn_slope_budget (R:=R) lp sp sg tk period X f p (fun _=>η) d (fun _ _=>⟨ηp.le,η1⟩) law both
  let Q:=max (max (max T₁ T₂) (max S (4*L))) (|X|+1)
  have lQ:4*L≤Q:=(le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have sQ:S≤Q:=(le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have tQ:T₁≤Q:=(le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have uQ:T₂≤Q:=(le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have q1:1≤Q:=t1.trans tQ
  refine ⟨Q,q1,b,?_⟩
  intro z hz
  obtain ⟨zr,zi⟩:=(primarySignedAngularDomain_iff_signed_bound (zero_lt_one.trans_le q1) sg tk z).mp hz
  have side: -(z.re^2/(640*L^2))<τ*z.im:=by
    have e:z.re^2/(80*Q^2)≤z.re^2/(640*L^2):=by
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      nlinarith only [(sq_le_sq₀ (by positivity : 0≤4*L) (zero_le_one.trans q1)).mpr lQ,sq_nonneg L]
    linarith
  have zx:X<z.re:=by linarith only [show |X|+1≤Q from le_max_right _ _,le_abs_self X,zr,q1]
  have p0:= (both z zx side 0 le_rfl).1
  have id:8*η*d z*‖materialHorizontalLogProjection R z‖=8*η*C*(h z-h (z+k • I)):=by
    simp only [d,g,materialHorizontalLogProjection,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
    field_simp [rp.ne',(Real.exp_pos z.re).ne']
  exact ⟨primarySignedAngularDomain_antitone lp (by linarith only [lp,lQ]) sg tk hz,primarySignedAngularDomain_antitone sp sQ sg tk hz,by simpa using p0,
    nb z (primarySignedAngularDomain_antitone (zero_lt_one.trans_le t1) tQ sg tk hz),(eb z (primarySignedAngularDomain_antitone (zero_lt_one.trans_le t2) uQ sg tk hz)).trans_eq id⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.for_any_chosen_physical_spiral_with_the_true_horizontal_differential_its_slope_and_normalized_horizontal_error_can_be_made_uniformly_small_and_the_turn_displacement_is_relative_to_the_actual_turn_height_gap
