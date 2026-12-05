import TwoAxisHelicoid.PaperOnEveryPhysicalAngularSectorTheQuadraticallySmallHorizontalComponentHasOneRadialLimitIndependentOfTheChosenAngleEvenForNonperiodicSectorEdges
import TwoAxisHelicoid.PaperOneActualHorizontalNormalizationAlongThePositiveRealProjectionRayFixesEveryOverlappingPhysicalAngularSectorAtEveryStartingRadius
import TwoAxisHelicoid.PaperADeeperSignedAngularPhysicalDomainHasUniformFixedWidthBuffersAlongEveryOutgoingRayFromEveryAngularContractionToItsRealAxis
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex
theorem on_a_deep_signed_spiral_the_exact_horizontal_correction_and_three_quarters_slope_decay_give_one_global_normalization_with_uniform_relative_quadratic_error {L S k τ R:ℝ}(lp:0<L)(sp:0<S)(sg:τ=1 ∨ τ= -1)(tk:0<τ/k)(X:ℝ)(f p:ℂ→ℂ)(A:ℝ→ℝ)
    (law:∀z∈primarySignedAngularDomain S k,DifferentiableAt ℝ f z ∧ ∀v,fderiv ℝ f z v=horizontalGraphConjugateError (p z) (v*materialHorizontalLogProjection R z))
    (slopes:∀z:ℂ,X<z.re → -(z.re^2/(640*L^2))<τ*z.im → ∀t≥(0:ℝ),‖p (z+(t:ℂ))‖≤A z.re*Real.exp (-(3/4)*t)):
    ∃T≥(1:ℝ),∃v:ℂ,Tendsto (fun t:ℝ=>f (t:ℂ)) atTop (𝓝 v) ∧ ∀z∈primarySignedAngularDomain T k,
      ‖f z-v‖≤4*(A z.re)^2*‖materialHorizontalLogProjection R z‖:=by
  obtain ⟨T,t1,collar⟩:=deep_inside_the_signed_spiral_all_fixed_width_tubes_along_outgoing_rays_from_every_angular_contraction_stay_simultaneously_in_the_physical_domain_and_the_three_quarters_slope_region lp sp sg tk X 0 le_rfl
  refine ⟨T,t1,pointwise_common_radial_limits_on_sectors_joining_each_point_to_its_real_axis_share_one_global_normalization_at_every_initial_radius f ?_ _ ?_⟩
  · let q:ℂ:=((4*T+1:ℝ):ℂ)
    refine ⟨q,(primarySignedAngularDomain_iff_signed_bound (zero_lt_one.trans_le t1) sg tk q).mpr ?_⟩
    simp only [q,ofReal_re,ofReal_im,mul_zero]
    have hh:0<4*T+1:=by linarith
    have ht:0<T:=by linarith
    exact ⟨by linarith,neg_lt_zero.mpr (div_pos (sq_pos_of_pos hh) (by positivity))⟩
  intro z hz
  let c:ℂ:=(z.re:ℂ)
  let a:=min 0 z.im
  let b:=max 0 z.im
  have ab:a≤b:=(min_le_left _ _).trans (le_max_left _ _)
  have zeroI:(0:ℝ)∈Icc a b:=⟨min_le_left _ _,le_max_left _ _⟩
  have zI:z.im∈Icc a b:=⟨min_le_right _ _,le_max_right _ _⟩
  let u(s:ℝ):ℂ:=c+(s:ℂ)*I
  have re(s:ℝ):(u s).re=z.re:=by simp [u,c]
  have im(s:ℝ):(u s).im=s:=by simp [u,c]
  have side(s:ℝ)(hs:s∈Icc a b):min 0 (τ*z.im)≤τ*(u s).im:=by
    rw [im]
    rcases sg with rfl|rfl
    · simpa only [one_mul] using hs.1
    · simp only [neg_one_mul]
      by_cases h:0≤z.im
      · simpa [min_eq_right (neg_nonpos.mpr h)] using (neg_le_neg (show s≤z.im by simpa [b,max_eq_right h] using hs.2))
      · have h':z.im≤0:=le_of_not_ge h
        simpa [min_eq_left (neg_nonneg.mpr h')] using (neg_le_neg (show s≤0 by simpa [b,max_eq_left h'] using hs.2))
  have same(t s:ℝ):normalizedMaterialLogRay c t s=u s+(t:ℂ):=by unfold normalizedMaterialLogRay u;abel
  have good(t:ℝ)(ht:0≤t)(s:ℝ)(hs:s∈Icc a b):=collar z hz (u s) (re s) (side s hs) t ht (u s+(t:ℂ)) (mem_closedBall_self (le_refl 0))
  obtain ⟨v,cover⟩:=any_actual_angular_sector_with_three_quarters_radial_slope_decay_has_one_horizontal_normalization_independent_of_angle_and_quadratically_controlled_by_its_initial_slope_bound f p c R ab
    (fun t ht s hs=>by rw [same];exact (law _ (good t ht s hs).1).1)
    (fun t ht s hs=>by rw [same];exact (law _ (good t ht s hs).1).2)
    (A:=A z.re) (fun t ht s hs=>by
      have g:= (good 0 le_rfl s hs).2
      simp only [ofReal_zero,add_zero] at g
      rw [same,←re s]
      exact slopes _ g.1 g.2 t ht)
  refine ⟨v,?_,?_⟩
  · simpa [c,normalizedMaterialLogRay] using (cover 0 zeroI).1
  · have pt:normalizedMaterialLogRay c 0 z.im=z:=by simp [c,normalizedMaterialLogRay]
    have eq:‖materialHorizontalLogProjection R c‖=‖materialHorizontalLogProjection R z‖:=by simp [c,materialHorizontalLogProjection,Complex.norm_exp]
    simpa only [pt,eq,mul_zero,Real.exp_zero,mul_one] using (cover z.im zI).2 0 le_rfl
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_a_deep_signed_spiral_the_exact_horizontal_correction_and_three_quarters_slope_decay_give_one_global_normalization_with_uniform_relative_quadratic_error
