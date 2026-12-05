import TwoAxisHelicoid.PaperTheActualOneTurnHorizontalConjugateDisplacementOnTheExternalMaterialGraphIsBoundedByTheProductOfItsInitialSlopeAndItsActualSeparationSlope
import TwoAxisHelicoid.PaperADeeperSignedAngularPhysicalDomainHasUniformFixedWidthBuffersAlongEveryOutgoingRayFromEveryAngularContractionToItsRealAxis
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex
theorem on_the_whole_deep_signed_spiral_the_actual_one_turn_horizontal_displacement_is_at_most_eight_times_radius_times_initial_sheet_slope_budget_times_initial_turn_slope_budget {L S k τ R:ℝ}(lp:0<L)(sp:0<S)(sg:τ=1 ∨ τ= -1)(tk:0<τ/k)
    (per:Complex.exp ((k:ℂ)*I)=1)(X:ℝ)(f p:ℂ→ℂ)(A:ℝ→ℝ)(D:ℂ→ℝ)
    (small:∀x,X<x → 0≤A x ∧ A x≤1)
    (law:∀z∈primarySignedAngularDomain S k,DifferentiableAt ℝ f z ∧ ∀v,fderiv ℝ f z v=horizontalGraphConjugateError (p z) (v*materialHorizontalLogProjection R z))
    (slopes:∀z:ℂ,X<z.re → -(z.re^2/(640*L^2))<τ*z.im → ∀t≥(0:ℝ),let w:=z+(t:ℂ)
      ‖p w‖≤A z.re*Real.exp (-(3/4)*t) ∧ ‖p w-p (w+k • I)‖≤D z*Real.exp (-(3/4)*t)):
    ∃T≥(1:ℝ),∀z∈primarySignedAngularDomain T k,‖f z-f (z+k • I)‖≤8*A z.re*D z*‖materialHorizontalLogProjection R z‖:=by
  obtain ⟨T,t1,collar⟩:=deep_inside_the_signed_spiral_all_fixed_width_tubes_along_outgoing_rays_from_every_angular_contraction_stay_simultaneously_in_the_physical_domain_and_the_three_quarters_slope_region lp sp sg tk X |k| (abs_nonneg _)
  refine ⟨T,t1,?_⟩
  intro z hz
  let a:=min 0 k
  let b:=max 0 k
  have ab:a≤b:=(min_le_left _ _).trans (le_max_left _ _)
  have zeroI:(0:ℝ)∈Icc a b:=⟨min_le_left _ _,le_max_left _ _⟩
  have span(s:ℝ)(hs:s∈Icc a b):|s|≤|k|:=abs_le.mpr ⟨(le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le _)).trans hs.1,hs.2.trans (max_le (abs_nonneg _) (le_abs_self _))⟩
  have buf(t:ℝ)(ht:0≤t)(s:ℝ)(hs:s∈Icc a b):=collar z hz z rfl (min_le_right _ _) t ht (normalizedMaterialLogRay z t s) (by simpa [mem_closedBall_iff_norm,normalizedMaterialLogRay] using span s hs)
  have init:= (buf 0 le_rfl 0 zeroI).2
  simp only [normalizedMaterialLogRay,ofReal_zero,zero_mul,add_zero] at init
  have bounds:=slopes z init.1 init.2
  have posD:0≤D z:=by have q:=(bounds 0 le_rfl).2;simpa using (norm_nonneg _).trans q
  have decay(t:ℝ)(ht:0≤t)(s:ℝ)(hs:s∈Icc a b):‖p (normalizedMaterialLogRay z t s)‖≤A z.re*Real.exp (-(3/4)*t):=by
    let u:=normalizedMaterialLogRay z 0 s
    have g:=(buf 0 le_rfl s hs).2
    have e:u.re=z.re:=by simp [u,normalizedMaterialLogRay]
    have eq:normalizedMaterialLogRay z t s=u+(t:ℂ):=by dsimp [u,normalizedMaterialLogRay];simp only [add_zero];abel
    rw [eq,←e]
    exact (slopes u g.1 g.2 t ht).1
  have bI:b∈Icc a b:=⟨ab,le_rfl⟩
  have basic(t:ℝ):normalizedMaterialLogRay z t 0=z+(t:ℂ):=by simp [normalizedMaterialLogRay]
  have turn(t:ℝ):normalizedMaterialLogRay z t k=(z+(t:ℂ))+k • I:=by simp [normalizedMaterialLogRay,Complex.real_smul]
  have projected(t:ℝ):materialHorizontalLogProjection R (normalizedMaterialLogRay z t 0)=materialHorizontalLogProjection R (normalizedMaterialLogRay z t k):=by simp [basic,turn,materialHorizontalLogProjection,Complex.exp_add,Complex.real_smul,per]
  have edges:(a=0 ∧ b=k) ∨ (a=k ∧ b=0):=by
    rcases le_total 0 k with h|h
    · exact Or.inl ⟨min_eq_left h,max_eq_right h⟩
    · exact Or.inr ⟨min_eq_right h,max_eq_left h⟩
  have result:=on_a_true_unwrapped_graph_the_horizontal_one_turn_coordinate_displacement_is_at_most_eight_times_the_initial_radius_times_the_product_of_the_true_slope_and_the_true_separation_slope_bounds f p z R ab (small _ init.1).1 posD
    (fun t ht s hs=>(law _ (buf t ht s hs).1).1) (fun t ht s hs=>(law _ (buf t ht s hs).1).2) decay
    (fun t ht=>(decay t ht b bI).trans (by calc
      _≤A z.re*1:=mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) (small _ init.1).1
      _≤1:=by simpa using (small _ init.1).2))
    (fun t _=>by rcases edges with ⟨l,r⟩|⟨l,r⟩;exact l ▸ r ▸ projected t;exact l ▸ r ▸ (projected t).symm)
    (fun t ht=>by
      rcases edges with ⟨l,r⟩|⟨l,r⟩
      · simpa only [l,r,basic,turn] using (show ‖p (normalizedMaterialLogRay z t 0)-p (normalizedMaterialLogRay z t k)‖≤_ by simpa only [basic,turn] using (bounds t ht).2)
      · rw [l,r,norm_sub_rev,basic,turn];exact (bounds t ht).2)
  rcases edges with ⟨l,r⟩|⟨l,r⟩
  · simpa only [l,r,basic,turn,ofReal_zero,add_zero] using result.2
  · simpa only [l,r,basic,turn,ofReal_zero,add_zero,norm_sub_rev (f (z+k • I)) (f z)] using result.2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_the_whole_deep_signed_spiral_the_actual_one_turn_horizontal_displacement_is_at_most_eight_times_radius_times_initial_sheet_slope_budget_times_initial_turn_slope_budget
