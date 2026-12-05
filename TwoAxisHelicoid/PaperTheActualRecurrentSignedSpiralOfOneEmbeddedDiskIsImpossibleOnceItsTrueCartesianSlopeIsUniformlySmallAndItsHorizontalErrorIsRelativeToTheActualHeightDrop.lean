import TwoAxisHelicoid.PaperTheGenuineRecurrentPhysicalReturnOrbitContradictsTheActualNormalizedHorizontalCoordinateOnEitherSignedParabolicExteriorHornFromOnlyLocalPhysicalSlopeAndSeparationEstimates
import TwoAxisHelicoid.PaperEveryActualSignedQuadraticAngularDomainContainsAGenuineSignedHerglotzHornWithAnArbitrarilyLargeUniformPhysicalNeighborhoodAndRadialThreshold
import TwoAxisHelicoid.PaperOneUniformBoundOnTheTrueCartesianSlopeAndARelativeOneTurnHorizontalErrorPayTheEntireOriginalPhysicalHeightCostThroughoutTheSignedTarget
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
/-- The entire obstruction in the variables of the actual spiral. One complementary disk coordinate is selected internally from its genuine horizontal decomposition. The geometric input uses one original signed domain and its physical slope, height decrease and correction estimates only. -/
theorem the_actual_signed_recurrent_spiral_is_impossible_on_one_embedded_disk_whenever_its_genuine_uniform_slope_and_relative_full_turn_error_budgets_are_small
    (Z E Y:ℂ→E3)(P:E3→ℂ)(H φ:E3→ℝ)(F A B:ℂ→ℂ)(α β U:E3→ℂ)(b:ℂ){R:ℝ}(rp:0<R)
    (S k:ℝ)(sp:0<S)(period:|k|=2*Real.pi)(a C:ℝ)(ap:0≤a)(as_:a≤1/8)(cp:0≤C)(paid:128*C*a^2≤1)
    (emb:Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)))(geo:∀w∈complexUnitDisk,HarmonicAt Z w ∧ Injective (fderiv ℝ Z w))
    (af:AnalyticOnNhd ℂ F complexUnitDisk)(aa:AnalyticOnNhd ℂ A complexUnitDisk)(ab:AnalyticOnNhd ℂ B complexUnitDisk)
    (height:∀w∈complexUnitDisk,(F w).re=H (Z w) ∧ (F w).im=φ (Z w))
    (horizontal:∀w∈complexUnitDisk,A w=α (Z w) ∧ B w=β (Z w) ∧ P (Z w)=A w+starRingEnd ℂ (B w))
    (choice:U=α ∨ U=fun q=>starRingEnd ℂ (β q)):
    let Ω:=primarySignedAngularDomain S k
    let h:=H∘E
    let p:=materialCartesianSlopeOfLogHeight h R
    let q:=materialHorizontalLogProjection R
    ContinuousOn E Ω → (∀z∈Ω,E z∈range (fun w:complexUnitDisk=>Z (w:ℂ)) ∧ P (E z)=q z ∧ 0<h z ∧ ContDiffAt ℝ ∞ E z ∧ DifferentiableAt ℝ h z) →
    (∀z∈Ω,DifferentiableAt ℝ (U∘E) z ∧ ∀v,fderiv ℝ (U∘E) z v=horizontalGraphConjugateError (p z) (v*q z)) →
    (∀z∈Ω,‖p z‖≤a ∧ ‖U (E z)-b‖≤4*a^2*‖q z‖ ∧ h (z+k • I)<h z ∧ ‖U (E z)-U (E (z+k • I))‖≤8*a*C*(h z-h (z+k • I))) →
    (∀z∈Ω,0≤z.im/k→E z=Y z) →
    (∃(j:ℕ→ℕ)(v:ℝ),StrictMono j ∧ ∀{M:ℝ}(u t:ℕ→ℝ),(∀i,0<u i ∧ u i≤M ∧ t i∈Icc (0:ℝ) 1)→
      Tendsto (fun i=>φ (Y ⟨u (j i),k*((j i:ℝ)+t (j i))⟩)) atTop (𝓝 v)) → False:=by
  intro Ω h p q ce data law budget agree recurrence
  have kn:k≠0:=by intro e;rw [e,abs_zero] at period;linarith [Real.pi_pos]
  obtain ⟨x,y,yp,xp,cover⟩:=every_true_signed_quadratic_angular_domain_contains_an_entire_signed_herglotz_horn_with_any_prescribed_uniform_buffer_beyond_any_radial_threshold sp kn 1 0 zero_le_one
  let V:=signedMaterialHorn x y k
  have room:∀w∈V,closedBall w 1⊆Ω:=fun w hw _ ht=>(cover w hw _ ht).2
  obtain ⟨W,aw,ori⟩:∃W:ℂ→ℂ,AnalyticOnNhd ℂ W complexUnitDisk ∧ ((∀w∈complexUnitDisk,W w=P (Z w)-U (Z w)) ∨ ∀w∈complexUnitDisk,starRingEnd ℂ (W w)=P (Z w)-U (Z w)):=by
    rcases choice with u|u
    · refine ⟨B,ab,Or.inr ?_⟩
      intro w hw
      obtain ⟨l,_,con⟩:=horizontal w hw
      rw [con,u,←l]
      abel
    · refine ⟨A,aa,Or.inl ?_⟩
      intro w hw
      obtain ⟨_,r,con⟩:=horizontal w hw
      rw [con,u,r];simp
  have scalar:4*a^2≤1/16:=by nlinarith [mul_nonneg (sub_nonneg.mpr as_) (show 0≤1/8+a by linarith)]
  have clamp(z:ℂ)(hz:z∈Ω):‖b-U (E z)‖≤‖q z‖/16:=by
    rw [norm_sub_rev]
    exact (budget z hz).2.1.trans ((mul_le_mul_of_nonneg_right scalar (norm_nonneg _)).trans_eq (by ring))
  have dec:=a_uniform_genuine_cartesian_slope_bound_and_a_relative_true_full_turn_horizontal_error_pay_the_entire_local_physical_order_budget_on_every_quarter_disk h (U∘E) rp k V Ω room (fun _ hw=>signedMaterialHorn_one_turn kn hw) a C ap cp paid (fun z hz=>(data z hz).2.2.2.2) (fun z hz=>(budget z hz).1) (fun z hz=>by simpa only [Complex.real_smul] using (budget z hz).2.2.1) (fun z hz=>by rw [norm_sub_rev];simpa only [comp_apply,Complex.real_smul] using (budget z hz).2.2.2)
  exact the_recurrent_true_physical_spiral_and_its_same_leaf_horizontal_conjugates_rule_out_a_signed_exterior_horn_using_only_the_true_local_slope_and_one_turn_height_separation_budget Z E Y P H φ F W U p b rp Ω (primarySignedAngularDomain_open _ _) x y 1 k (by linarith) zero_lt_one (by linarith) period room emb geo ce (fun z hz=>(data z hz).1) (fun z hz=>(data z hz).2.2.2.1) af aw height ori (fun z hz=>(data z hz).2.1) (fun z hz=>(data z hz).2.2.1) (fun z hz=>⟨clamp z hz,(budget z hz).1.trans (by linarith),law z hz⟩) dec agree recurrence
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_signed_recurrent_spiral_is_impossible_on_one_embedded_disk_whenever_its_genuine_uniform_slope_and_relative_full_turn_error_budgets_are_small
