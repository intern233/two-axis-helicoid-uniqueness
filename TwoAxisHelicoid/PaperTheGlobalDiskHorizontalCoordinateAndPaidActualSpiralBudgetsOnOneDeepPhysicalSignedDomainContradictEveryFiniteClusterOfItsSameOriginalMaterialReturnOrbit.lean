import TwoAxisHelicoid.PaperTheGenuineRecurrentPhysicalReturnOrbitContradictsTheActualNormalizedHorizontalCoordinateOnEitherSignedParabolicExteriorHornFromOnlyLocalPhysicalSlopeAndSeparationEstimates
import TwoAxisHelicoid.PaperEveryActualSignedQuadraticAngularDomainContainsAGenuineSignedHerglotzHornWithAnArbitrarilyLargeUniformPhysicalNeighborhoodAndRadialThreshold
import TwoAxisHelicoid.PaperOneUniformBoundOnTheTrueCartesianSlopeAndARelativeOneTurnHorizontalErrorPayTheEntireOriginalPhysicalHeightCostThroughoutTheSignedTarget
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
/-- This form consumes the exact signed open domain, complementary horizontal disk coordinate and uniform budgets delivered by the physical minimal graph estimates. -/
theorem the_actual_global_disk_horizontal_coordinate_and_the_paid_true_spiral_budgets_on_any_deep_physical_signed_domain_exclude_every_finite_cluster_along_its_same_original_return_orbit
    (Z E Y:ℂ→E3)(P:E3→ℂ)(H φ:E3→ℝ)(F W:ℂ→ℂ)(U:E3→ℂ)(b:ℂ){R:ℝ}(rp:0<R)
    (source:Set ℂ)(Q k:ℝ)(qp:0<Q)(period:|k|=2*Real.pi)(a C:ℝ)(ap:0<a)(cp:0<C)(a8:a≤1/8)(paid:128*C*a^2≤1)
    (emb:Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)))(geo:∀w∈complexUnitDisk,HarmonicAt Z w ∧ Injective (fderiv ℝ Z w))
    (af:AnalyticOnNhd ℂ F complexUnitDisk)(aw:AnalyticOnNhd ℂ W complexUnitDisk)
    (height:∀w∈complexUnitDisk,(F w).re=H (Z w) ∧ (F w).im=φ (Z w))
    (ori:(∀w∈complexUnitDisk,W w=P (Z w)-U (Z w)) ∨ ∀w∈complexUnitDisk,starRingEnd ℂ (W w)=P (Z w)-U (Z w)):
    let Ω:=primarySignedAngularDomain Q k
    let h:=H∘E
    let p:=materialCartesianSlopeOfLogHeight h R
    let q:=materialHorizontalLogProjection R
    ContinuousOn E source → (∀z∈source,E z∈range (fun w:complexUnitDisk=>Z (w:ℂ)) ∧ P (E z)=q z ∧ 0<h z) →
    (∀z∈Ω,z∈source ∧ ContDiffAt ℝ ∞ E z ∧ DifferentiableAt ℝ h z ∧ ‖p z‖≤a ∧ ‖b-U (E z)‖≤‖q z‖/16 ∧ DifferentiableAt ℝ (U∘E) z ∧
      (∀v,fderiv ℝ (U∘E) z v=horizontalGraphConjugateError (p z) (v*q z)) ∧ h (z+k • I)<h z ∧ ‖U (E (z+k • I))-U (E z)‖≤8*a*C*(h z-h (z+k • I))) →
    (∀z∈source,0≤z.im/k→E z=Y z) →
    (∃(j:ℕ→ℕ)(v:ℝ),StrictMono j ∧ ∀{M:ℝ}(u t:ℕ→ℝ),(∀i,0<u i ∧ u i≤M ∧ t i∈Icc (0:ℝ) 1)→
      Tendsto (fun i=>φ (Y ⟨u (j i),k*((j i:ℝ)+t (j i))⟩)) atTop (𝓝 v)) → False:=by
  intro Ω h p q ce data budget agree recurrence
  have kn:k≠0:=by intro e;rw [e,abs_zero] at period;linarith [Real.pi_pos]
  obtain ⟨x,y,yp,xp,cover⟩:=every_true_signed_quadratic_angular_domain_contains_an_entire_signed_herglotz_horn_with_any_prescribed_uniform_buffer_beyond_any_radial_threshold qp kn 1 0 zero_le_one
  let V:=signedMaterialHorn x y k
  have room:∀w∈V,closedBall w 1⊆Ω:=fun w hw _ ht=>(cover w hw _ ht).2
  have inc:Ω⊆source:=fun z hz=>(budget z hz).1
  have diff(z:ℂ)(hz:z∈Ω):DifferentiableAt ℝ h z:=(budget z hz).2.2.1
  have slope(z:ℂ)(hz:z∈Ω):‖p z‖≤a:=(budget z hz).2.2.2.1
  have ord(z:ℂ)(hz:z∈Ω):h (z+(k:ℂ)*I)<h z:=by simpa only [Complex.real_smul] using (budget z hz).2.2.2.2.2.2.2.1
  have err(z:ℂ)(hz:z∈Ω):‖(U∘E) (z+(k:ℂ)*I)-(U∘E) z‖≤8*a*C*(h z-h (z+(k:ℂ)*I)):=by simpa only [comp_apply,Complex.real_smul] using (budget z hz).2.2.2.2.2.2.2.2
  have dec:=a_uniform_genuine_cartesian_slope_bound_and_a_relative_true_full_turn_horizontal_error_pay_the_entire_local_physical_order_budget_on_every_quarter_disk h (U∘E) rp k V Ω room (fun _ hw=>signedMaterialHorn_one_turn kn hw) a C ap.le cp.le paid diff slope ord err
  apply the_recurrent_true_physical_spiral_and_its_same_leaf_horizontal_conjugates_rule_out_a_signed_exterior_horn_using_only_the_true_local_slope_and_one_turn_height_separation_budget Z E Y P H φ F W U p b rp Ω (primarySignedAngularDomain_open _ _) x y 1 k (by linarith) zero_lt_one (by linarith) period room emb geo (ce.mono inc) (fun z hz=>(data z (inc hz)).1) (fun z hz=>(budget z hz).2.1) af aw height ori (fun z hz=>(data z (inc hz)).2.1) (fun z hz=>(data z (inc hz)).2.2) ?_ dec (fun z hz=>agree z (inc hz)) recurrence
  intro z hz
  obtain ⟨_,_,_,small,clamp,d,eq,_,_⟩:=budget z hz
  exact ⟨clamp,small.trans (by linarith),d,eq⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_global_disk_horizontal_coordinate_and_the_paid_true_spiral_budgets_on_any_deep_physical_signed_domain_exclude_every_finite_cluster_along_its_same_original_return_orbit
