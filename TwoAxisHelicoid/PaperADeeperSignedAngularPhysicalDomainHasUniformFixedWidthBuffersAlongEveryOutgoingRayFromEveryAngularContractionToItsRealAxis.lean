import TwoAxisHelicoid.PaperAtLargeLogarithmicRadiusEveryRadialRayInANarrowerSignedParabolicDomainHasArbitrarilyThickUniformLogarithmicTubesInsideTheFullPhysicalContinuation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex
theorem deep_inside_the_signed_spiral_all_fixed_width_tubes_along_outgoing_rays_from_every_angular_contraction_stay_simultaneously_in_the_physical_domain_and_the_three_quarters_slope_region {L S k τ:ℝ}(lp:0<L)(sp:0<S)(sg:τ=1 ∨ τ= -1)(tk:0<τ/k)(X ρ:ℝ)(rp:0≤ρ):
    ∃T≥(1:ℝ),∀z∈primarySignedAngularDomain T k,∀u:ℂ,u.re=z.re →
      min 0 (τ*z.im)≤τ*u.im → ∀t≥(0:ℝ),∀w∈closedBall (u+(t:ℂ)) ρ,
      w∈primarySignedAngularDomain S k ∧ X<w.re ∧ -(w.re^2/(640*L^2))<τ*w.im:=by
  let M:=max (max S (4*L)) (|X|+1)
  have sm:S≤M:=(le_max_left _ _).trans (le_max_left _ _)
  have lm:4*L≤M:=(le_max_right _ _).trans (le_max_left _ _)
  have xm:|X|+1≤M:=le_max_right _ _
  have mp:0<M:=sp.trans_le sm
  obtain ⟨H,_,tube⟩:=every_fixed_width_neighborhood_of_the_entire_outgoing_radial_ray_in_a_narrower_signed_quadratic_domain_lies_in_the_full_signed_domain_above_a_uniform_log_radius mp sg tk ρ rp
  let T:=max (max (4*M) H) 1
  have mt:4*M≤T:=(le_max_left _ _).trans (le_max_left _ _)
  have ht:H≤T:=(le_max_right _ _).trans (le_max_left _ _)
  have t1:(1:ℝ)≤T:=le_max_right _ _
  have tp:0<T:=zero_lt_one.trans_le t1
  refine ⟨T,t1,?_⟩
  intro z hz u ur ui t t0 w hw
  obtain ⟨zr,zi⟩:=(primarySignedAngularDomain_iff_signed_bound tp sg tk z).mp hz
  have htube:u.re^2/(80*T^2)≤u.re^2/(640*M^2):=by
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    nlinarith only [(sq_le_sq₀ (by positivity : 0≤4*M) tp.le).mpr mt,sq_nonneg M]
  have side: -(u.re^2/(640*M^2))<τ*u.im:=by
    refine lt_of_lt_of_le (lt_min ?_ ?_) ui
    · have pos:0<u.re:=by linarith only [zr,ur,tp]
      exact neg_lt_zero.mpr (div_pos (sq_pos_of_pos pos) (by positivity))
    · rw [←ur] at zi
      linarith
  have a:=tube u (by linarith only [ht,tp,zr,ur]) side t t0 hw
  obtain ⟨wr,wi⟩:=(primarySignedAngularDomain_iff_signed_bound mp sg tk w).mp a
  have ds:w.re^2/(80*M^2)≤w.re^2/(80*S^2):=div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr)
  have dl:w.re^2/(80*M^2)≤w.re^2/(640*L^2):=by
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    nlinarith only [(sq_le_sq₀ (by positivity : 0≤4*L) mp.le).mpr lm,sq_nonneg L]
  exact ⟨(primarySignedAngularDomain_iff_signed_bound sp sg tk w).mpr ⟨by linarith only [sm,wr],by linarith only [wi,ds]⟩,by linarith only [le_abs_self X,xm,wr,mp],by linarith only [dl,wi]⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.deep_inside_the_signed_spiral_all_fixed_width_tubes_along_outgoing_rays_from_every_angular_contraction_stay_simultaneously_in_the_physical_domain_and_the_three_quarters_slope_region
