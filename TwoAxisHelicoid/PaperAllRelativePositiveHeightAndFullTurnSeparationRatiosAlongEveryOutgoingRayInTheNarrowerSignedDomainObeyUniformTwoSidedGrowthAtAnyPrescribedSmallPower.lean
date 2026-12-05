import TwoAxisHelicoid.PaperOnEverySufficientlyWideLogarithmicTubeTheRelativeSeparationOfTwoOrderedPhysicalMinimalGraphsGrowsByAtMostAnyPrescribedSmallPowerOfThePhysicalRadiusRatio
import TwoAxisHelicoid.PaperAtLargeLogarithmicRadiusEveryRadialRayInANarrowerSignedParabolicDomainHasArbitrarilyThickUniformLogarithmicTubesInsideTheFullPhysicalContinuation
import Mathlib.Analysis.Complex.Convex
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Topology Complex
theorem in_a_signed_quadratic_log_domain_every_ordered_minimal_pair_has_relative_separation_growing_at_most_at_any_prescribed_small_power_along_every_full_outgoing_ray_of_a_narrower_domain {L k τ α:ℝ}(lp:0<L)(sg:τ=1 ∨ τ= -1)(tk:0<τ/k)(ap:0<α):
    ∃X≥(2:ℝ),∀{f g:ℂ→ℝ},CMLogSeparationPair f g (primarySignedAngularDomain L k) →
    ∀z:ℂ,X<z.re → -(z.re^2/(640*L^2))<τ*z.im → ∀s≥(0:ℝ),
    let w:=z+(s:ℂ)
    let c:=minimalGraphSeparationHarnackConstant^2*Real.exp (α*s)
    g w-f w≤c*(g z-f z) ∧ g z-f z≤c*(g w-f w):=by
  obtain ⟨ρ,rp,har⟩:=ordered_minimal_log_graphs_on_any_sufficiently_wide_tube_have_two_sided_relative_separation_growth_at_every_prescribed_small_exponential_rate ap
  obtain ⟨X,x2,room⟩:=every_fixed_width_neighborhood_of_the_entire_outgoing_radial_ray_in_a_narrower_signed_quadratic_domain_lies_in_the_full_signed_domain_above_a_uniform_log_radius lp sg tk ρ rp.le
  refine ⟨X,x2,?_⟩
  intro f g pair z zx zy s sp w c
  let A:Set ℂ:={q:ℂ|z.re≤q.re} ∩ ({q:ℂ|q.im≤z.im}∩{q:ℂ|z.im≤q.im})
  have cv:Convex ℝ A:=(convex_halfSpace_re_ge _).inter ((convex_halfSpace_im_le _).inter (convex_halfSpace_im_ge _))
  have tube:∀q∈A,closedBall q ρ⊆primarySignedAngularDomain L k:=by
    intro q hq
    have ex:q=z+((q.re-z.re:ℝ):ℂ):=by
      apply Complex.ext
      · change q.re=z.re+(q.re-z.re);ring
      · simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using hq.2.1.antisymm hq.2.2
    exact ex ▸ room z zx zy (q.re-z.re) (sub_nonneg.mpr hq.1)
  have p:z∈A:=⟨le_refl z.re,le_refl z.im,le_refl z.im⟩
  have q:w∈A:=⟨by change z.re≤z.re+s;linarith,by simp [w],by simp [w]⟩
  have dist:‖w-z‖=s:=by simp [w,Real.norm_of_nonneg sp]
  have rev:‖z-w‖=s:=by rw [norm_sub_rev,dist]
  exact ⟨by simpa only [dist] using har pair cv tube w q z p,by simpa only [rev] using har pair cv tube z p w q⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.in_a_signed_quadratic_log_domain_every_ordered_minimal_pair_has_relative_separation_growing_at_most_at_any_prescribed_small_power_along_every_full_outgoing_ray_of_a_narrower_domain
