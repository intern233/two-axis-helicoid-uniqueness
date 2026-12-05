import TwoAxisHelicoid.PaperAllHeightPowerCharts
import TwoAxisHelicoid.PaperSignedHeightCriticalFiberCountability
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology

/-- A real harmonic height has either a constant germ or no critical
points on some entire punctured closed neighborhood. -/
theorem harmonic_height_is_locally_constant_or_differential_nonzero_on_a_punctured_closed_disk
    (h:ℂ→ℝ)(z:ℂ)(reg:HarmonicAt h z):
    (∀ᶠ w in 𝓝 z,h w=h z) ∨
      ∃r:ℝ,0<r ∧ ∀w∈closedBall z r,w≠z→fderiv ℝ h w≠0:=by
  obtain ⟨R,Rp,sub⟩:=Metric.mem_nhds_iff.mp ((isOpen_setOfPred_harmonicAt (f:=h)).mem_nhds reg)
  have harm:HarmonicOnNhd h (ball z R):=fun _ hw=>sub hw
  obtain ⟨f,an,equal⟩:=harm.exists_analyticOnNhd_ball_re_eq
  have hz:z∈ball z R:=mem_ball_self Rp
  rcases (an z hz).deriv.eventually_eq_zero_or_eventually_ne_zero with van|nz
  · left
    obtain ⟨r,rp,all⟩:=Metric.mem_nhds_iff.mp (van.and (isOpen_ball.mem_nhds hz))
    obtain ⟨k,con⟩:=isOpen_ball.exists_is_const_of_deriv_eq_zero (convex_ball z r).isPreconnected
      (fun w hw=>(an w (all hw).2).differentiableAt.differentiableWithinAt) (fun w hw=>(all hw).1)
    filter_upwards [ball_mem_nhds z rp] with w hw
    exact (equal (all hw).2).symm.trans ((congrArg re ((con w hw).trans (con z (mem_ball_self rp)).symm)).trans (equal hz))
  · right
    obtain ⟨r,rp,all⟩:=Metric.mem_nhds_iff.mp ((eventually_nhdsWithin_iff.mp nz).and (isOpen_ball.mem_nhds hz))
    refine ⟨r/2,half_pos rp,?_⟩
    intro w hw different zero
    have pair:=all (closedBall_subset_ball (half_lt_self rp) hw)
    have fw:deriv f w≠0:=pair.1 different
    have eq:h=ᶠ[𝓝 w] fun y=>(f y).re:=eventually_of_mem (isOpen_ball.mem_nhds pair.2) (fun _ hy=>(equal hy).symm)
    have der:HasFDerivAt h (reCLM.comp (((1:ℂ→L[ℂ]ℂ).smulRight (deriv f w)).restrictScalars ℝ)) w:=by
      apply HasFDerivAt.congr_of_eventuallyEq _ eq
      exact reCLM.hasFDerivAt.comp w ((an w pair.2).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
    have bad:=congrArg (fun T:ℂ→L[ℝ]ℝ=>T (deriv f w)⁻¹) (der.fderiv.symm.trans zero)
    simp [fw] at bad
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.harmonic_height_is_locally_constant_or_differential_nonzero_on_a_punctured_closed_disk
