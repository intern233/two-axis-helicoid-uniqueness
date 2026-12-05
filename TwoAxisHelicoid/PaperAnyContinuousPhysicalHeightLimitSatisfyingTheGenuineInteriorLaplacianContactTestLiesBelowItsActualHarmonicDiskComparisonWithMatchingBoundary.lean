import TwoAxisHelicoid.PaperTheActualLocalLinearizedPhysicalOperatorsOnMovingLogarithmicChartsConvergeOnEveryFixedSmoothTestToItsGenuineEuclideanLaplacian
import TwoAxisHelicoid.PoissonDiskBoundary
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Laplacian
open scoped Topology ContDiff
theorem the_euclidean_laplacian_of_a_real_quadratic_horizontal_barrier (a:ℝ)(z:ℂ):
    (Δ (fun w:ℂ=>a*w.re^2)) z=2*a:=by
  let Q(w:ℂ):=a*w.re^2
  have sm:ContDiff ℝ 2 Q:=contDiff_const.mul (Complex.reCLM.contDiff.pow 2)
  have deriv(w:ℂ):HasFDerivAt Q ((a*(2*w.re)) • Complex.reCLM) w:=by
    simpa only [Q,Nat.cast_ofNat,Nat.reduceSub,pow_one,nsmul_eq_mul,smul_smul] using! (Complex.reCLM.hasFDerivAt (x:=w) |>.pow 2 |>.const_smul a)
  have dx:parabolicD 0 Q=fun w=> (2*a)*w.re:=by
    funext w
    rw [parabolicD,(deriv w).fderiv]
    change (a*(2*w.re))*1=2*a*w.re
    ring
  have dy:parabolicD 1 Q=fun _=>0:=by
    funext w
    rw [parabolicD,(deriv w).fderiv]
    change (a*(2*w.re))*0=0
    ring
  rw [←real_logarithmic_coordinate_trace_is_the_euclidean_laplacian_of_any_twice_continuously_differentiable_test (sm.contDiffAt (x:=z)),dx,dy]
  unfold parabolicD
  rw [(show HasFDerivAt (fun w:ℂ=>2*a*w.re) ((2*a) • Complex.reCLM) z from Complex.reCLM.hasFDerivAt.const_smul (2*a)).fderiv]
  simp [parabolicBasis]
theorem a_continuous_height_satisfying_the_genuine_smooth_upper_contact_test_is_bounded_by_its_harmonic_comparison_on_the_entire_closed_disk
    (u H:ℂ→ℝ)(c:ℂ){r:ℝ}(_rp:0<r)(hc:ContinuousOn H (closedBall c r))(hh:HarmonicOnNhd H (ball c r))
    (boundary:∀q∈sphere c r,u q≤H q)
    (contact:∀φ:ℂ→ℝ,ContinuousOn φ (closedBall c r) → (∀z∈ball c r,ContDiffAt ℝ 2 φ z) →
      ∀p∈closedBall c r,(∀w∈sphere c r,u w-φ w<u p-φ p) → ∃z∈ball c r,0≤(Δ φ) z):
    ∀p∈closedBall c r,u p≤H p:=by
  intro p hp
  by_contra! gap
  let K:=closedBall c r
  let g:=u p-H p
  have gp:0<g:=sub_pos.mpr gap
  obtain ⟨B,bd⟩:=(isCompact_closedBall c r).exists_bound_of_continuousOn (f:=fun w:ℂ=>w.re^2) (Complex.continuous_re.pow 2).continuousOn
  let a:=g/(2*(|B|+1))
  have den:0<2*(|B|+1):=by positivity
  have ap:0<a:=div_pos gp den
  have small:a*(|B|+1)=g/2:=by dsimp only [a];field_simp
  let Q(w:ℂ):=a*w.re^2
  have sc:ContDiff ℝ 2 Q:=contDiff_const.mul (Complex.reCLM.contDiff.pow 2)
  let φ(w:ℂ):=H w-Q w
  have cp:ContinuousOn φ K:=hc.sub sc.continuous.continuousOn
  have smooth(w:ℂ)(hw:w∈ball c r):ContDiffAt ℝ 2 φ w:=(hh w hw).1.sub sc.contDiffAt
  have lower: g≤u p-φ p:=by dsimp only [g,φ,Q];linarith only [mul_nonneg ap.le (sq_nonneg p.re)]
  have upper(w:ℂ)(hw:w∈sphere c r):u w-φ w<u p-φ p:=by
    have size:w.re^2≤B:=(le_abs_self _).trans (bd w (sphere_subset_closedBall hw))
    have ql:Q w≤g/2:=(mul_le_mul_of_nonneg_left (size.trans (by linarith only [le_abs_self B])) ap.le).trans_eq small
    have h:=boundary w hw
    dsimp only [φ] at *
    linarith only [ql,gp,lower,h]
  obtain ⟨z,iz,wrong⟩:=contact φ cp smooth p hp upper
  have tr:(Δ φ) z=(Δ H) z-(Δ Q) z:=(hh z iz).1.laplacian_sub sc.contDiffAt
  rw [tr,(hh z iz).2.eq_of_nhds,the_euclidean_laplacian_of_a_real_quadratic_horizontal_barrier] at wrong
  change 0≤0-2*a at wrong
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_continuous_height_satisfying_the_genuine_smooth_upper_contact_test_is_bounded_by_its_harmonic_comparison_on_the_entire_closed_disk
