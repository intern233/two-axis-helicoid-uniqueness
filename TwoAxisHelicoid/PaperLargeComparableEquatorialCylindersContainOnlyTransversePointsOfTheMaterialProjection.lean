import TwoAxisHelicoid.PaperComparableEquatorialCylindersHaveAUniformPhysicalBallAwayFromTheAxis
import TwoAxisHelicoid.PaperOriginalSmallTiltDisksDoNotRequireAnOrientedNormalChoice
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Every sheet in a sufficiently distant equatorial cylinder has nonzero
signed transverse component, uniformly with respect to the chosen radius. -/
theorem distant_comparable_equatorial_cylinders_only_contain_projection_regular_points
    {T:Type*}(X N:T→E3){m:E3}(mu:‖m‖=1)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:T,R≤‖X p‖→
      κ≤‖‖X p‖⁻¹ • X p-inner ℝ (‖X p‖⁻¹ • X p) m • m‖→‖N p-m‖<ε ∨ ‖N p+m‖<ε):
    ∃B>0,∀r≥B,∀p:T,r/2≤‖fixedNormalProjection m (X p)‖→
      ‖fixedNormalProjection m (X p)‖≤2*r→|inner ℝ m (X p)|≤r→inner ℝ m (N p)≠0:=by
  obtain ⟨R,rp,flat⟩:=tilt (1/16:ℝ) (by norm_num) (1/4:ℝ) (by norm_num)
  refine ⟨4*R,by positivity,?_⟩
  intro r big p lo hi ht zero
  have pr:0<r:=(by positivity : 0<4*R).trans_le big
  have flip:|inner ℝ (X p) m|≤r:=by rw [real_inner_comm m (X p)];exact ht
  obtain ⟨far,away⟩:=comparable_equatorial_cylinders_allow_uniform_balls_off_the_axis mu pr lo hi flip (y:=X p)
    (by rw [dist_self];positivity)
  rcases flat p (by linarith only [far,big]) away.le with plus|minus
  · have bound:=unit_normal_close_implies_lift_cutoff mu plus.le
    rw [zero] at bound;norm_num at bound
  · have bound:=unit_normal_close_implies_lift_cutoff (show ‖-m‖=1 by rw [norm_neg,mu])
      (show ‖N p-(-m)‖≤1/4 by simpa only [sub_neg_eq_add] using minus.le)
    rw [inner_neg_left,zero] at bound;norm_num at bound
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.distant_comparable_equatorial_cylinders_only_contain_projection_regular_points
