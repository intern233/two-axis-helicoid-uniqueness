import TwoAxisHelicoid.HarmonicClosedDiskHull
import TwoAxisHelicoid.HarmonicLocalMaximum
import Mathlib.Analysis.Analytic.Uniqueness

set_option autoImplicit false
namespace TwoAxisHelicoid
open Complex Set Metric Filter InnerProductSpace
open scoped Topology

/-- The strong maximum principle on an actual complex disk, obtained
from the harmonic local maximum principle and real analytic continuation. -/
theorem harmonic_disk_constant_of_interior_maximum
    {f : ℂ → ℝ} {a z : ℂ} {r : ℝ}
    (harmonic : HarmonicOnNhd f (ball a r)) (inside : z∈ball a r)
    (maximum : IsMaxOn f (ball a r) z) : EqOn f (fun _ => f z) (ball a r) := by
  have analytic : AnalyticOnNhd ℝ f (ball a r) :=
    fun w hw => _root_.HarmonicAt.analyticAt (harmonic w hw)
  exact analytic.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball a r).isPreconnected inside
    (harmonic_eventually_constant_at_local_max (harmonic z inside)
      (maximum.isLocalMax (isOpen_ball.mem_nhds inside)))

/-- Touching a bounding spatial sphere at an interior parameter point
forces a vector harmonic disk to be constant, including its boundary.
This does not use immersion or embeddedness. -/
theorem harmonic_closed_disk_constant_of_sphere_contact
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : ℂ → E} {a z : ℂ} {r R : ℝ} (positive : 0<r)
    (continuousU : ContinuousOn U (closedBall a r))
    (harmonic : HarmonicOnNhd U (ball a r)) (c : E)
    (bound : ∀ w∈closedBall a r, dist (U w) c≤R)
    (inside : z∈ball a r) (contact : dist (U z) c=R) :
    EqOn U (fun _ => U z) (closedBall a r) := by
  let v := U z-c
  let f := fun w => ⟪v,U w-c⟫_ℝ
  have normV : ‖v‖=R := by simpa only [dist_eq_norm] using contact
  have harmonicF : HarmonicOnNhd f (ball a r) :=
    fun w hw => ((harmonic w hw).sub (harmonicAt_const c)).comp_CLM (innerSL ℝ v)
  have normBound (w : ℂ) (hw : w∈ball a r) : ‖U w-c‖≤‖v‖ := by
    rw [normV]
    simpa only [dist_eq_norm] using bound w (ball_subset_closedBall hw)
  have maximum : IsMaxOn f (ball a r) z := by
    intro w hw
    change ⟪v,U w-c⟫_ℝ≤⟪v,v⟫_ℝ
    rw [real_inner_self_eq_norm_sq,pow_two]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (normBound w hw) (norm_nonneg v))
  have constantF := harmonic_disk_constant_of_interior_maximum harmonicF inside maximum
  have constantU : EqOn U (fun _ => U z) (ball a r) := by
    intro w hw
    have equal : ⟪v,U w-c⟫_ℝ=⟪v,v⟫_ℝ := constantF hw
    rw [real_inner_self_eq_norm_sq] at equal
    have square : ‖U w-c‖^2≤‖v‖^2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (normBound w hw)
    have zero : v-(U w-c)=0 := by
      apply norm_eq_zero.mp
      have identity := norm_sub_sq_real v (U w-c)
      rw [equal] at identity
      nlinarith [sq_nonneg ‖v-(U w-c)‖,norm_nonneg (v-(U w-c))]
    exact sub_left_inj.mp (show U w-c=U z-c from (sub_eq_zero.mp zero).symm)
  exact constantU.of_subset_closure continuousU continuousOn_const ball_subset_closedBall
    (by rw [closure_ball a positive.ne'])

/-- A nonconstant boundary excludes all interior contacts with the
bounding sphere. In particular this gives strict spatial confinement
for a harmonic Plateau disk, even if it has interior branch points. -/
theorem harmonic_closed_disk_strict_ball_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : ℂ → E} {a : ℂ} {r R : ℝ} (positive : 0<r) (nonnegative : 0≤R)
    (continuousU : ContinuousOn U (closedBall a r))
    (harmonic : HarmonicOnNhd U (ball a r)) (c : E)
    (boundary : ∀ z∈sphere a r, dist (U z) c≤R)
    (nonconstant : ∃ x∈sphere a r, ∃ y∈sphere a r, U x≠U y) :
    ∀ z∈ball a r, dist (U z) c<R := by
  have bound := harmonic_closed_disk_ball_bound positive nonnegative continuousU harmonic c boundary
  intro z hz
  by_contra notStrict
  have contact := le_antisymm (bound z (ball_subset_closedBall hz)) (le_of_not_gt notStrict)
  have constant := harmonic_closed_disk_constant_of_sphere_contact positive continuousU
    harmonic c bound hz contact
  obtain ⟨x,hx,y,hy,different⟩ := nonconstant
  exact different ((constant (sphere_subset_closedBall hx)).trans
    (constant (sphere_subset_closedBall hy)).symm)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.harmonic_closed_disk_constant_of_sphere_contact
#print axioms TwoAxisHelicoid.harmonic_closed_disk_strict_ball_bound
