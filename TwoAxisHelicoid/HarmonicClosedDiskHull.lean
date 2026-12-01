import TwoAxisHelicoid.Vendor.Plateau.Analysis.Elliptic.Euclidean.MaximumPrinciple
import Mathlib.Analysis.Complex.Harmonic.Analytic

set_option autoImplicit false
namespace TwoAxisHelicoid
open Complex Set Metric Filter InnerProductSpace
open scoped Topology

/-- A scalar harmonic disk satisfies the boundary maximum principle,
including the parameter boundary. No nonvanishing differential is needed. -/
theorem harmonic_closed_disk_boundary_bound
    {f : ℂ → ℝ} {a : ℂ} {r C : ℝ} (positive : 0<r)
    (continuousF : ContinuousOn f (closedBall a r))
    (harmonic : HarmonicOnNhd f (ball a r))
    (boundary : ∀ z∈sphere a r, f z≤C) :
    ∀ z∈closedBall a r, f z≤C := by
  have compact : IsCompact (closure (ball a r)) := by
    rw [closure_ball a positive.ne']
    exact isCompact_closedBall a r
  have continuousClosure : ContinuousOn f (closure (ball a r)) := by
    rwa [closure_ball a positive.ne']
  have bound := DifferentialGeometry.Analysis.le_of_laplacian_nonneg_of_le_frontier
    compact continuousClosure.upperSemicontinuousOn
    (fun z hz => (harmonic z (by simpa only [isOpen_ball.interior_eq] using hz)).1)
    (fun z hz => (harmonic z
      (by simpa only [isOpen_ball.interior_eq] using hz)).2.self_of_nhds.ge)
    (fun z hz => boundary z (frontier_ball_subset_sphere hz))
  simpa only [closure_ball a positive.ne'] using bound

/-- Every actual continuous linear functional on a vector harmonic disk
is bounded by its boundary values, even at branch points. -/
theorem harmonic_closed_disk_linear_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : ℂ → E} {a : ℂ} {r C : ℝ} (positive : 0<r)
    (continuousU : ContinuousOn U (closedBall a r))
    (harmonic : HarmonicOnNhd U (ball a r))
    (L : E →L[ℝ] ℝ) (boundary : ∀ z∈sphere a r, L (U z)≤C) :
    ∀ z∈closedBall a r, L (U z)≤C :=
  harmonic_closed_disk_boundary_bound positive
    (L.continuous.comp_continuousOn continuousU)
    (fun z hz => (harmonic z hz).comp_CLM L) boundary

/-- The same argument preserves a genuine affine slab of any width. -/
theorem harmonic_closed_disk_slab_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : ℂ → E} {a : ℂ} {r c δ : ℝ} (positive : 0<r)
    (continuousU : ContinuousOn U (closedBall a r))
    (harmonic : HarmonicOnNhd U (ball a r))
    (L : E →L[ℝ] ℝ) (boundary : ∀ z∈sphere a r, |L (U z)-c|≤δ) :
    ∀ z∈closedBall a r, |L (U z)-c|≤δ := by
  have above := harmonic_closed_disk_boundary_bound positive
    ((L.continuous.comp_continuousOn continuousU).sub continuousOn_const)
    (fun z hz => ((harmonic z hz).comp_CLM L).sub (harmonicAt_const c))
    (fun z hz => (le_abs_self (L (U z)-c)).trans (boundary z hz))
  have below := harmonic_closed_disk_boundary_bound positive
    ((L.continuous.comp_continuousOn continuousU).sub continuousOn_const).neg
    (fun z hz => (((harmonic z hz).comp_CLM L).sub (harmonicAt_const c)).neg)
    (fun z hz => (neg_le_abs (L (U z)-c)).trans (boundary z hz))
  intro z hz
  have lower : -(L (U z)-c)≤δ := below z hz
  exact abs_le.mpr ⟨by linarith,above z hz⟩

/-- A harmonic disk whose boundary lies in a Euclidean closed ball
stays in that ball. This applies to ordinary Plateau disks without
assuming that they are embedded or unbranched. -/
theorem harmonic_closed_disk_ball_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : ℂ → E} {a : ℂ} {r R : ℝ} (positive : 0<r) (nonnegative : 0≤R)
    (continuousU : ContinuousOn U (closedBall a r))
    (harmonic : HarmonicOnNhd U (ball a r)) (c : E)
    (boundary : ∀ z∈sphere a r, dist (U z) c≤R) :
    ∀ z∈closedBall a r, dist (U z) c≤R := by
  intro z hz
  let v := U z-c
  have bound := harmonic_closed_disk_linear_bound positive
    (continuousU.sub continuousOn_const)
    (fun w hw => (harmonic w hw).sub (harmonicAt_const c))
    (innerSL ℝ v) (C := ‖v‖*R) (fun w hw => by
      change ⟪v,U w-c⟫_ℝ≤‖v‖*R
      exact (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using boundary w hw)
          (norm_nonneg v))) z hz
  change ⟪v,v⟫_ℝ≤‖v‖*R at bound
  rw [real_inner_self_eq_norm_sq] at bound
  rw [dist_eq_norm]
  change ‖v‖≤R
  nlinarith [norm_nonneg v]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.harmonic_closed_disk_slab_bound
#print axioms TwoAxisHelicoid.harmonic_closed_disk_ball_bound
