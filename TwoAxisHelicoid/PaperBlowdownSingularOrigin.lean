import TwoAxisHelicoid.PaperTwoAxisNonflat
import TwoAxisHelicoid.PaperBlowdownSingularSet

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology
open scoped Topology

/-- For every shrinking sequence, every curvature singular set with
the proved local regular-region bounds contains the origin. Thus the
nonempty-singular-set prerequisite does not depend on an unbounded
original-curvature branch. Nonflatness is derived from the raw two-axis
topology, not assumed. -/
theorem paper_two_axis_blowdown_singular_origin (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t,0,0] : Fin 3 → ℝ)∈range s.position)
    (vertical : ∀ t : ℝ, (![0,0,t] : Fin 3 → ℝ)∈range s.position)
    (a : ℕ → ℝ) (positive : ∀ n, 0<a n) (shrinks : Tendsto a atTop (𝓝 0))
    {S : Set E3}
    (regular : ∀ x∉S, ∃ V∈𝓝 x, ∃ K : ℝ, ∀ᶠ n in atTop,
      ∀ p : s.carrier, a n • coordinateToEuclidean (s.position p)∈V →
        surfaceCurvatureScale (fun q => a n • s.position q) p≤K) : (0:E3)∈S := by
  obtain ⟨p,curved⟩ := paper_two_axis_has_positive_curvature s horizontal vertical
  have positiveLimit : Tendsto a atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨shrinks,Eventually.of_forall positive⟩
  have inverse := tendsto_inv_nhdsGT_zero.comp positiveLimit
  have diverges := inverse.const_mul_atTop curved
  have actual : Tendsto (fun n => surfaceCurvatureScale (fun q => a n • s.position q) p) atTop atTop := by
    have equal (n : ℕ) : surfaceCurvatureScale (fun q => a n • s.position q) p=
        surfaceCurvatureScale s.position p*(a n)⁻¹ := by
      simpa only [sub_zero,div_eq_mul_inv] using positive_surface_dilation_curvature
        s.regular_charts s.minimal (positive n) 0 p
    simpa only [equal,Function.comp_def] using diverges
  have converges : Tendsto (fun n => a n • coordinateToEuclidean (s.position p)) atTop (𝓝 (0:E3)) := by
    simpa only [zero_smul] using shrinks.smul_const (coordinateToEuclidean (s.position p))
  exact curvature_blowup_seed_mem_singular regular (fun _ => p) converges actual

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_two_axis_blowdown_singular_origin
