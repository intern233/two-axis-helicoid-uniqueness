import TwoAxisHelicoid.TubeTrappedTrap
import TwoAxisHelicoid.TubeWallsPinchFree
import TwoAxisHelicoid.PlanarMinimalGraphSeparationEstimate

/-!
# R1′: a sheet of the stable disk between two walls (steps S2 and S3)

The audit study §4.12(A) proves R1′, which says that the middle sheet of the
stable disk cannot leave the walls. It does so by continuing the sheet over an
exhaustion. This file formalizes the two analytic steps of that continuation.

* **S2, no contact** (`f6_sheet_between_walls`). A sheet `v` with a trapped
  surface on each side of it near `p₀` is a wall for R1 on both sides, so it stays
  strictly between `u₁` and `u₃` on the whole preconnected set `V`. The hypotheses
  for the two pairs `(u₁, v)` and `(v, u₃)` come from `TrappedWalls.of_disk_walls`
  when `v`, like the walls, is a graph inside the open F6 disk.
* **S3, slope** (`sheet_slope_of_between`). A `C²` sheet lying between δ-Lipschitz
  walls along a segment of length `t` from `x`, with second directional
  derivatives bounded by `H`, satisfies `|∂_d v(x)| ≤ w(x)/t + 2δ + H t`. With
  `t = √(w/H)` this is `2δ + 2√(w H)`, the small slope of CM I Lemma I.0.9 in the
  thin region. It follows from the interpolation inequality of the CM II step
  (`planar_directional_derivative_interpolation`) and needs no Cheng–Yau estimate.

The remaining steps S1 (extension by a uniform radius from the curvature estimate)
and S4 (exhaustion and continuation of lifts through the F6 immersion) are
F6-geometric; see study §4.13.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Metric
open scoped Topology

/-- **R1′, step S2 (no contact).** -/
theorem f6_sheet_between_walls {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {U : Set ℂ} {u₁ v u₃ : ℂ → ℝ} {δ : ℝ}
    (lowerWalls : TrappedWalls Y U u₁ v δ) (upperWalls : TrappedWalls Y U v u₃ δ) {V : Set ℂ}
    {r : ℂ → ℝ} (lowerScale : TrappedScale Y U u₁ v V r)
    (upperScale : TrappedScale Y U v u₃ V r) (connected : IsPreconnected V) {p₀ : ℂ}
    (hp₀ : p₀ ∈ V) (below : u₁ p₀ < v p₀) (above : v p₀ < u₃ p₀)
    (presentBelow : TrappedPresence Y U u₁ v p₀ (r p₀))
    (presentAbove : TrappedPresence Y U v u₃ p₀ (r p₀)) :
    ∀ x ∈ V, u₁ x < v x ∧ v x < u₃ x := fun x hx =>
  ⟨(f6_walls_pinch_free lowerWalls lowerScale connected hp₀ below presentBelow x hx).1,
    (f6_walls_pinch_free upperWalls upperScale connected hp₀ above presentAbove x hx).1⟩

/-- **R1′, step S3 (slope from thinness).** -/
theorem sheet_slope_of_between {v u₁ u₃ : ℂ → ℝ} {S : Set ℂ}
    (smooth : ∀ y ∈ S, ContDiffAt ℝ 2 v y) {x d : ℂ} {t δ H : ℝ} (positive : 0 < t)
    (segment : ∀ s ∈ Icc (0 : ℝ) t, x + s • d ∈ S)
    (between : ∀ s ∈ Icc (0 : ℝ) t, u₁ (x + s • d) ≤ v (x + s • d) ∧ v (x + s • d) ≤ u₃ (x + s • d))
    (lipschitz : ∀ s ∈ Icc (0 : ℝ) t,
      |u₁ (x + s • d) - u₁ x| ≤ δ * s ∧ |u₃ (x + s • d) - u₃ x| ≤ δ * s)
    (second : ∀ s ∈ Icc (0 : ℝ) t, |fderiv ℝ (fun y => fderiv ℝ v y d) (x + s • d) d| ≤ H) :
    |fderiv ℝ v x d| ≤ (u₃ x - u₁ x) / t + 2 * δ + H * t := by
  set m : ℝ := (u₁ x + u₃ x) / 2 with hm
  have endpoint : t ∈ Icc (0 : ℝ) t := right_mem_Icc.mpr (le_of_lt positive)
  have nonnegative : 0 ≤ δ := by
    have bound := le_trans (abs_nonneg _) (lipschitz t endpoint).1
    nlinarith
  have smoothF : ∀ y ∈ S, ContDiffAt ℝ 2 (fun y => v y - m) y := fun y hy =>
    (smooth y hy).sub contDiffAt_const
  have derivative : ∀ y, fderiv ℝ (fun y => v y - m) y = fderiv ℝ v y := fun y =>
    fderiv_sub_const m
  have secondF : ∀ s ∈ Icc (0 : ℝ) t,
      |fderiv ℝ (fun y => fderiv ℝ (fun y => v y - m) y d) (x + s • d) d| ≤ H := by
    intro s hs
    have same : (fun y => fderiv ℝ (fun y => v y - m) y d) = fun y => fderiv ℝ v y d := by
      funext y
      rw [derivative y]
    rw [same]
    exact second s hs
  have boundF : ∀ s ∈ Icc (0 : ℝ) t, |v (x + s • d) - m| ≤ (u₃ x - u₁ x) / 2 + δ * t := by
    intro s hs
    obtain ⟨low, high⟩ := between s hs
    obtain ⟨l₁, l₃⟩ := lipschitz s hs
    have grow : δ * s ≤ δ * t := mul_le_mul_of_nonneg_left hs.2 nonnegative
    rw [abs_le] at l₁ l₃ ⊢
    constructor <;> linarith [l₁.1, l₁.2, l₃.1, l₃.2, hm]
  have main := planar_directional_derivative_interpolation smoothF positive segment boundF secondF
  rw [derivative x] at main
  have identity : 2 * ((u₃ x - u₁ x) / 2 + δ * t) / t = (u₃ x - u₁ x) / t + 2 * δ := by
    have expand : 2 * ((u₃ x - u₁ x) / 2 + δ * t) = (u₃ x - u₁ x) + (2 * δ) * t := by ring
    rw [expand, add_div, mul_div_cancel_right₀ _ (ne_of_gt positive)]
  rw [identity] at main
  exact main

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.f6_sheet_between_walls
#print axioms TwoAxisHelicoid.sheet_slope_of_between
