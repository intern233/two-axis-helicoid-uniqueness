import TwoAxisHelicoid.PaperAntistokesMixedProfile
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper

open Set Filter Topology Metric Complex

/-- A fixed mixed associate has a positive uniform velocity distance from
every injective planar trace on the same fixed interval. The constant does
not depend on the trace or its parametrized position at the origin. -/
theorem mixed_level_velocity_separation (k : ℝ) (hk : k ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (X D : ℝ → ℝ × ℝ),
      InjOn X (Ioo (-(2 * Real.pi)) (2 * Real.pi)) →
      (∀ t ∈ Icc (-(2 * Real.pi)) (2 * Real.pi), HasDerivAt X (D t) t) →
      ∃ t ∈ Icc (-(2 * Real.pi)) (2 * Real.pi),
        ε ≤ dist (D t) (associateLogVelocity k ⟨k*t,t⟩) := by
  classical
  by_contra! counterexample
  let K := Icc (-(2 * Real.pi)) (2 * Real.pi)
  let V := fun t : ℝ => associateLogVelocity k ⟨k*t,t⟩
  let δ := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have pos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  choose X D inj diff close using fun n : ℕ => counterexample (δ n) (pos n)
  let velocities (n : ℕ) := K.piecewise (D n) V
  have limit : TendstoUniformly velocities V atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε ep
    have small : ∀ᶠ n in atTop, δ n < ε :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const ep
    filter_upwards [small] with n hn t
    by_cases ht : t ∈ K
    · simpa [velocities,ht,V,dist_comm] using (close n t ht).trans hn
    · simpa [velocities,ht] using ep
  have measurement (n : ℕ) (t : ℝ) (ht : t ∈ K) :
      HasDerivAt (X n) (velocities n t) t := by
    simpa [velocities,ht] using diff n t ht
  obtain ⟨n,t,ht,u,hu,ne,eq⟩ :=
    (mixed_level_velocity_limit_forces_collision hk X velocities
      limit.tendstoLocallyUniformly measurement).exists
  exact ne (inj n ht hu eq)

/-- This obstruction is measured directly on one actual Weierstrass immersion,
along a horizontal physical level. No assumed pole order, convergence of an
end family, or expansion of its logarithmic Gauss map occurs in the statement. -/
theorem embedded_height_level_velocity_gap (k : ℝ) (hk : k ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {U : Set ℂ} (X : ℂ → Fin 3 → ℝ)
      (w : ℂ) (a : ℝ), a ≠ 0 → InjOn X U → (∀ z ∈ U, X z 2 = z.re) →
      MapsTo (associateHeightTrack w a) (Icc (-(2 * Real.pi)) (2 * Real.pi)) U →
      ∀ L : ℝ → ℂ, (∀ t ∈ Icc (-(2 * Real.pi)) (2 * Real.pi),
        HasFDerivAt X (nullRealDerivative (weierstrassTriple (exp (L t)) 1))
          (associateHeightTrack w a t)) →
      ∃ t ∈ Icc (-(2 * Real.pi)) (2 * Real.pi),
        ε ≤ dist (associateLogVelocity k (L t)) (associateLogVelocity k ⟨k*t,t⟩) := by
  obtain ⟨ε,pos,separation⟩ := mixed_level_velocity_separation k hk
  refine ⟨ε,pos,?_⟩
  intro U X w a ha injective height maps L data
  let curve := fun t : ℝ => associateHorizontalProjection a k (X (associateHeightTrack w a t))
  apply separation curve (fun t => associateLogVelocity k (L t))
  · exact (associate_physical_track_injective (k := k) ha maps injective height).mono Ioo_subset_Icc_self
  · intro t ht
    exact actual_associate_height_track_velocity w (L t) ha k t (data t ht)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.mixed_level_velocity_separation
#print axioms TwoAxisHelicoid.Paper.embedded_height_level_velocity_gap
