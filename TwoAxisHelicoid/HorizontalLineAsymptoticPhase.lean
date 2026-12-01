import TwoAxisHelicoid.HelicoidAsymptoticLines

namespace TwoAxisHelicoid
open Complex Set Filter Metric
open scoped Topology

/-- A complete horizontal line which approaches a helicoid in positional
distance has its direction equal, up to a real multiple, to the ruling at
its height. Only positional asymptotics are used. -/
theorem horizontal_line_approaching_helicoid_phase {S : Set (Fin 3 → ℝ)}
    {α : ℝ} (approaches : ApproachesSetAtInfinity S (range (axisRuledHelicoid I α 0)))
    (A V : Fin 3 → ℝ) (horizontal : V 2 = 0) (nonzero : V ≠ 0)
    (line : ∀ t : ℝ, A + t • V ∈ S) :
    V 0 * Real.sin (α * A 2) = V 1 * Real.cos (α * A 2) := by
  let p := fun n : ℕ => A + ((n : ℝ) + 1) • V
  obtain ⟨q, onHelicoid, close⟩ := approaches.exists_sequence (range_nonempty _)
    (fun n => line ((n : ℝ) + 1)) (affine_ray_norm_tendsto_atTop A V nonzero)
  have height : Tendsto (fun n => q n 2) atTop (𝓝 (A 2)) := by
    have h := ((continuous_apply (2 : Fin 3)).continuousAt.tendsto.comp close).add
      (tendsto_const_nhds (x := A 2))
    simpa only [Function.comp_apply, Pi.zero_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      horizontal, mul_zero, add_zero, zero_add, sub_add_cancel] using h
  have phase := (tendsto_const_nhds (x := α)).mul height
  have equation (n : ℕ) :
      (q n 0 / ((n : ℝ) + 1)) * Real.sin (α * q n 2) =
        (q n 1 / ((n : ℝ) + 1)) * Real.cos (α * q n 2) := by
    have h := normalized_helicoid_side_identity (onHelicoid n)
    field_simp
    exact h
  have left := (affine_ray_normalized_coordinate_limit A V close 0).mul
    (Real.continuous_sin.continuousAt.tendsto.comp phase)
  have right := (affine_ray_normalized_coordinate_limit A V close 1).mul
    (Real.continuous_cos.continuousAt.tendsto.comp phase)
  exact tendsto_nhds_unique left (right.congr fun n => (equation n).symm)

/-- The phase equation is exactly the assertion that the horizontal
direction is a scalar multiple of the corresponding unit ruling. -/
theorem horizontal_direction_from_phase (V : Fin 3 → ℝ) (θ : ℝ)
    (horizontal : V 2 = 0)
    (phase : V 0 * Real.sin θ = V 1 * Real.cos θ) :
    V = (V 0 * Real.cos θ + V 1 * Real.sin θ) • ![Real.cos θ, Real.sin θ, 0] := by
  have circle := Real.sin_sq_add_cos_sq θ
  ext j
  fin_cases j
  · change V 0 = (V 0 * Real.cos θ + V 1 * Real.sin θ) * Real.cos θ
    linear_combination -V 0 * circle + Real.sin θ * phase
  · change V 1 = (V 0 * Real.cos θ + V 1 * Real.sin θ) * Real.sin θ
    linear_combination -V 1 * circle - Real.cos θ * phase
  · change V 2 = (V 0 * Real.cos θ + V 1 * Real.sin θ) * 0
    rwa [mul_zero]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.horizontal_line_approaching_helicoid_phase
#print axioms TwoAxisHelicoid.horizontal_direction_from_phase
