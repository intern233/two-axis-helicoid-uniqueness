import TwoAxisHelicoid.OriginalHorizontalLineReflection
import TwoAxisHelicoid.HorizontalLineAsymptoticPhase
import TwoAxisHelicoid.OriginalPositionalHelicoid

namespace TwoAxisHelicoid
open Complex Set Topology

private theorem affine_line_center_and_scale (A C V D : Fin 3 → ℝ) (t k : ℝ)
    (center : A + t • V = C) (direction : V = k • D) (nonzero : k ≠ 0) :
    range (fun r : ℝ => A + r • V) = range (fun r : ℝ => C + r • D) := by
  ext x
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨(r-t)*k, ?_⟩
    change C + ((r-t)*k) • D = A + r • V
    rw [← center, mul_smul, ← direction, sub_smul]
    abel
  · rintro ⟨r, rfl⟩
    refine ⟨t+r/k, ?_⟩
    change A + (t+r/k) • V = C + r • D
    rw [add_smul, ← add_assoc, center, direction, smul_smul, div_mul_cancel₀ _ nonzero]

private theorem unit_horizontal_vector_ne_zero {c : ℂ} (unit : ‖c‖ = 1) :
    (![c.re, c.im, 0] : Fin 3 → ℝ) ≠ 0 := by
  intro zero
  have re : c.re = 0 := congrFun zero 0
  have im : c.im = 0 := congrFun zero 1
  have cz : c = 0 := Complex.ext re im
  simp [cz] at unit

/-- Every horizontal line of the original positional candidate is exactly
the central helicoid ruling at that line's height. This derives intersection
with the vertical axis from reflection and weak positional asymptotics. -/
theorem original_horizontal_line_is_reference_ruling (s : OriginalPositionallyAsymptoticHelicoid)
    (c : ℂ) (unit : ‖c‖ = 1) (A : Fin 3 → ℝ)
    (line : ∀ r : ℝ, A + r • ![c.re,c.im,0] ∈ range s.position) :
    range (fun r : ℝ => A + r • ![c.re,c.im,0]) =
      range (fun r : ℝ => (![0,0,A 2] : Fin 3 → ℝ) +
        r • ![Real.cos (s.axes.pitch*A 2), Real.sin (s.axes.pitch*A 2), 0]) := by
  let V : Fin 3 → ℝ := ![c.re,c.im,0]
  let θ := s.axes.pitch * A 2
  let k := V 0 * Real.cos θ + V 1 * Real.sin θ
  have nonzero : V ≠ 0 := unit_horizontal_vector_ne_zero unit
  obtain ⟨f, reflected, _⟩ := original_horizontal_line_reflection s.toOriginalSmoothHelicoid c unit A line
  have symmetry : MapsTo (horizontalLineHalfTurn A V) (range s.position) (range s.position) := by
    rintro _ ⟨q,rfl⟩
    exact ⟨f q, reflected q⟩
  obtain ⟨t, center⟩ := horizontal_half_turn_line_intersects_vertical_axis s.axes.pitch_ne s.approaches
    s.axes.vertical A V rfl symmetry
  have direction := horizontal_direction_from_phase V θ rfl
    (horizontal_line_approaching_helicoid_phase s.approaches A V rfl nonzero line)
  change V = k • ![Real.cos θ,Real.sin θ,0] at direction
  have kn : k ≠ 0 := by
    intro zero
    apply nonzero
    simpa only [show k=0 from zero, zero_smul] using direction
  exact affine_line_center_and_scale A ![0,0,A 2] V ![Real.cos θ,Real.sin θ,0]
    t k center direction kn

/-- The word "single" in the original conjecture does not need to be
added as an unproved restriction: the original geometric hypotheses force
every complete horizontal line to be the designated horizontal line. -/
theorem original_horizontal_axis_unique (s : OriginalPositionallyAsymptoticHelicoid)
    (c : ℂ) (unit : ‖c‖ = 1) (A : Fin 3 → ℝ)
    (line : ∀ r : ℝ, A + r • ![c.re,c.im,0] ∈ range s.position) :
    range (fun r : ℝ => A + r • ![c.re,c.im,0]) =
      range (fun r : ℝ => s.axes.horizontalPoint +
        r • ![s.axes.horizontalDirection.re,s.axes.horizontalDirection.im,0]) := by
  have height := original_horizontal_lines_same_height s.toOriginalSmoothHelicoid
    c s.axes.horizontalDirection unit s.axes.unit A s.axes.horizontalPoint line s.axes.horizontal
  rw [original_horizontal_line_is_reference_ruling s c unit A line,
    original_horizontal_line_is_reference_ruling s s.axes.horizontalDirection s.axes.unit
      s.axes.horizontalPoint s.axes.horizontal, height]

theorem original_vertical_axis_unique (s : OriginalPositionallyAsymptoticHelicoid)
    (a b : ℝ) (line : ∀ z : ℝ, (![a,b,z] : Fin 3 → ℝ) ∈ range s.position) :
    a = 0 ∧ b = 0 :=
  vertical_line_in_helicoid_end_is_central s.axes.pitch_ne s.approaches a b line

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.original_horizontal_line_is_reference_ruling
#print axioms TwoAxisHelicoid.original_horizontal_axis_unique
#print axioms TwoAxisHelicoid.original_vertical_axis_unique
