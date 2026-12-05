import TwoAxisHelicoid.PaperRegularPairedTangentCirclesCanBeBasedOnEitherTrueAxisAroundAnyNonzeroCoplanarSingularity
import TwoAxisHelicoid.PaperTwoAxisBlowdownStructure
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Complex Function Matrix
open scoped Matrix ComplexConjugate
/-- Scaling preserves the genuine straight material seed on either axis
and the reflection symmetry of its entire actual height fiber. -/
theorem every_point_of_a_true_axis_has_a_scaled_material_seed_and_a_reflection_symmetric_perpendicular_fiber
    (s : PaperSurface) (horizontal : ∀ t : ℝ, (![t,0,0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0,0,t] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℝ} (ap : 0<a) (z : E3) (z1 : z 1=0) (axis : z 0=0 ∨ z 2=0) :
    let Z := fun p : s.carrier => a • coordinateToEuclidean (s.position p)
    (∃ p, Z p=z) ∧ ∀ b : ℝ, z+b • e2 ∈ range Z → z+(-b) • e2 ∈ range Z := by
  intro Z
  obtain ⟨f,g,_,_,mf,mg,_,_,_⟩ := paper_two_axis_curvature_halfTurn_invariance s horizontal vertical
  have coord (p : s.carrier) (i : Fin 3) : Z p i = a*(s.position p) i := rfl
  have addCoord (b : ℝ) (i : Fin 3) : (z+b • e2) i=z i+b*e2 i := rfl
  rcases axis with z0 | z2
  · constructor
    · obtain ⟨p,eq⟩ := vertical (z 2/a)
      refine ⟨p,PiLp.ext fun i => ?_⟩
      rw [coord,eq]
      fin_cases i
      · simp [z0]
      · simp [z1]
      · change a*(z 2/a)=z 2;field_simp
    · rintro b ⟨p,eq⟩
      refine ⟨g p,PiLp.ext fun i => ?_⟩
      have val (i : Fin 3) := congrArg (fun v : E3 => v i) eq
      simp only [coord,addCoord] at val
      rw [coord,mg,addCoord]
      fin_cases i
      · have h := val 0
        simp [halfTurnZ,e2,coordinateToEuclidean,z0] at h ⊢
        exact Or.inr (h.resolve_left ap.ne')
      · have h := val 1
        simp [halfTurnZ,e2,coordinateToEuclidean,z1] at h ⊢
        exact h
      · have h := val 2
        simpa [halfTurnZ,e2,coordinateToEuclidean] using h
  · constructor
    · obtain ⟨p,eq⟩ := horizontal (z 0/a)
      refine ⟨p,PiLp.ext fun i => ?_⟩
      rw [coord,eq]
      fin_cases i
      · change a*(z 0/a)=z 0;field_simp
      · simp [z1]
      · simp [z2]
    · rintro b ⟨p,eq⟩
      refine ⟨f p,PiLp.ext fun i => ?_⟩
      have val (i : Fin 3) := congrArg (fun v : E3 => v i) eq
      simp only [coord,addCoord] at val
      rw [coord,mf,addCoord]
      fin_cases i
      · have h := val 0
        simpa [halfTurnX,e2,coordinateToEuclidean] using h
      · have h := val 1
        simp [halfTurnX,e2,coordinateToEuclidean,z1] at h ⊢
        exact h
      · have h := val 2
        simp [halfTurnX,e2,coordinateToEuclidean,z2] at h ⊢
        exact Or.inr (h.resolve_left ap.ne')

/-- At the base of any of the four allowed quarter-turn frames this is a
statement about the original scaled surface itself. -/
theorem the_framed_real_basepoint_of_an_actual_tangent_circle_has_an_original_seed_and_a_symmetric_height_fiber
    (s : PaperSurface) (horizontal : ∀ t : ℝ, (![t,0,0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0,0,t] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℝ} (ap : 0<a) {k : ℂ} (frame : k=1 ∨ k= -1 ∨ k=I ∨ k= -I) (x : ℝ) :
    let z := trueTwoAxisPlanePoint (conj k*(x:ℂ))
    let Z := fun p : s.carrier => a • coordinateToEuclidean (s.position p)
    (∃ p, Z p=z) ∧ ∀ b : ℝ, z+b • e2 ∈ range Z → z+(-b) • e2 ∈ range Z := by
  intro z Z
  apply every_point_of_a_true_axis_has_a_scaled_material_seed_and_a_reflection_symmetric_perpendicular_fiber s horizontal vertical ap z rfl
  rcases frame with rfl | rfl | rfl | rfl <;> simp [z,trueTwoAxisPlanePoint,coordinateToEuclidean,Complex.mul_re,Complex.mul_im]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_framed_real_basepoint_of_an_actual_tangent_circle_has_an_original_seed_and_a_symmetric_height_fiber
