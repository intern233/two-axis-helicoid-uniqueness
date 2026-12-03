import TwoAxisHelicoid.PlanarArcTangentChords
import TwoAxisHelicoid.SlitEndpointHomotopyLog

namespace TwoAxisHelicoid
open Complex Set Topology
open scoped InnerProductSpace unitInterval

/-- Two directions in the same open half-plane have a relative principal
logarithm. The half-plane can change from one point to the next. -/
theorem relative_direction_in_slit {n v c : ℂ} (vpos : 0<⟪n,v⟫_ℝ) (cpos : 0<⟪n,c⟫_ℝ) :
    v/c∈slitPlane := by
  have nc : c≠0 := fun h => by simp [h] at cpos
  by_cases hi : (v/c).im=0
  · apply Or.inl
    by_contra! neg
    have real : (((v/c).re:ℝ):ℂ)=v/c := Complex.ext rfl (by simpa only [Complex.ofReal_im] using hi.symm)
    have scalar : v=(v/c).re • c := by rw [Complex.real_smul,real,div_mul_cancel₀ _ nc]
    have eq : ⟪n,v⟫_ℝ=(v/c).re*⟪n,c⟫_ℝ := by
      calc ⟪n,v⟫_ℝ=⟪n,(v/c).re • c⟫_ℝ := congrArg (fun y : ℂ => ⟪n,y⟫_ℝ) scalar
           _=_ := real_inner_smul_right _ _ _
    exact vpos.not_ge (eq.trans_le (mul_nonpos_of_nonpos_of_nonneg neg cpos.le))
  · exact Or.inr hi

/-- On an embedded planar disk arc, the complex tangent divided by the
endpoint chord has one continuous logarithm taking the principal value at
both ends. The transverse radial directions fix both endpoint values. -/
theorem embedded_disk_arc_relative_tangent_log {γ : ℝ → ℂ}
    (smooth : ContDiff ℝ 1 γ) (one : InjOn γ (Icc (0:ℝ) 1))
    (regular : ∀ s∈Icc (0:ℝ) 1, deriv γ s≠0)
    (disk : ∀ s∈Icc (0:ℝ) 1, ‖γ s‖≤‖γ 0‖ ∧ ‖γ s‖≤‖γ 1‖)
    (enters : 0<⟪-γ 0,deriv γ 0⟫_ℝ) (exits : 0<⟪γ 1,deriv γ 1⟫_ℝ) :
    let C := γ 1-γ 0
    ∃ L : C(I,ℂ), (∀ s, exp (L s)=deriv γ (s:ℝ)/C) ∧
      L 0=log (deriv γ 0/C) ∧ L 1=log (deriv γ 1/C) := by
  intro chord
  obtain ⟨D,cd,non,start,finish,radial⟩ := embedded_disk_arc_tangent_chord smooth one regular disk enters exits
  have nc : chord≠0 := fun h => non (0,1) ((finish 0).trans h)
  let F (q : I × I) := D q/chord
  have done (s : I) : F (s,1)=1 := by simp only [F,finish,show γ 1-γ 0=chord from rfl,div_self nc]
  have a := radial 1
  rw [finish,finish] at a
  have sides (r : I) : F (0,r)∈slitPlane ∧ F (1,r)∈slitPlane :=
    ⟨relative_direction_in_slit (radial r).1 a.1,relative_direction_in_slit (radial r).2 a.2⟩
  obtain ⟨L,eq,left,right⟩ := homotopy_log_with_two_principal_endpoints (cd.div_const chord)
    (fun q => div_ne_zero (non q) nc) done sides
  refine ⟨L,fun s => ?_,?_,?_⟩
  · simpa only [F,start] using eq s
  · simpa only [F,start,show ((0:unitInterval):ℝ)=0 from rfl] using left
  · simpa only [F,start,show ((1:unitInterval):ℝ)=1 from rfl] using right

end TwoAxisHelicoid
