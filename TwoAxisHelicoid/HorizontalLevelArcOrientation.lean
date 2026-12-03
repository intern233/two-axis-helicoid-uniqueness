import TwoAxisHelicoid.MeasuredGaussHorizontalDirection
import TwoAxisHelicoid.PlanarArcEndpointLog

namespace TwoAxisHelicoid
open Complex Matrix Set Topology
open scoped InnerProductSpace

/-- The quarter-rotated horizontal normal divided by a nonzero horizontal
surface velocity is real. This uses the measured derivative of the
parametrization and holds without a preferred speed on the level arc. -/
theorem horizontal_level_velocity_parallel (D : ℂ →L[ℝ] (Fin 3 → ℝ)) (u : ℂ) (level : D u 2=0) :
    let N := unitCrossNormal (D 1) (D I)
    let W : ℂ := (D u 0:ℂ)+I*(D u 1:ℂ)
    (I*((N 0:ℂ)+I*(N 1:ℂ))/W).im=0 := by
  intro N W
  have normal : D u ⬝ᵥ N=0 := by
    change D u ⬝ᵥ ((Real.sqrt ((D 1 ⨯₃ D I) ⬝ᵥ (D 1 ⨯₃ D I)))⁻¹ • (D 1 ⨯₃ D I))=0
    rw [dotProduct_smul,real_linear_complex_expansion D u,add_dotProduct,smul_dotProduct,smul_dotProduct]
    simp
  have ortho : D u 0*N 0+D u 1*N 1=0 := by
    simp only [dotProduct,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at normal
    change D u 0*N 0+(D u 1*N 1+D u 2*N 2)=0 at normal
    simpa only [level,zero_mul,add_zero] using normal
  rw [Complex.div_im,← sub_div]
  apply div_eq_zero_iff.mpr
  left
  simp [W]
  linarith

/-- A continuous nonzero real ratio of planar velocities keeps its sign
along a connected arc. One transverse radial component at the initial
point fixes the orientation everywhere. -/
theorem horizontal_arc_ratio_positive (A B : C(unitInterval,ℂ)) (a : ∀ s, A s≠0) (b : ∀ s, B s≠0)
    (parallel : ∀ s, (A s/B s).im=0) {n : ℂ} (firstA : 0<⟪n,A 0⟫_ℝ) (firstB : 0<⟪n,B 0⟫_ℝ) :
    ∀ s, 0<(A s/B s).re := by
  let f (s : unitInterval) := (A s/B s).re
  have cf : Continuous f := continuous_re.comp (A.continuous.div B.continuous b)
  have non (s : unitInterval) : f s≠0 := fun eq => div_ne_zero (a s) (b s)
    (Complex.ext eq (parallel s))
  have pos : 0<f 0 := (relative_direction_in_slit firstA firstB).resolve_right (not_not.mpr (parallel 0))
  intro s
  by_contra! neg
  obtain ⟨q,eq⟩ := intermediate_value_univ s (0:unitInterval) cf (show (0:ℝ)∈Icc (f s) (f 0) from ⟨neg,pos.le⟩)
  exact non q eq

end TwoAxisHelicoid
