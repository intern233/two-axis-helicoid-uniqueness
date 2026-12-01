import TwoAxisHelicoid.PaperSurfaceSpinHolomorphicSquare
import TwoAxisHelicoid.PaperImmersionSpinorPair

/-! The literal (1,0) differential of an actual map from ANY Riemann
surface to Euclidean three-space, using its real manifold derivative. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1400000
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]

def surfacePartialX (X : Y → Fin 3 → ℝ) (b : Y) (j : Fin 3) : SurfaceCanonicalFiber b :=
  (((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) X b (1:ℂ) j:ℂ)-
    I*(mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) X b I j:ℂ))/2) • ContinuousLinearMap.id ℂ ℂ

omit [TopologicalSpace Y] [ChartedSpace ℂ Y] in
theorem realLinear_complex_partial_apply (D : ℂ →L[ℝ] (Fin 3 → ℝ)) (v : ℂ) (j : Fin 3) :
    (((D 1 j:ℂ)-I*(D I j:ℂ))/2)*v=((D v j:ℂ)-I*(D (I*v) j:ℂ))/2 := by
  have decom (z : ℂ) : D z=z.re • D 1+z.im • D I := by
    have hz : z.re • (1:ℂ)+z.im • I=z := by
      apply Complex.ext <;> simp [Complex.real_smul]
    calc D z=D (z.re • (1:ℂ)+z.im • I) := congrArg D hz.symm
         _=z.re • D 1+z.im • D I := by simp only [map_add,map_smul]
  rw [decom v,decom (I*v)]
  apply Complex.ext <;>
    simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im] <;> ring

theorem surfacePartialX_apply (X : Y → Fin 3 → ℝ) (b : Y) (v : ℂ) (j : Fin 3) :
    surfacePartialX X b j v=
      ((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) X b v j:ℂ)-
        I*(mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) X b (I*v) j:ℂ))/2 :=
  realLinear_complex_partial_apply (show ℂ →L[ℝ] (Fin 3 → ℝ) from mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) X b) v j

omit [TopologicalSpace Y] [ChartedSpace ℂ Y] in
theorem surfacePartialX_plane (X : ℂ → Fin 3 → ℝ) (z v : ℂ) (j : Fin 3) :
    surfacePartialX X z j v=paperPartialX X z v j := by
  rw [surfacePartialX_apply]
  simp only [mfderiv_eq_fderiv,paperPartialX]
  rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.surfacePartialX_apply
#print axioms TwoAxisHelicoid.Paper.surfacePartialX_plane
