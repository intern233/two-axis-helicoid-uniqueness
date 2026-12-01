import TwoAxisHelicoid.FiniteGaussDiskPrimitive
import TwoAxisHelicoid.BoundedHolomorphicFamilyLimit
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology

/-- Dependence of the actual real differential on the complex null
coefficient is continuous in operator norm. -/
theorem continuous_nullRealDerivative : Continuous nullRealDerivative := by
  let L : (Fin 3 → ℂ) →ₗ[ℝ] (ℂ →L[ℝ] (Fin 3 → ℝ)) :=
    { toFun := nullRealDerivative
      map_add' := by
        intro p q
        apply ContinuousLinearMap.ext
        intro v
        ext j
        simp [nullRealDerivative_apply, mul_add]
      map_smul' := by
        intro c p
        apply ContinuousLinearMap.ext
        intro v
        ext j
        simp [nullRealDerivative_apply, Complex.real_smul, mul_left_comm, mul_comm, mul_sub] }
  exact L.continuous_of_finiteDimensional

/-- Uniform boundedness of the Gauss coordinate turns local uniform
Gauss convergence into local uniform convergence of the actual spatial
differential, in operator norm. -/
theorem finite_gauss_differential_locally_uniform_limit {ι : Type*} {l : Filter ι}
    {G : ι → ℂ → ℂ} {g : ℂ → ℂ} {U : Set ℂ} {B : ℝ}
    (conv : TendstoLocallyUniformlyOn G g l U)
    (bounded : ∀ i z, z∈U → ‖G i z‖≤B) (limitBound : ∀ z∈U, ‖g z‖≤B) :
    TendstoLocallyUniformlyOn
      (fun i z => nullRealDerivative (finiteGaussTriple (G i z) 1))
      (fun z => nullRealDerivative (finiteGaussTriple (g z) 1)) l U := by
  let D := fun h : ℂ => nullRealDerivative (finiteGaussTriple h 1)
  have continuous : Continuous D := by
    apply continuous_nullRealDerivative.comp
    apply continuous_pi
    intro j
    fin_cases j <;> dsimp [finiteGaussTriple] <;> fun_prop
  have uniform := (isCompact_closedBall (0 : ℂ) B).uniformContinuousOn_of_continuous continuous.continuousOn
  exact uniform.comp_tendstoLocallyUniformlyOn conv
    (fun z hz => mem_closedBall_zero_iff.mpr (limitBound z hz))
    (Eventually.of_forall fun i z hz => mem_closedBall_zero_iff.mpr (bounded i z hz))

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.continuous_nullRealDerivative
#print axioms TwoAxisHelicoid.finite_gauss_differential_locally_uniform_limit
