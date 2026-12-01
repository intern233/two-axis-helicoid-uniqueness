import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Euclidean
import TwoAxisHelicoid.Vendor.Plateau.Geometry.MinimalSurface.Plateau.HomogeneousRegularity
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Analysis.Calculus.ContDiff.Basic

set_option autoImplicit false
namespace TwoAxisHelicoid
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff

/-- Actual Euclidean translation charts used to supply the ambient
uniform regularity required by the ordinary Plateau existence theorem. -/
noncomputable def euclideanPlateauChart (p : EuclideanSpace ℝ (Fin 3)) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  (Homeomorph.addRight p).toOpenPartialHomeomorph

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem euclideanPlateauChart_mfderiv (p y v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3))
      (euclideanPlateauChart p) y v=v := by
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) => q+p) y v=v
  simpa only [Function.id_def,ContinuousLinearMap.id_apply] using
    congrArg (fun D : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) => D v)
      (((hasFDerivAt_id (𝕜 := ℝ) y).add_const p).fderiv)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem euclideanPlateauChart_coefficient (p : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    plateauChartCoefficient (euclideanMetric (E := EuclideanSpace ℝ (Fin 3)))
      (euclideanPlateauChart p) i j=fun _ => if i=j then 1 else 0 := by
  funext y
  unfold plateauChartCoefficient
  rw [euclideanPlateauChart_mfderiv,euclideanPlateauChart_mfderiv]
  change inner ℝ (EuclideanSpace.single i (1:ℝ))
    (EuclideanSpace.single j (1:ℝ))=if i=j then 1 else 0
  rw [EuclideanSpace.inner_single_left]
  simp [PiLp.single_apply]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Uniform ambient charts and all coefficient derivative bounds are
constructed directly for Euclidean three-space. They are not new
assumptions imposed on an original helicoid candidate. -/
theorem euclidean_three_homogeneously_regular :
    HomogeneouslyRegularMetric (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) := by
  refine ⟨1,1,zero_lt_one,le_rfl,euclideanPlateauChart,?_,?_⟩
  · intro p
    refine ⟨subset_univ _,?_,?_,?_,?_⟩
    · change (0:EuclideanSpace ℝ (Fin 3))+p=p
      exact zero_add p
    · change ContMDiffOn 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞
        (fun y => y+p) univ
      exact (contMDiff_id.add contMDiff_const).contMDiffOn
    · change ContMDiffOn 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞
        (fun y => y-p) univ
      exact (contMDiff_id.sub contMDiff_const).contMDiffOn
    · intro y _ v
      rw [euclideanPlateauChart_mfderiv]
      change 1 * ‖v‖^2 ≤ inner ℝ v v ∧ inner ℝ v v ≤ 1 * ‖v‖^2
      rw [real_inner_self_eq_norm_sq,one_mul]
      exact ⟨le_rfl,le_rfl⟩
  · intro k
    refine ⟨1,zero_le_one,?_⟩
    intro p i j y _
    rw [euclideanPlateauChart_coefficient]
    cases k with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      split_ifs <;> norm_num
    | succ k =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
      simp

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.euclidean_three_homogeneously_regular
