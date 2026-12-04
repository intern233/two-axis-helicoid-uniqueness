import TwoAxisHelicoid.PaperHalfspaceParameterGeometry
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology InnerProductSpace Matrix
open scoped Topology ContDiff RealInnerProductSpace

/-- A rigid change of Euclidean coordinates puts any given unit covector
in the third coordinate, with its sign preserved. -/
theorem exists_isometry_with_prescribed_third_coordinate (n:E3) (unit:‖n‖=1):
    ∃ O:E3≃ₗᵢ[ℝ]E3,∀ v:E3,O v 2=⟪v,n⟫:=by
  let e:=coordinateToEuclidean ![0,0,1]
  have ie(y:E3):⟪y,e⟫=y 2:=by
    rw [inner_eq_dot]
    simp [e,dotProduct,Fin.sum_univ_three]
  have en:‖e‖=1:=by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [←real_inner_self_eq_norm_sq,ie]
    norm_num [e,coordinateToEuclidean]
  let O:E3≃ₗᵢ[ℝ]E3:=(ℝ ∙ (n-e))ᗮ.reflection
  have maps:O n=e:=Submodule.reflection_sub (unit.trans en.symm)
  refine ⟨O,fun v=>?_⟩
  rw [←ie,←maps,O.inner_map_map]

/-- Constant rigid rotations of physical harmonic isothermal immersion
coordinates preserve all three conditions needed by the local barrier. -/
theorem rotated_physical_harmonic_conformal_immersion (O:E3≃ₗᵢ[ℝ]E3) {Y:ℂ→E3} {z:ℂ}
    (harm:HarmonicAt Y z) (iso:⟪fderiv ℝ Y z 1,fderiv ℝ Y z I⟫=0 ∧ ‖fderiv ℝ Y z 1‖=‖fderiv ℝ Y z I‖)
    (inj:Injective (fderiv ℝ Y z)):
    let Z:=O ∘ Y
    HarmonicAt Z z ∧ (⟪fderiv ℝ Z z 1,fderiv ℝ Z z I⟫=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z):=by
  let T:=O.toContinuousLinearEquiv.toContinuousLinearMap
  have d:fderiv ℝ (O ∘ Y) z=T.comp (fderiv ℝ Y z):=(T.hasFDerivAt.comp z (harm.1.differentiableAt two_ne_zero).hasFDerivAt).fderiv
  refine ⟨harm.comp_CLM T,?_,?_⟩
  · rw [d]
    change ⟪O (fderiv ℝ Y z 1),O (fderiv ℝ Y z I)⟫=0 ∧ ‖O (fderiv ℝ Y z 1)‖=‖O (fderiv ℝ Y z I)‖
    simpa only [O.inner_map_map,O.norm_map] using iso
  · rw [d]
    exact O.injective.comp inj

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.exists_isometry_with_prescribed_third_coordinate
#print axioms TwoAxisHelicoid.Paper.rotated_physical_harmonic_conformal_immersion
