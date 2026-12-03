import TwoAxisHelicoid.RegularChartNormalStability
import TwoAxisHelicoid.PaperStatements

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology ContDiff RealInnerProductSpace

private theorem cartesian_derivative_normal {X:ℂ→Fin 3→ℝ} {z:ℂ}
    (inj:Injective (fderiv ℝ X z)) (v:ℂ):
    ⟪coordinateToEuclidean (fderiv ℝ X z v),euclideanUnitChartNormal X z⟫=0:=by
  let e:=OpenPartialHomeomorph.refl ℂ
  exact (chartEuclideanTangent_iff_unitNormal (F:=X) (e:=e) (z:=z) inj _).mp ⟨v,rfl⟩

/-- The sign used to transport normal-height windows is computed from the two actual chart derivatives. No orientation is imposed on a transition map. -/
theorem actual_normal_sign_of_chart_factor {X Y:ℂ→Fin 3→ℝ} {g:ℂ→ℂ} {z:ℂ}
    (germ:X=ᶠ[𝓝 z] Y ∘ g) (dg:DifferentiableAt ℝ g z) (dy:DifferentiableAt ℝ Y (g z))
    (rx:Injective (fderiv ℝ X z)) (ry:Injective (fderiv ℝ Y (g z))) :
    let u:=euclideanUnitChartNormal X z
    let v:=euclideanUnitChartNormal Y (g z)
    |⟪u,v⟫|=1 ∧ u=⟪u,v⟫ • v := by
  intro u v
  let D:=coordinateToEuclidean.toContinuousLinearMap.comp (fderiv ℝ X z)
  have inj:Injective D:=surfaceCartesianEquiv.symm.injective.comp rx
  have xu:∀ w,⟪D w,u⟫=0:=cartesian_derivative_normal rx
  have yv (w:ℂ):⟪D w,v⟫=0:=by
    change ⟪coordinateToEuclidean (fderiv ℝ X z w),euclideanUnitChartNormal Y (g z)⟫=0
    rw [germ.fderiv_eq (𝕜:=ℝ),fderiv_comp z dy dg]
    exact cartesian_derivative_normal ry _
  have vu:‖v‖=1:=euclideanUnitChartNormal_unit ry
  have vv:⟪v,v⟫=1:=by rw [real_inner_self_eq_norm_sq,vu,one_pow]
  rcases regular_plane_unit_normal_choices inj vu (euclideanUnitChartNormal_unit rx) yv xu with eq|eq
  · change u=v at eq
    simp only [eq,vv,abs_one,one_smul,and_self]
  · change u= -v at eq
    simp only [eq,inner_neg_left,vv,abs_neg,abs_one,neg_one_smul,and_self]

end TwoAxisHelicoid.Paper
