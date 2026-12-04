import TwoAxisHelicoid.PaperRawOrderedSmoothLogQuadrants

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- First fundamental form of a physical height graph over the
unwrapped logarithmic plane coordinate, at an ordinary graph point. -/
theorem physical_log_height_graph_first_form (m:E3)(unit:‖m‖=1)
    (Y:ℂ→E3)(h:ℂ→ℝ)(R:ℝ){z:ℂ}(dh:DifferentiableAt ℝ h z)
    (graph:Y=ᶠ[𝓝 z] fun w=>((normalReferencePlaneCoordinates unit (Complex.exp w*(R:ℂ))):E3)+h w • m):
    let D:=fderiv ℝ Y z
    let q:=Complex.exp z*(R:ℂ)
    (∀v:ℂ,inner ℝ (D v) m=fderiv ℝ h z v) ∧
      ‖D 1‖^2=‖q‖^2+(fderiv ℝ h z 1)^2 ∧ ‖D I‖^2=‖q‖^2+(fderiv ℝ h z I)^2 ∧
      inner ℝ (D 1) (D I)=fderiv ℝ h z 1*fderiv ℝ h z I:=by
  let E:=normalReferencePlaneCoordinates unit
  let J:ℂ→L[ℝ]E3:=(normalReferencePlane m).subtypeL.comp E.toContinuousLinearEquiv.toContinuousLinearMap
  have jn(v:ℂ):‖J v‖=‖v‖:=E.norm_map _
  have jp(v:ℂ):inner ℝ (J v) m=0:=(normalReferencePlane_mem m _).mp (E v).property
  have pj(v:ℂ):inner ℝ m (J v)=0:=(real_inner_comm _ _).trans (jp v)
  let q:=Complex.exp z*(R:ℂ)
  let f:=fun w:ℂ=>Complex.exp w*(R:ℂ)
  have df:HasDerivAt f q z:=(Complex.hasDerivAt_exp z).mul_const _
  have ds:=((J.hasFDerivAt.comp z (df.hasFDerivAt.restrictScalars ℝ)).add (dh.hasFDerivAt.smul_const m)).congr_of_eventuallyEq graph
  have dif(v:ℂ):fderiv ℝ Y z v=J (v*q)+fderiv ℝ h z v • m:=by
    rw [ds.fderiv]
    rfl
  have normal(v:ℂ):inner ℝ (fderiv ℝ Y z v) m=fderiv ℝ h z v:=by
    rw [dif,inner_add_left,jp,real_inner_smul_left,real_inner_self_eq_norm_sq,unit]
    ring
  have norm(v:ℂ):‖fderiv ℝ Y z v‖^2=(‖v‖*‖q‖)^2+(fderiv ℝ h z v)^2:=by
    rw [dif,norm_add_sq_real,real_inner_smul_right,jp,jn,norm_smul,unit,norm_mul,Real.norm_eq_abs,mul_one,sq_abs];ring
  have zero:inner ℝ (J q) (J (I*q))=0:=by
    change inner ℝ (E q) (E (I*q))=0
    rw [E.inner_map_map]
    simp [Complex.inner,Complex.mul_re,Complex.mul_im]
    ring
  refine ⟨normal,by simpa only [norm_one,one_mul] using norm 1,by simpa only [Complex.norm_I,one_mul] using norm I,?_⟩
  rw [dif,dif,one_mul,inner_add_left,inner_add_right,inner_add_right,zero,real_inner_smul_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,jp,pj,real_inner_self_eq_norm_sq,unit]
  ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_log_height_graph_first_form
