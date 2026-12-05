import TwoAxisHelicoid.PaperQuadraticTwoPlaneTest
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- Smooth physical logarithm at length scale `r`. -/
def physicalRadialLog (p:E3) (r:ℝ) (y:E3) : ℝ :=
  Real.log (r^2+inner ℝ (y-p) (y-p))

theorem physicalRadialLog_smooth (p:E3) {r:ℝ} (rp:0<r) :
    ContDiff ℝ ∞ (physicalRadialLog p r) := by
  let V:=fun y:E3=>y-p
  have sm:ContDiff ℝ ∞ V:=contDiff_id.sub contDiff_const
  exact (contDiff_const.add (sm.inner ℝ sm)).log (fun y=>by
    change r^2+inner ℝ (y-p) (y-p)≠0
    rw [real_inner_self_eq_norm_sq];positivity)

theorem physicalRadialLog_hessian (p:E3) {r:ℝ} (rp:0<r) (y v:E3) :
    let d:=r^2+‖y-p‖^2
    fderiv ℝ (fderiv ℝ (physicalRadialLog p r)) y v v =
      2/d*‖v‖^2-4/d^2*(inner ℝ (y-p) v)^2 := by
  let I : E3 →L[ℝ] (E3 →L[ℝ] ℝ) := innerSL ℝ
  let V:=fun z:E3=>z-p
  let b:=fun z:E3=>r^2+inner ℝ (V z) (V z)
  have bp(z:E3):0<b z:=by dsimp [b];rw [real_inner_self_eq_norm_sq];positivity
  have db(z:E3):HasFDerivAt b ((2:ℝ) • I (V z)) z:=by
    have dx:HasFDerivAt V (ContinuousLinearMap.id ℝ E3) z:=(hasFDerivAt_id z).sub_const p
    apply ((dx.inner ℝ dx).const_add (r^2)).congr_fderiv
    ext h
    change inner ℝ (V z) h+inner ℝ h (V z)=2*inner ℝ (V z) h
    rw [real_inner_comm h (V z)];ring
  have grad(z:E3): fderiv ℝ (physicalRadialLog p r) z = ((b z)⁻¹) • ((2:ℝ) • I (V z)) :=
    ((Real.hasDerivAt_log (bp z).ne').comp_hasFDerivAt z (db z)).fderiv
  rw [show fderiv ℝ (physicalRadialLog p r)=_ from funext grad]
  have dv:= I.hasFDerivAt.comp y ((hasFDerivAt_id (𝕜:=ℝ) y).sub_const p)
  have di:HasFDerivAt (fun z=>(b z)⁻¹) _ y:=(hasDerivAt_inv (bp y).ne').comp_hasFDerivAt y (db y)
  have de:=di.smul (dv.const_smul (2:ℝ))
  have actual:HasFDerivAt (fun z=>(b z)⁻¹ • ((2:ℝ) • I (V z))) _ y:=de
  dsimp only
  rw [actual.fderiv]
  change ((b y)⁻¹*(2*inner ℝ v v)+ (-((b y)^2)⁻¹)*(2*inner ℝ (y-p) v)*(2*inner ℝ (y-p) v))=_
  rw [real_inner_self_eq_norm_sq]
  have byeq:b y=r^2+‖y-p‖^2:=by simp only [b,V,real_inner_self_eq_norm_sq]
  rw [byeq]
  field_simp [byeq ▸ (bp y).ne']
  ring

theorem orthogonal_projection_pair_squared_le (x v w:E3) (ort:inner ℝ v w=0)
    (same:‖v‖=‖w‖) : (inner ℝ x v)^2+(inner ℝ x w)^2 ≤ ‖x‖^2*‖v‖^2 := by
  by_cases hx:x=0
  · simp [hx]
  have pos:=norm_pos_iff.mpr hx
  let n:=‖x‖⁻¹ • x
  have un:‖n‖=1:=by simp [n,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le),pos.ne']
  have bound:=two_orthogonal_components_squared_le un ort same
  simp only [n,real_inner_smul_left,mul_pow] at bound
  calc
    _ = ‖x‖^2*((‖x‖⁻¹)^2*(inner ℝ x v)^2 + (‖x‖⁻¹)^2*(inner ℝ x w)^2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (sq_nonneg _)

/-- The regularized logarithm has positive Hessian trace on every conformal
two-plane. Its trace detects the physical area ratio at the regularizing scale. -/
theorem physicalRadialLog_trace_lower (p:E3) {r:ℝ} (rp:0<r) (y v w:E3)
    (ort:inner ℝ v w=0) (same:‖v‖=‖w‖) :
    let H:=fderiv ℝ (fderiv ℝ (physicalRadialLog p r)) y
    4*r^2/(r^2+‖y-p‖^2)^2*‖v‖^2 ≤ H v v+H w w := by
  dsimp only
  rw [physicalRadialLog_hessian p rp,physicalRadialLog_hessian p rp,←same]
  have h:=orthogonal_projection_pair_squared_le (y-p) v w ort same
  have pos:0<r^2+‖y-p‖^2:=by positivity
  field_simp [pos.ne']
  nlinarith [h]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physicalRadialLog_hessian
#print axioms TwoAxisHelicoid.Paper.physicalRadialLog_trace_lower
