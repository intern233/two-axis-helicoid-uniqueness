import TwoAxisHelicoid.PaperSpinDefiniteMorseWeights
import TwoAxisHelicoid.PaperSpinSaddleSplitParameters
import TwoAxisHelicoid.PaperSpinMorseMotionRestriction

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Complex Filter Topology Function Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  {f w:Y→ℝ} {h s a d:ℝ} {c:PartialDiffeomorph Rp Rp Y ℂ ∞} (K:SpinDefiniteCutData f w h s a c)
  {I:Type} (D:SpinMorseLevelCircles ((f ⁻¹' {h}) \ c.source) I)

include K in
theorem SpinDefiniteCutData.radius_bound {y:Y} {t:ℝ} (ys:y∈c.source) (hy:(y,t)∈spinLocalizedMorseBand f w h d) :
    ‖c y‖^2≤d := by
  have eq:f y=h+w y*t:=hy.2
  rw [K.norm_model _ ys] at eq
  have hh:=congrArg abs (add_left_cancel eq)
  rw [abs_mul,spinSaddleSign_abs K.sign,one_mul,abs_of_nonneg (sq_nonneg _),abs_mul,abs_of_nonneg (K.unit y).1] at hh
  exact hh.trans_le ((mul_le_of_le_one_left (abs_nonneg _) (K.unit y).2).trans hy.1)

include K in
theorem SpinDefiniteCutData.disk_ok (dp:0<d) (bound:d≤a^2) {z:ℂ} (hz:z∈closedBall 0 (Real.sqrt d)) :
    z∈c.target ∧ ‖z‖≤a ∧ ‖z‖^2≤d := by
  have nr:‖z‖≤Real.sqrt d:=by simpa only [mem_closedBall,dist_zero_right] using hz
  have rr:=Real.sq_sqrt dp.le
  have small:Real.sqrt d≤a:=by nlinarith [K.positive,Real.sqrt_nonneg d]
  refine ⟨K.disk ▸ ?_,nr.trans small,?_⟩
  · rw [mem_ball,dist_zero_right];linarith [K.positive,K.room]
  · exact ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr nr).trans_eq rr

def SpinDefiniteCutData.diskInsert (dp:0<d) (bound:d≤a^2) (z:closedBall (0:ℂ) (Real.sqrt d)) : spinLocalizedMorseBand f w h d :=
  let ok:=K.disk_ok dp bound z.2
  let y:=c.symm z.1
  let ys:y∈c.source:=c.map_target ok.1
  let zy:c y=z.1:=c.right_inv ok.1
  ⟨(y,s*‖z.1‖^2),by rw [abs_mul,spinSaddleSign_abs K.sign,one_mul,abs_of_nonneg (sq_nonneg _)];exact ok.2.2,by
    change f y=h+w y*(s*‖z.1‖^2)
    rw [K.norm_model _ ys,K.plateau _ ys (zy ▸ ok.2.1),zy,one_mul]⟩

def SpinDefiniteCutData.cylinderInsert (v:SpinSaddleCylinders I d) : spinLocalizedMorseBand f w h d :=
  let y:=D.param v.1
  ⟨(y.1,v.2.1),abs_le.mpr v.2.2,by change f y.1=h+w y.1*v.2.1;rw [(show w y.1=0 from (K.exterior _ y.2.2).self_of_nhds),zero_mul,add_zero];exact y.2.1⟩

def SpinDefiniteCutData.insert (dp:0<d) (bound:d≤a^2) : SpinSaddleCylinders I d ⊕ closedBall (0:ℂ) (Real.sqrt d) → spinLocalizedMorseBand f w h d :=
  Sum.elim (K.cylinderInsert D) (K.diskInsert dp bound)

theorem SpinDefiniteCutData.insert_continuous (dp:0<d) (bound:d≤a^2) :
    Continuous (K.insert D dp bound) := by
  apply Continuous.sumElim
  · exact (((continuous_subtype_val.comp D.param.continuous).comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  · apply Continuous.subtype_mk
    have cy:Continuous (fun z:closedBall (0:ℂ) (Real.sqrt d)=>c.symm z.1):=
      continuous_iff_continuousAt.mpr (fun z=>(c.symm.toOpenPartialHomeomorph.continuousAt (K.disk_ok dp bound z.2).1).comp continuous_subtype_val.continuousAt)
    exact cy.prodMk (continuous_const.mul (continuous_subtype_val.norm.pow 2))

theorem SpinDefiniteCutData.insert_injective (dp:0<d) (bound:d≤a^2) : Injective (K.insert D dp bound) := by
  rintro (x|x) (y|y) eq
  · have p:=congrArg (fun u:spinLocalizedMorseBand f w h d=>u.1.1) eq
    have t:=congrArg (fun u:spinLocalizedMorseBand f w h d=>u.1.2) eq
    exact congrArg Sum.inl (Prod.ext (D.param.injective (Subtype.ext p)) (Subtype.ext t))
  · have p:(D.param x.1).1=c.symm y.1:=congrArg (fun u:spinLocalizedMorseBand f w h d=>u.1.1) eq
    exact False.elim ((D.param x.1).2.2 (p ▸ c.map_target (K.disk_ok dp bound y.2).1))
  · have p:c.symm x.1=(D.param y.1).1:=congrArg (fun u:spinLocalizedMorseBand f w h d=>u.1.1) eq
    exact False.elim ((D.param y.1).2.2 (p ▸ c.map_target (K.disk_ok dp bound x.2).1))
  · have p:c.symm x.1=c.symm y.1:=congrArg (fun u:spinLocalizedMorseBand f w h d=>u.1.1) eq
    have coord:= (c.right_inv (K.disk_ok dp bound x.2).1).symm.trans ((congrArg c p).trans (c.right_inv (K.disk_ok dp bound y.2).1))
    exact congrArg Sum.inr (Subtype.ext coord)

theorem SpinDefiniteCutData.insert_surjective (dp:0<d) (bound:d≤a^2) : Surjective (K.insert D dp bound) := by
  intro u
  let y:=u.1.1
  let t:=u.1.2
  by_cases ys:y∈c.source
  · have nn:=K.radius_bound (t:=t) ys u.2
    have rs:=Real.sq_sqrt dp.le
    have mem:c y∈closedBall 0 (Real.sqrt d):=by
      rw [mem_closedBall,dist_zero_right]
      exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (nn.trans_eq rs.symm)
    have eq:f y=h+w y*t:=u.2.2
    rw [K.norm_model _ ys,K.plateau _ ys (K.disk_ok dp bound mem).2.1,one_mul] at eq
    exact ⟨Sum.inr ⟨c y,mem⟩,Subtype.ext (Prod.ext (c.left_inv ys) (add_left_cancel eq))⟩
  · have eq:f y=h:=by have ov:f y=h+w y*t:=u.2.2;simpa only [(show w y=0 from (K.exterior _ ys).self_of_nhds),zero_mul,add_zero] using ov
    let g:↥((f ⁻¹' {h}) \ c.source):=⟨y,eq,ys⟩
    exact ⟨Sum.inl (D.param.symm g,⟨t,abs_le.mp u.2.1⟩),Subtype.ext (Prod.ext (congrArg Subtype.val (D.param.apply_symm_apply g)) rfl)⟩

def SpinDefiniteCutData.components [Finite I] [T2Space Y] (dp:0<d) (bound:d≤a^2) :
    SpinSaddleCylinders I d ⊕ closedBall (0:ℂ) (Real.sqrt d) ≃ₜ spinLocalizedMorseBand f w h d :=
  Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective _ ⟨K.insert_injective D dp bound,K.insert_surjective D dp bound⟩) (K.insert_continuous D dp bound)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinDefiniteCutData.components
