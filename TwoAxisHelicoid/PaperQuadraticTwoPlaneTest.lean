import TwoAxisHelicoid.PaperStatements
import Mathlib.Analysis.InnerProductSpace.Calculus
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- A physical quadratic with one distinguished direction. -/
def singularQuadraticTest (p n:E3) (k:ℝ) (x:E3):ℝ :=
  inner ℝ (x-p) (x-p)-k*(inner ℝ n (x-p))^2

theorem singularQuadraticTest_smooth (p n:E3) (k:ℝ) : ContDiff ℝ ∞ (singularQuadraticTest p n k) := by
  let X:=fun x:E3=>x-p
  have sm:ContDiff ℝ ∞ X:=contDiff_id.sub contDiff_const
  exact (sm.inner ℝ sm).sub (contDiff_const.mul (((innerSL ℝ n).contDiff.comp sm).pow 2))

theorem singularQuadraticTest_hessian (p n:E3) (k:ℝ) (x v:E3) :
    fderiv ℝ (fderiv ℝ (singularQuadraticTest p n k)) x v v =
      2*‖v‖^2-2*k*(inner ℝ n v)^2 := by
  let m:=innerSL ℝ n
  let I : E3 →L[ℝ] (E3 →L[ℝ] ℝ) := innerSL ℝ
  let M : E3 →L[ℝ] (E3 →L[ℝ] ℝ) := m.smulRight m
  let T : E3 →L[ℝ] (E3 →L[ℝ] ℝ) := (2:ℝ) • I - (2*k) • M
  have first (y:E3) : fderiv ℝ (singularQuadraticTest p n k) y=T (y-p) := by
    let X:=fun x:E3=>x-p
    have dx:= (hasFDerivAt_id (𝕜:=ℝ) y).sub_const p
    have dh:=m.hasFDerivAt.comp y dx
    have d:= (dx.inner ℝ dx).sub ((dh.mul dh).const_smul k)
    have eq : singularQuadraticTest p n k = fun x=>inner ℝ (X x) (X x)-k • (m (X x)*m (X x)) := by
      funext z
      simp only [singularQuadraticTest,X,pow_two,smul_eq_mul];rfl
    rw [eq]
    apply d.fderiv.trans
    ext w
    change inner ℝ (y-p) w+inner ℝ w (y-p)-k*(m (y-p)*m w+m (y-p)*m w)=
      2*inner ℝ (y-p) w-(2*k)*(m (y-p)*m w)
    rw [real_inner_comm w (y-p)]
    ring
  rw [show fderiv ℝ (singularQuadraticTest p n k) = (fun z:E3=>T (z-p)) from funext first]
  have der:=T.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p)
  change (fderiv ℝ (T ∘ (fun z:E3=>id z-p)) x v) v=_
  rw [der.fderiv]
  change 2*inner ℝ v v-2*k*(m v*m v)=_
  rw [real_inner_self_eq_norm_sq,pow_two (inner ℝ n v)];rfl

theorem two_orthogonal_components_squared_le {n v w:E3} (un:‖n‖=1) (orth:inner ℝ v w=0)
    (same:‖v‖=‖w‖) : (inner ℝ n v)^2+(inner ℝ n w)^2≤‖v‖^2 := by
  let a:=inner ℝ n v
  let b:=inner ℝ n w
  let u:=a • v+b • w
  have ip:inner ℝ n u=a^2+b^2:=by rw [show u=_ from rfl,inner_add_right,real_inner_smul_right,real_inner_smul_right];change a*a+b*b=_;ring
  have cross:inner ℝ w v=0:=(real_inner_comm _ _).trans orth
  have size:‖u‖^2=(a^2+b^2)*‖v‖^2:=by
    rw [←real_inner_self_eq_norm_sq]
    simp only [u,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      orth,cross,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,←same]
    ring
  have diff:=real_inner_le_norm n u
  rw [ip,un,one_mul] at diff
  have squared:=mul_self_le_mul_self (by positivity : 0≤a^2+b^2) diff
  rw [←pow_two,←pow_two,size] at squared
  by_contra! fail
  have bad:0<a^2+b^2-‖v‖^2:=sub_pos.mpr fail
  have pos:0<a^2+b^2:=lt_of_le_of_lt (sq_nonneg _) fail
  nlinarith only [squared,mul_pos bad pos]

theorem singularQuadraticTest_two_plane_trace {p n:E3} (un:‖n‖=1) (x v w:E3)
    (orth:inner ℝ v w=0) (same:‖v‖=‖w‖) :
    ‖v‖^2 ≤ fderiv ℝ (fderiv ℝ (singularQuadraticTest p n (3/2))) x v v +
      fderiv ℝ (fderiv ℝ (singularQuadraticTest p n (3/2))) x w w := by
  rw [singularQuadraticTest_hessian,singularQuadraticTest_hessian,←same]
  nlinarith only [two_orthogonal_components_squared_le un orth same]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.singularQuadraticTest_two_plane_trace
