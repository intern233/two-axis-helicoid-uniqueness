import TwoAxisHelicoid.PaperRoundEndIdealReflectionNontrivial
import TwoAxisHelicoid.OrientationCircleDecreasingLift
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Metric
open scoped Topology
/-- A nonidentity topological involution of a round circle has only
finitely many fixed directions. This proof counts integral crossings
of a strictly decreasing real lift. -/
theorem nontrivial_orientation_circle_involution_finite_fixed
    (h:OrientationCircle≃ₜOrientationCircle)(inv:Involutive h)
    (non:(h:OrientationCircle→OrientationCircle)≠id):{x:OrientationCircle|h x=x}.Finite:=by
  by_cases existsFixed:∃x:OrientationCircle,h x=x
  · obtain ⟨a,fix⟩:=existsFixed
    obtain ⟨F,fc,lift,period⟩:=orientationCircle_nontrivial_fixed_involution_degree h inv fix non
    have per(t:ℝ):F (t+1)=F t-1:=by simpa [sub_eq_add_neg] using period t
    have anti:=orientationCircle_degree_neg_one_lift_strictAnti h.injective fc lift per
    let D(t:ℝ):=F t-t
    have dec:StrictAnti D:=by intro x y xy;dsimp [D];linarith [anti xy]
    let J:Set ℤ:=Icc ⌊D 1⌋ ⌈D 0⌉
    have finite:J.Finite:=finite_Icc _ _
    let V:Set ℝ:=(fun n:ℤ=>(n:ℝ)) '' J
    have pre:(D ⁻¹' V).Finite:=(finite.image _).preimage dec.injective.injOn
    apply (pre.image (fun x:ℝ=>(x:OrientationCircle))).subset
    intro p fixed
    obtain ⟨t,tt,e⟩:=AddCircle.eq_coe_Ico p
    refine ⟨t,?_,e⟩
    have f:h (t:OrientationCircle)=(t:OrientationCircle):=by rw [e];exact fixed
    have zero:((D t:ℝ):OrientationCircle)=0:=by
      change ((F t-t:ℝ):OrientationCircle)=0
      rw [AddCircle.coe_sub,lift,f,sub_self]
    obtain ⟨i,id⟩:=(AddCircle.coe_eq_zero_iff (1:ℝ)).mp zero
    have di:(i:ℝ)=D t:=by simpa using id
    refine ⟨i,?_,di⟩
    have lo:=dec.antitone tt.2.le
    have hi:=dec.antitone tt.1
    exact ⟨Int.floor_le_floor (di ▸ lo) |>.trans_eq (Int.floor_intCast i),
      (Int.ceil_intCast i).symm.trans_le (Int.ceil_le_ceil (di ▸ hi))⟩
  · have em:{x:OrientationCircle|h x=x}=∅:=Set.eq_empty_iff_forall_notMem.mpr fun x hx=>existsFixed ⟨x,hx⟩
    rw [em];exact finite_empty

/-- Radial normalization identifies the geometric circle of radius r
with the model on which real orientation degrees are computed. -/
def roundIdealOrientationCircle {r:ℝ}(rp:0<r):RoundEndIdealCircle r≃ₜOrientationCircle:=
  let G:RoundEndIdealCircle r≃ₜCircle:=
    { toFun:=fun z=>⟨(z:ℂ)/(r:ℂ),by
        change dist ((z:ℂ)/(r:ℂ)) 0=1
        rw [dist_zero_right,norm_div,z.property,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp,div_self rp.ne']⟩
      invFun:=fun w=>⟨(r:ℂ)*(w:ℂ),by rw [norm_mul,Circle.norm_coe,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp,mul_one]⟩
      left_inv:=fun z=>Subtype.ext (by change (r:ℂ)*((z:ℂ)/(r:ℂ))=z;rw [mul_div_assoc'];exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr rp.ne'))
      right_inv:=fun w=>Subtype.ext (by change (r:ℂ)*(w:ℂ)/(r:ℂ)=w;exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr rp.ne'))
      continuous_toFun:=by fun_prop
      continuous_invFun:=by fun_prop }
  G.trans orientationCircleHomeomorph.symm

theorem round_reflection_with_nontrivial_action_finite_fixed {r:ℝ}(rp:0<r)
    (B:RoundEndIdealCircle r≃ₜRoundEndIdealCircle r)(inv:Involutive B)
    (non:(B:RoundEndIdealCircle r→RoundEndIdealCircle r)≠id):{x:RoundEndIdealCircle r|B x=x}.Finite:=by
  let e:=roundIdealOrientationCircle rp
  let h:=e.symm.trans (B.trans e)
  have mv(x:OrientationCircle):h x=e (B (e.symm x)):=rfl
  have hi:Involutive h:=by intro x;rw [mv,mv,e.symm_apply_apply,inv,e.apply_symm_apply]
  have hn:(h:OrientationCircle→OrientationCircle)≠id:=by
    intro eq;apply non;funext x
    have val:=congrFun eq (e x)
    change e (B (e.symm (e x)))=e x at val
    change B x=x
    exact e.injective (by simpa only [e.symm_apply_apply] using val)
  have fin:=nontrivial_orientation_circle_involution_finite_fixed h hi hn
  apply (fin.preimage e.injective.injOn).subset
  intro q fixed
  change e (B (e.symm (e q)))=e q
  rw [e.symm_apply_apply,fixed]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.round_reflection_with_nontrivial_action_finite_fixed

