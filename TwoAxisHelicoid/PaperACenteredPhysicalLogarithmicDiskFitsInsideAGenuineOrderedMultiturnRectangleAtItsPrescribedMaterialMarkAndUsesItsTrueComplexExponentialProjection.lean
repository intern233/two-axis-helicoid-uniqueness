import TwoAxisHelicoid.PaperEverySufficientlyFarOriginalMaterialPointInOneFixedPositiveEquatorialConeLiesAtAnyChosenRadialDepthAndPhaseInTheTrueInfiniteOrderedSpiral
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Topology Complex
open scoped Topology

/-- Exact (unwrapped) polar coordinates of a centered logarithmic disk
on a material spiral, in turns rather than radians. -/
theorem an_actual_spiral_of_sufficient_angular_width_and_radial_depth_contains_a_centered_embedded_logarithmic_disk_with_exact_exponential_projection
    (D:ℝ)(dp:0<D)(θ:ℝ)(interval:θ∈Ico (D+1) (D+1+1)):
    let B:=2*(D+1)+2
    let r₀:=Real.exp D
    ∃Z:C(ball (0:ℂ) D,Ici (1:ℝ) × Icc (0:ℝ) B),Injective Z ∧
      (Z ⟨0,mem_ball_self dp⟩).1.val=r₀ ∧ (Z ⟨0,mem_ball_self dp⟩).2.val=θ ∧
      ∀z:ball (0:ℂ) D,(Z z).1.val • orientationRay ((Z z).2.val:OrientationCircle)=
        exp z.val*(r₀ • orientationRay (θ:OrientationCircle)):=by
  intro B r₀
  let U:=ball (0:ℂ) D
  let k:=2*Real.pi
  have kp:1<k:=by dsimp [k];linarith only [Real.pi_gt_three]
  have kp':0<k:=zero_lt_one.trans kp
  let r(z:U):Ici (1:ℝ):=⟨Real.exp (D+z.val.re),by
    apply Real.one_le_exp
    have bd:|z.val.re|<D:=(abs_re_le_norm _).trans_lt (mem_ball_zero_iff.mp z.property)
    linarith only [(abs_lt.mp bd).1]⟩
  let u(z:U):Icc (0:ℝ) B:=⟨θ+z.val.im/k,by
    have bd:|z.val.im|<D:=(abs_im_le_norm _).trans_lt (mem_ball_zero_iff.mp z.property)
    have widen:D≤D*k:=by nlinarith only [mul_pos dp (sub_pos.mpr kp)]
    have small:|z.val.im/k|<D:=by rw [abs_div,abs_of_pos kp'];exact (div_lt_iff₀ kp').mpr (bd.trans_le widen)
    constructor
    · linarith only [interval.1,(abs_lt.mp small).1]
    · change θ+z.val.im/k≤2*(D+1)+2;linarith only [interval.2,(abs_lt.mp small).2]⟩
  have cr:Continuous r:=((Real.continuous_exp.comp (continuous_const.add (Complex.continuous_re.comp continuous_subtype_val))).subtype_mk _)
  have cu:Continuous u:=((continuous_const.add ((Complex.continuous_im.comp continuous_subtype_val).div_const k)).subtype_mk _)
  let Z:C(U,Ici (1:ℝ) × Icc (0:ℝ) B):=⟨fun z=>(r z,u z),cr.prodMk cu⟩
  have ray(t:ℝ):orientationRay (t:OrientationCircle)=exp (((k*t:ℝ):ℂ)*I):=by
    simp only [k,orientationRay,orientationCircleHomeomorph,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,Circle.coe_exp,div_one]
  refine ⟨Z,?_,by simp [Z,r,r₀],by simp [Z,u],?_⟩
  · intro z w eq
    have er:=congrArg (fun p:Ici (1:ℝ) × Icc (0:ℝ) B=>p.1.val) eq
    have et:=congrArg (fun p:Ici (1:ℝ) × Icc (0:ℝ) B=>p.2.val) eq
    change Real.exp (D+z.val.re)=Real.exp (D+w.val.re) at er
    change θ+z.val.im/k=θ+w.val.im/k at et
    apply Subtype.ext
    apply Complex.ext
    · exact add_left_cancel (Real.exp_injective er)
    · have q:=add_left_cancel et
      exact (div_left_inj' kp'.ne').mp q
  · intro z
    change (Real.exp (D+z.val.re)) • orientationRay ((θ+z.val.im/k:ℝ):OrientationCircle)=_
    rw [ray,ray,Complex.real_smul,Complex.real_smul,Complex.ofReal_exp,show (r₀:ℂ)=exp (D:ℂ) from Complex.ofReal_exp D,←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
    apply congrArg exp
    push_cast
    have idz:((z.val.re:ℂ)+(z.val.im:ℂ)*I)=z.val:=Complex.re_add_im _
    have eq:k*(θ+z.val.im/k)=k*θ+z.val.im:=by field_simp
    rw_mod_cast [eq]
    push_cast
    linear_combination idz
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_actual_spiral_of_sufficient_angular_width_and_radial_depth_contains_a_centered_embedded_logarithmic_disk_with_exact_exponential_projection
