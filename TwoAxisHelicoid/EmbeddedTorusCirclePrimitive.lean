import TwoAxisHelicoid.EmbeddedPlaneCircleWinding
import TwoAxisHelicoid.TorusEssentialCircleProperLift

/-! An actual embedded essential circle in a complex torus has a primitive
lattice period. The proof projects to a genuine exponential cylinder and
uses the proved winding bound for simple plane circles. -/
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Metric Topology
open scoped Topology
set_option maxHeartbeats 1800000

private theorem direction_exp_two_pi_I (z : ℂ) :
    planeOrientationDirection (Complex.exp (2*Real.pi*I*z))=(z.re : OrientationCircle) := by
  have he : Complex.exp (2*Real.pi*I*z)=
      Real.exp (-2*Real.pi*z.im) • orientationRay (z.re : OrientationCircle) := by
    have hs : (2*Real.pi*I*z : ℂ)=(-2*Real.pi*z.im : ℝ)+(2*Real.pi*z.re : ℝ)*I := by
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    rw [hs,Complex.exp_add]
    simp [orientationRay,orientationCircleHomeomorph,AddCircle.homeomorphCircle_apply,
      AddCircle.toCircle_apply_mk,Circle.coe_exp,Complex.real_smul]
  rw [he,planeOrientationDirection_scaled_ray (Real.exp_pos _)]

theorem embedded_torus_circle_period_primitive (L : PeriodPair)
    (u : OrientationCircle → PeriodTorus L) (hu : IsEmbedding u)
    (F : ℝ → ℂ) (hF : Continuous F)
    (hprojection : ∀ t,periodTorusProjection L (F t)=u (t : OrientationCircle))
    (ω : ℂ) (hω : ω≠0) (hperiod : ∀ t,F (t+1)=F t+ω) :
    ∀ k : ℤ,∀ ν∈L.lattice,ω=(k : ℝ) • ν → k=1 ∨ k= -1 := by
  intro k ν hν heq
  have hν0 : ν≠0 := by intro hz; simp [hz] at heq; exact hω heq
  have hk0 : k≠0 := by intro hz; simp [hz] at heq; exact hω heq
  let f : ℝ → ℂ := fun t => Complex.exp (2*Real.pi*I*(F t/ν))
  have hf : Continuous f := Complex.continuous_exp.comp
    (continuous_const.mul (hF.div_const ν))
  have fp : Function.Periodic f 1 := by
    intro t
    have hs : 2*Real.pi*I*(F (t+1)/ν)=2*Real.pi*I*(F t/ν)+(k : ℂ)*(2*Real.pi*I) := by
      rw [hperiod,heq,Complex.real_smul,Complex.ofReal_intCast,add_div,mul_div_cancel_right₀ _ hν0]
      ring
    dsimp [f]
    rw [hs,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  let v : OrientationCircle → ℂ := fp.lift
  have vc : Continuous v := continuous_coinduced_dom.mpr hf
  have vi : Function.Injective v := by
    intro a b hab
    induction a using QuotientAddGroup.induction_on with | H a =>
      induction b using QuotientAddGroup.induction_on with | H b =>
        change f a=f b at hab
        obtain ⟨j,hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp hab
        have hcoef : (2*Real.pi*I : ℂ)≠0 := by simp [Real.pi_ne_zero]
        have he : F a/ν=F b/ν+(j : ℂ) := by
          apply mul_left_cancel₀ hcoef
          convert hj using 1
          ring
        have hd : F a=F b+(j : ℂ)*ν := by
          have h := congrArg (fun z : ℂ => z*ν) he
          simpa only [add_mul,div_mul_cancel₀ _ hν0] using h
        apply hu.injective
        rw [← hprojection,← hprojection,hd]
        apply periodTorusProjection_add_lattice
        simpa only [zsmul_eq_mul] using L.lattice.smul_mem j hν
  have ve : IsEmbedding v := (vc.isClosedEmbedding vi).isEmbedding
  have vn : ∀ a,v a≠0 := by
    intro a
    induction a using QuotientAddGroup.induction_on with | H a => exact Complex.exp_ne_zero _
  have vd : HasOrientationCircleDegree (fun a => planeOrientationDirection (v a)) k := by
    refine ⟨fun t => (F t/ν).re,Complex.continuous_re.comp (hF.div_const ν),?_,?_⟩
    · intro t
      change ((F t/ν).re : OrientationCircle)=planeOrientationDirection (Complex.exp (2*Real.pi*I*(F t/ν)))
      exact (direction_exp_two_pi_I _).symm
    · intro t
      change (F (t+1)/ν).re=(F t/ν).re+(k : ℝ)
      rw [hperiod,heq,Complex.real_smul,Complex.ofReal_intCast,add_div,mul_div_cancel_right₀ _ hν0]
      simp
  exact (embedded_plane_circle_winding_unit_or_zero v ve vn vd).resolve_left hk0

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.embedded_torus_circle_period_primitive
