import TwoAxisHelicoid.PaperSharpCenteredPhysicalSlopeBoundsControlAllPairsOfPointsOnALiftedPath
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology unitInterval NNReal

/-- Polar interpolation joins two points within the same range of radii.
Its speed is bounded independently of the endpoints and their arguments. -/
theorem two_points_in_a_closed_unit_planar_annulus_are_joined_at_uniform_bounded_speed
    {d:ℝ}(dp:0≤d){z w:ℂ}(z0:d≤‖z‖)(z1:‖z‖≤1)(w0:d≤‖w‖)(w1:‖w‖≤1):
    ∃γ:C(unitInterval,ℂ),γ 0=z ∧ γ 1=w ∧ (∀t,d≤‖γ t‖ ∧ ‖γ t‖≤1) ∧ LipschitzWith 10 γ:=by
  let r:=fun t:ℝ=>‖z‖+t*(‖w‖-‖z‖)
  let θ:=fun t:ℝ=>z.arg+t*(w.arg-z.arg)
  let u:=fun t:ℝ=>Complex.exp ((θ t:ℂ)*Complex.I)
  let f:=fun t:ℝ=>(r t:ℂ)*u t
  have rad(t:ℝ)(ht:t∈Icc (0:ℝ) 1):d≤r t ∧ r t≤1:=by
    dsimp only [r]
    constructor
    · nlinarith only [mul_nonneg (sub_nonneg.mpr z0) (sub_nonneg.mpr ht.2),mul_nonneg ht.1 (sub_nonneg.mpr w0)]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr z1) (sub_nonneg.mpr ht.2),mul_nonneg ht.1 (sub_nonneg.mpr w1)]
  have un(t:ℝ):‖u t‖=1:=by simp [u,Complex.norm_exp]
  have dr(t:ℝ):HasDerivAt r (‖w‖-‖z‖) t:=by
    simpa [r] using (((hasDerivAt_id t).mul_const (‖w‖-‖z‖)).const_add ‖z‖)
  have dt(t:ℝ):HasDerivAt θ (w.arg-z.arg) t:=by
    simpa [θ] using (((hasDerivAt_id t).mul_const (w.arg-z.arg)).const_add z.arg)
  have du(t:ℝ):HasDerivAt u (u t*((w.arg-z.arg:ℝ):ℂ)*Complex.I) t:=by
    simpa only [u,mul_assoc] using (((dt t).ofReal_comp.mul_const Complex.I).cexp)
  let v:=fun t:ℝ=>((‖w‖-‖z‖:ℝ):ℂ)*u t+(r t:ℂ)*(u t*((w.arg-z.arg:ℝ):ℂ)*Complex.I)
  have df(t:ℝ):HasDerivAt f (v t) t:=(dr t).ofReal_comp.mul (du t)
  have speed(t:ℝ)(ht:t∈Icc (0:ℝ) 1):‖v t‖≤(10:ℝ):=by
    have hb:=norm_add_le (((‖w‖-‖z‖:ℝ):ℂ)*u t) ((r t:ℂ)*(u t*((w.arg-z.arg:ℝ):ℂ)*Complex.I))
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,un,Complex.norm_I,mul_one,one_mul] at hb
    have small:|‖w‖-‖z‖|≤1:=abs_le.mpr ⟨by linarith [norm_nonneg w],by linarith [norm_nonneg z]⟩
    have angle:|w.arg-z.arg|≤8:=by
      have hw:=abs_le.mp (Complex.abs_arg_le_pi w)
      have hz:=abs_le.mp (Complex.abs_arg_le_pi z)
      exact abs_le.mpr ⟨by linarith [Real.pi_lt_four],by linarith [Real.pi_lt_four]⟩
    have rb:|r t|≤1:=by rw [abs_of_nonneg (dp.trans (rad t ht).1)];exact (rad t ht).2
    have ua:=mul_le_mul rb angle (abs_nonneg _) zero_le_one
    exact hb.trans (by linarith only [small,ua])
  let γ:C(unitInterval,ℂ):=⟨fun t=>f t,(continuous_iff_continuousAt.mpr (fun t=>(df t).continuousAt)).comp continuous_subtype_val⟩
  have lip:LipschitzOnWith 10 f (Icc 0 1):=(convex_Icc (0:ℝ) 1).lipschitzOnWith_of_nnnorm_deriv_le
    (fun t _=>(df t).differentiableAt) (fun t ht=>by rw [(df t).deriv];exact speed t ht)
  refine ⟨γ,?_,?_,?_,fun x y=>lip x.2 y.2⟩
  · simp [γ,f,u,r,θ]
  · simp [γ,f,u,r,θ]
  · intro t
    change d≤‖(r t:ℂ)*u t‖ ∧ ‖(r t:ℂ)*u t‖≤1
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (dp.trans (rad t t.2).1),un,mul_one]
    exact rad t t.2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_points_in_a_closed_unit_planar_annulus_are_joined_at_uniform_bounded_speed
