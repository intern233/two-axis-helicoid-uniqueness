module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology

/-- Differentiate any local continuous lift of the polar angle, including
through points on the negative real axis. The logarithm used to compute
the derivative is centered at the value of the same curve. -/
theorem measured_polar_angle_hasDerivAt {W : ℝ → ℂ} {θ : ℝ → ℝ} {x : ℝ} {D : ℂ}
    (der : HasDerivAt W D x) (nz : W x≠0) (angle : ContinuousAt θ x)
    (polar : ∀ᶠ t in 𝓝 x, W t=(‖W t‖:ℂ)*exp ((θ t:ℂ)*I)) :
    HasDerivAt θ (D/W x).im x := by
  let V (t : ℝ) := W t/W x
  have base : V x=1 := div_self nz
  have dv : HasDerivAt V (D/W x) x := der.div_const _
  have slit : V x∈slitPlane := base ▸ one_mem_slitPlane
  have dl : HasDerivAt (fun t => log (V t)) (D/W x) x := by
    simpa only [Function.comp_def,base,inv_one,smul_eq_mul,mul_one,one_mul] using!
      (Complex.hasDerivAt_log slit).scomp x dv
  have dim : HasDerivAt (fun t => θ x+(log (V t)).im) (D/W x).im x :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x dl).const_add _
  have lo := angle.eventually (lt_mem_nhds (show θ x-Real.pi<θ x by linarith [Real.pi_pos]))
  have hi := angle.eventually (gt_mem_nhds (show θ x<θ x+Real.pi by linarith [Real.pi_pos]))
  apply dim.congr_of_eventuallyEq
  filter_upwards [polar,lo,hi,der.continuousAt.eventually_ne nz] with t pt low high n
  let δ : ℂ := ((θ t-θ x:ℝ):ℂ)*I
  have idelta : δ.im=θ t-θ x := by simp [δ]
  have small : log (exp δ)=δ := Complex.log_exp (by rw [idelta]; linarith) (by rw [idelta]; linarith)
  have writeV : V t=(((‖W t‖/‖W x‖:ℝ):ℂ))*exp δ := by
    change W t/W x=_
    calc W t/W x=((‖W t‖:ℂ)*exp ((θ t:ℂ)*I))/((‖W x‖:ℂ)*exp ((θ x:ℂ)*I)) :=
           congrArg₂ (·/·) pt polar.self_of_nhds
         _=_ := by
           rw [show δ=(θ t:ℂ)*I-(θ x:ℂ)*I by dsimp [δ]; push_cast; ring,
             exp_sub,ofReal_div]
           ring
  rw [writeV,Complex.log_ofReal_mul (div_pos (norm_pos_iff.mpr n) (norm_pos_iff.mpr nz)) (exp_ne_zero δ),small,
    add_im,ofReal_im,zero_add,idelta]
  ring

/-- A measured nonzero limiting angular velocity yields strict
monotonicity of the oriented angle on an entire tail interval. -/
theorem eventually_signed_angle_monotone {W D : ℝ → ℂ} {θ : ℝ → ℝ} {v : ℝ}
    (positive : 0<v)
    (regular : ∀ᶠ t in atTop, HasDerivAt W (D t) t ∧ W t≠0 ∧ ContinuousAt θ t ∧
      W t=(‖W t‖:ℂ)*exp ((θ t:ℂ)*I))
    (limit : Tendsto (fun t => (D t/W t).im) atTop (𝓝 v)) :
    ∃ a, StrictMonoOn θ (Ici a) := by
  obtain ⟨a,above⟩ := eventually_atTop.mp (regular.and (limit.eventually (lt_mem_nhds positive)))
  refine ⟨a,strictMonoOn_of_deriv_pos (convex_Ici _) (fun t ht => (above t ht).1.2.2.1.continuousWithinAt) ?_⟩
  intro t ht
  have inside : a<t := by simpa only [interior_Ici,mem_Ioi] using ht
  have h := (above t inside.le).1
  have polar : ∀ᶠ s in 𝓝 t, W s=(‖W s‖:ℂ)*exp ((θ s:ℂ)*I) :=
    (lt_mem_nhds inside).mono fun s h' => (above s h'.le).1.2.2.2
  rw [(measured_polar_angle_hasDerivAt h.1 h.2.1 h.2.2.1 polar).deriv]
  exact (above t inside.le).2

end TwoAxisHelicoid
