import TwoAxisHelicoid.PaperJointComplexSheetStep

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Function Complex
open scoped Topology

/-- Iterating a continuous complex unit step gives a log disk with
radius growing linearly in the number of steps. Its admissible height
threshold decreases only exponentially. -/
theorem iterate_complex_sheet_steps {M:Type*}[TopologicalSpace M]
    (P:M→ℂ)(h:M→ℝ)(hp:∀y,0 < h y){θ:ℝ}(tp:0 < θ)
    (F:C(closedBall (0:ℂ) 1×{v:M|h v < θ*‖P v‖},M))
    (start:∀v,F (⟨0,by simp⟩,v)=v)
    (spec:∀z v,P (F (z,v))=Complex.exp (z:ℂ)*P v ∧ h (F (z,v))≤2*h v):
    ∀(n:ℕ)(y:M),(2*Real.exp 1)^n*h y < θ*‖P y‖ →
      ∃G:C(closedBall (0:ℂ) 1,M),G ⟨0,by simp⟩=y ∧
        ∀z,P (G z)=(Complex.exp (z:ℂ))^n*P y ∧ h (G z)≤2^n*h y:=by
  let B:=closedBall (0:ℂ) 1
  let V:={v:M|h v < θ*‖P v‖}
  have eb:1≤Real.exp 1:=Real.one_le_exp zero_le_one
  have bb:1≤2*Real.exp 1:=by linarith
  intro n
  induction n with
  | zero =>
    intro y _
    exact ⟨ContinuousMap.const _ y,rfl,fun _=>by simp⟩
  | succ n ih =>
    intro y low
    have low':(2*Real.exp 1)^n*h y < θ*‖P y‖:=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ bb (Nat.le_succ n)) (hp y).le) low
    obtain ⟨G,g0,gr⟩:=ih y low'
    have inside(z:B):G z∈V:=by
      have val: -1≤(z:ℂ).re:=by
        have hn:=mem_closedBall_zero_iff.mp z.2
        linarith [abs_re_le_norm (z:ℂ),neg_abs_le (z:ℂ).re]
      have e:Real.exp (-1)≤‖Complex.exp (z:ℂ)‖:=by rw [Complex.norm_exp];exact Real.exp_le_exp.mpr val
      have bd:=mul_lt_mul_of_pos_left low' (pow_pos (Real.exp_pos (-1)) n)
      have eq:(Real.exp (-1))^n*(2*Real.exp 1)^n=(2:ℝ)^n:=by
        rw [←mul_pow,show Real.exp (-1)*(2*Real.exp 1)=2 by rw [Real.exp_neg];field_simp]
      rw [←mul_assoc,eq] at bd
      change h (G z) < θ*‖P (G z)‖
      rw [(gr z).1,norm_mul,norm_pow]
      apply (gr z).2.trans_lt (bd.trans_le ?_)
      rw [show (Real.exp (-1))^n*(θ*‖P y‖)=θ*((Real.exp (-1))^n*‖P y‖) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Real.exp_pos _).le e n) (norm_nonneg _)) tp.le
    let H:B→V:=fun z=>⟨G z,inside z⟩
    have ch:Continuous H:=G.continuous.subtype_mk _
    refine ⟨⟨fun z=>F (z,H z),F.continuous.comp (continuous_id.prodMk ch)⟩,?_,?_⟩
    · exact (start _).trans g0
    intro z
    obtain ⟨eq,bd⟩:=spec z (H z)
    change P (F (z,H z))=(Complex.exp (z:ℂ))^(n+1)*P y ∧ h (F (z,H z))≤2^(n+1)*h y
    change P (F (z,H z))=Complex.exp (z:ℂ)*P (G z) at eq
    constructor
    · rw [eq,(gr z).1,pow_succ];ring
    · change h (F (z,H z))≤2*h (G z) at bd
      apply bd.trans
      rw [pow_succ]
      linarith [(gr z).2]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.iterate_complex_sheet_steps
