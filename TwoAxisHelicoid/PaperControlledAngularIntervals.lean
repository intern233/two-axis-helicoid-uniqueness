import TwoAxisHelicoid.PaperControlledComplexUnitStep

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Function Complex
open scoped Topology

/-- Complex unit steps with small relative height growth can be
concatenated in either angular direction without paying a radial
projection loss at intermediate points. -/
theorem iterate_angular_sheet_steps {M:Type*}[TopologicalSpace M]
    (P:M→ℂ)(h:M→ℝ)(hp:∀y,0 < h y){θ lam:ℝ}(lp:1≤lam)
    (F:C(closedBall (0:ℂ) 1×{v:M|h v < θ*‖P v‖},M))
    (start:∀v,F (⟨0,by simp⟩,v)=v)
    (spec:∀z v,P (F (z,v))=Complex.exp (z:ℂ)*P v ∧ h (F (z,v))≤lam*h v):
    ∀(n:ℕ)(y:M),lam^n*h y < θ*‖P y‖ →
      ∃G:C(Icc (-1:ℝ) 1,M),G ⟨0,by constructor <;> norm_num⟩=y ∧
        ∀t,P (G t)=Complex.exp (((n:ℝ)*(t:ℝ)) • I)*P y ∧ h (G t)≤lam^n*h y:=by
  let B:=Icc (-1:ℝ) 1
  let V:={v:M|h v < θ*‖P v‖}
  let d(t:B):closedBall (0:ℂ) 1:=⟨(t:ℝ) • I,by
    rw [mem_closedBall_zero_iff,norm_smul,Complex.norm_I,mul_one,Real.norm_eq_abs]
    exact abs_le.mpr t.2⟩
  have cd:Continuous d:=(continuous_subtype_val.smul continuous_const).subtype_mk _
  intro n
  induction n with
  | zero=>
    intro y _
    exact ⟨ContinuousMap.const _ y,rfl,fun _=>by simp⟩
  | succ n ih=>
    intro y low
    have lo:lam^n*h y < θ*‖P y‖:=lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ lp (Nat.le_succ n)) (hp y).le) low
    obtain ⟨G,g0,gr⟩:=ih y lo
    have eq(t:B):‖P (G t)‖=‖P y‖:=by rw [(gr t).1,norm_mul,Complex.norm_exp];simp
    let H:B→V:=fun t=>⟨G t,by change h (G t) < θ*‖P (G t)‖;rw [eq];exact (gr t).2.trans_lt lo⟩
    have ch:Continuous H:=G.continuous.subtype_mk _
    refine ⟨⟨fun t=>F (d t,H t),F.continuous.comp (cd.prodMk ch)⟩,?_,?_⟩
    · apply Eq.trans _ g0
      apply Eq.trans _ (start (H ⟨0,by constructor <;> norm_num⟩))
      apply congrArg (fun z=>F (z,_))
      exact Subtype.ext (zero_smul ℝ I)
    intro t
    obtain ⟨eq,bd⟩:=spec (d t) (H t)
    change P (F (d t,H t))=Complex.exp ((((n+1:ℕ):ℝ)*(t:ℝ)) • I)*P y ∧ h (F (d t,H t))≤lam^(n+1)*h y
    change P (F (d t,H t))=Complex.exp ((t:ℝ) • I)*P (G t) at eq
    constructor
    · rw [eq,(gr t).1,←mul_assoc,←Complex.exp_add,←add_smul,Nat.cast_succ]
      congr 3
      ring
    · change h (F (d t,H t))≤lam*h (G t) at bd
      exact bd.trans (by rw [pow_succ];nlinarith [mul_le_mul_of_nonneg_left (gr t).2 (zero_le_one.trans lp)])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.iterate_angular_sheet_steps
