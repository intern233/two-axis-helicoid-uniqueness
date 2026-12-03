import TwoAxisHelicoid.LogarithmicGraphCoordinates

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function
open scoped ComplexConjugate

/-- A consistently separated one-turn pair on a complete log sheet
implies injectivity for all pairs of parameters, across arbitrary numbers
of turns. Pointwise angular monotonicity of the height is unnecessary. -/
theorem full_log_graph_injective_of_turn_separation {a : ℝ} {u : ℂ → ℝ}
    (sep : (∀ z:ℂ, a<z.re → u z<u (z+logarithmicGraphStep)) ∨
      (∀ z:ℂ, a<z.re → u (z+logarithmicGraphStep)<u z)) :
    InjOn (logarithmicGraph u) {z:ℂ | a<z.re} := by
  intro x hx y hy eq
  have e : exp x=exp y := Complex.ext (congrFun eq 0) (congrFun eq 1)
  obtain ⟨k,hk⟩ := exp_eq_exp_iff_exists_int.mp e
  let t := fun n:ℤ => y + (n:ℂ)*logarithmicGraphStep
  have t0 : t 0=y := by simp [t]
  have tk : t k=x := hk.symm
  have next (n:ℤ) : t (n+1)=t n+logarithmicGraphStep := by
    simp only [t,Int.cast_add,Int.cast_one]
    ring
  have re (n:ℤ) : a<(t n).re := by
    simpa [t,logarithmicGraphStep,mul_re,mul_im] using hy
  have eqv : (u ∘ t) k=(u ∘ t) 0 := by
    simp only [comp_apply,tk,t0]
    simpa [logarithmicGraph] using congrFun eq 2
  have ord : k=0 := by
    rcases sep with hp|hn
    · have mono : StrictMono (u ∘ t) := strictMono_int_of_lt_succ (fun n => by
        simp only [comp_apply,next]
        exact hp _ (re n))
      exact mono.injective eqv
    · have mono : StrictMono (fun n:ℤ => -u (t n)) := strictMono_int_of_lt_succ (fun n => by
        rw [next]
        exact neg_lt_neg (hn _ (re n)))
      exact mono.injective (congrArg Neg.neg eqv)
  exact tk.symm.trans (ord ▸ t0)

end TwoAxisHelicoid.Paper
