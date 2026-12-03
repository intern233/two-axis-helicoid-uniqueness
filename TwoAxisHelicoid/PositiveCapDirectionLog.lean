import TwoAxisHelicoid.PlanarArcEndpointLog

namespace TwoAxisHelicoid
open Complex Set Topology
open scoped InnerProductSpace unitInterval

/-- A continuous tangent field with arbitrary positive speed on an
embedded disk cap has the same endpoint choice of logarithm as the
derivative. The two endpoint values are fixed simultaneously. -/
theorem positive_disk_cap_direction_log {γ : ℝ → ℂ}
    (smooth : ContDiff ℝ 1 γ) (one : InjOn γ (Icc (0:ℝ) 1))
    (regular : ∀ s∈Icc (0:ℝ) 1, deriv γ s≠0)
    (disk : ∀ s∈Icc (0:ℝ) 1, ‖γ s‖≤‖γ 0‖ ∧ ‖γ s‖≤‖γ 1‖)
    (enters : 0<⟪-γ 0,deriv γ 0⟫_ℝ) (exits : 0<⟪γ 1,deriv γ 1⟫_ℝ)
    (T : C(I,ℂ)) (parallel : ∀ s : I, ∃ r : ℝ, 0<r ∧ T s=(r:ℂ)*deriv γ (s:ℝ)) :
    let C := γ 1-γ 0
    ∃ K : C(I,ℂ), (∀ s, exp (K s)=T s/C) ∧ K 0=log (T 0/C) ∧ K 1=log (T 1/C) := by
  intro chord
  have zmem : (0:ℝ)∈Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have omem : (1:ℝ)∈Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have nc : chord≠0 := sub_ne_zero.mpr fun eq => one_ne_zero (one omem zmem eq)
  let m (s : I) := (T s/deriv γ (s:ℝ)).re
  have cm : Continuous m := continuous_re.comp (T.continuous.div
    (smooth.continuous_deriv_one.comp continuous_subtype_val) (fun s => regular s s.2))
  have both (s : I) : 0<m s ∧ T s=(m s:ℂ)*deriv γ (s:ℝ) := by
    obtain ⟨r,rp,eq⟩ := parallel s
    have real : m s=r := by
      change (T s/deriv γ (s:ℝ)).re=r
      rw [eq,mul_div_cancel_right₀ _ (regular s s.2),ofReal_re]
    rw [real]
    exact ⟨rp,eq⟩
  obtain ⟨B,base,left,right⟩ := embedded_disk_arc_relative_tangent_log smooth one regular disk enters exits
  have cLog : Continuous (fun s : I => ((Real.log (m s):ℝ):ℂ)) :=
    continuous_ofReal.comp (cm.log fun s => (both s).1.ne')
  let K : C(I,ℂ) := ⟨fun s => ((Real.log (m s):ℝ):ℂ)+B s,cLog.add B.continuous⟩
  have endpoint (s : I) : log (T s/chord)=(Real.log (m s):ℂ)+log (deriv γ s/chord) := by
    have eq : T s/chord=(m s:ℂ)*(deriv γ s/chord) := by rw [←mul_div_assoc,(both s).2.symm]
    rw [eq,Complex.log_ofReal_mul (both s).1 (div_ne_zero (regular s s.2) nc)]
  refine ⟨K,fun s => ?_,?_,?_⟩
  · change exp ((Real.log (m s):ℂ)+B s)=T s/chord
    rw [exp_add,← ofReal_exp,Real.exp_log (both s).1,base,←mul_div_assoc,(both s).2.symm]
  · change (Real.log (m 0):ℂ)+B 0=_
    rw [endpoint,left] ; rfl
  · change (Real.log (m 1):ℂ)+B 1=_
    rw [endpoint,right] ; rfl

end TwoAxisHelicoid
