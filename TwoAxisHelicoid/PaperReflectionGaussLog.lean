import TwoAxisHelicoid.PaperRegularChartLogFactor

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology ComplexConjugate

/-- The reciprocal-conjugate symmetry on the target and an antiholomorphic
source reflection force winding zero. No logarithmic period is presupposed. -/
theorem holomorphic_log_of_reciprocal_reflection {g k : ℂ → ℂ}
    (reg : ∀ᶠ z in 𝓝[≠] (0:ℂ), AnalyticAt ℂ g z ∧ g z ≠ 0)
    (ak : AnalyticAt ℂ k 0) (k0 : k 0 = 0) (kn : deriv k 0 ≠ 0)
    (symm : ∀ᶠ z in 𝓝[≠] (0:ℂ), g (k z) * conj (g (conj z)) = 1) :
    ∃ F : ℂ → ℂ, ∀ᶠ z in 𝓝[≠] (0:ℂ), AnalyticAt ℂ F z ∧ g z = exp (F z) := by
  obtain ⟨r,hr,hrg⟩ := Metric.mem_nhdsWithin_iff.mp reg
  obtain ⟨n,F,fac⟩ := punctured_holomorphic_unit_factor (g := g) hr (fun z p s =>
    hrg ⟨mem_ball_zero_iff.mpr s,norm_pos_iff.mp p⟩)
  let U := ball (0:ℂ) r ∩ {0}ᶜ
  have op : IsOpen U := isOpen_ball.inter isOpen_compl_singleton
  have df : DifferentiableOn ℂ F U := fun z h =>
    (fac z (norm_pos_iff.mpr h.2) (mem_ball_zero_iff.mp h.1)).1.differentiableAt.differentiableWithinAt
  have good : ∀ᶠ z in 𝓝[≠] (0:ℂ), AnalyticAt ℂ F z ∧ g z = z^n*exp (F z) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) hr),self_mem_nhdsWithin] with z hs hn
    exact ⟨df.analyticOnNhd op z ⟨hs,hn⟩,(fac z (norm_pos_iff.mpr hn) (mem_ball_zero_iff.mp hs)).2⟩
  obtain ⟨L,al,he⟩ := regular_chart_log_factor ak k0 kn
  have kt : Tendsto k (𝓝[≠] (0:ℂ)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [k0] using ak.continuousAt.continuousWithinAt.tendsto (s := ({0}ᶜ : Set ℂ))
    · filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z h hn
      exact fun hz => (mul_ne_zero (show z ≠ 0 from hn) (exp_ne_zero _)) (h.symm.trans hz)
  let A := fun z : ℂ => (n:ℂ)*L z + F (k z) + (conj ∘ F ∘ conj) z
  have winding : n+n = 0 := by
    apply zero_winding_of_punctured_exponential A
    filter_upwards [kt.eventually good,conjugation_tendsto_punctured_origin.eventually good,
      he.filter_mono nhdsWithin_le_nhds,al.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      ak.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,symm,self_mem_nhdsWithin] with z gk gc kv alz akz law nz
    have ac : AnalyticAt ℂ (conj ∘ F ∘ conj) z := by
      simpa only [starRingEnd_self_apply] using reflected_analytic_germ gc.1
    refine ⟨((alz.differentiableAt.const_mul (n:ℂ)).add (gk.1.comp akz).differentiableAt).add ac.differentiableAt,?_⟩
    change g (k z) * conj (g (conj z)) = 1 at law
    have pow_eq : (k z)^n = z^n * (exp (L z))^n := by rw [kv,mul_zpow]
    rw [gk.2,gc.2,map_mul,map_zpow₀,starRingEnd_self_apply,← Complex.exp_conj,pow_eq] at law
    dsimp only [A,Function.comp_apply]
    rw [zpow_add₀ (show z ≠ 0 from nz),exp_add,exp_add,exp_int_mul]
    linear_combination law
  have zero : n = 0 := by omega
  exact ⟨F,good.mono fun z h => ⟨h.1,by simpa [zero] using h.2⟩⟩

end TwoAxisHelicoid.Paper
