import TwoAxisHelicoid.PuncturedDifferentialResidue

/-! Uniqueness of the proportional polar part, with genuine local
holomorphic extensions; and a residue-free principal part criterion. -/
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Metric
open scoped Topology
set_option maxHeartbeats 1000000

theorem double_pole_holomorphic_difference_unique {h w Q R : ℂ → ℂ} {a b : ℝ}
    (pole : meromorphicOrderAt h 0=(-2:ℤ)) (qa : AnalyticAt ℂ Q 0) (ra : AnalyticAt ℂ R 0)
    (q : ∀ᶠ z in 𝓝[≠] (0:ℂ),w z-I*(a:ℂ)*h z=Q z)
    (r : ∀ᶠ z in 𝓝[≠] (0:ℂ),w z-I*(b:ℂ)*h z=R z) : a=b := by
  by_contra ne
  have cne : I*((b-a:ℝ):ℂ)≠0 := mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (fun h=>ne h.symm)))
  have analytic : AnalyticAt ℂ (fun z=>(Q z-R z)/(I*((b-a:ℝ):ℂ))) 0 :=
    (qa.sub ra).div analyticAt_const cne
  have eq : h =ᶠ[𝓝[≠] (0:ℂ)] fun z=>(Q z-R z)/(I*((b-a:ℝ):ℂ)) := by
    filter_upwards [q,r] with z hz hr
    apply (eq_div_iff cne).mpr
    push_cast
    linear_combination hz-hr
  have nonneg : 0 ≤ meromorphicOrderAt h 0 := by
    rw [meromorphicOrderAt_congr eq]
    exact analytic.meromorphicOrderAt_nonneg
  rw [pole] at nonneg
  have bad : (0:ℤ)≤ -2 := WithTop.coe_le_coe.mp nonneg
  omega

theorem hasPunctureResidue_zero_of_double_pole_expansion {f r : ℂ → ℂ} {A : ℂ}
    (ar : AnalyticAt ℂ r 0) (eq : ∀ᶠ z in 𝓝[≠] (0:ℂ),f z=A/z^2+r z) :
    HasPunctureResidue f 0 := by
  obtain ⟨s,sp,good⟩ := Metric.mem_nhds_iff.mp ar.eventually_analyticAt
  have diff : DifferentiableOn ℂ r (ball 0 s) := fun z hz=>(good hz).differentiableAt.differentiableWithinAt
  let F : ℂ → ℂ:=fun z=> -A/z+wedgeIntegral 0 z r
  refine ⟨F,?_⟩
  filter_upwards [eq,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) sp)] with z hz nz small
  have inv : HasDerivAt (fun z : ℂ=> -A/z) (A/z^2) z := by
    simpa only [zero_mul,mul_one,zero_sub,neg_neg,id_eq] using!
      (hasDerivAt_const z (-A)).div (hasDerivAt_id z) (show z≠0 from nz)
  have prim := diff.isConservativeOn.hasDerivAt_wedgeIntegral diff.continuousOn small
  simpa only [zero_div,sub_zero,hz,F,Pi.add_apply] using! inv.add prim

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.double_pole_holomorphic_difference_unique
#print axioms TwoAxisHelicoid.hasPunctureResidue_zero_of_double_pole_expansion
