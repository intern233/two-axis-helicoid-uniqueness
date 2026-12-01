import TwoAxisHelicoid.NullGaussOrientation

/-! The Gauss divisor can be normalized by changing z to -z, with no
ambient reflection or change to the original normal field. -/
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter
open scoped Topology
set_option maxHeartbeats 1800000

theorem analytic_inverse_simple_zero_not_analytic {g : ℂ → ℂ} {z : ℂ}
    (inv : AnalyticAt ℂ (fun w=>(g w)⁻¹) z) (zero : (g z)⁻¹=0)
    (simple : deriv (fun w=>(g w)⁻¹) z≠0) : ¬AnalyticAt ℂ g z := by
  intro analytic
  rcases inv.eventually_eq_zero_or_eventually_ne_zero with vanishes | nonzero
  · have eq : (fun w=>(g w)⁻¹) =ᶠ[𝓝 z] fun _=>0:=vanishes
    apply simple
    rw [eq.deriv_eq]
    simp
  · have eq : (fun w=>g w*(g w)⁻¹) =ᶠ[𝓝[≠] z] fun _=>1 :=
      nonzero.mono (fun w hw=>mul_inv_cancel₀ (fun zero=>hw (by rw [zero,inv_zero])))
    have limit:=tendsto_nhds_unique_of_eventuallyEq (l:=𝓝[≠] z)
      (analytic.continuousAt.mul inv.continuousAt).continuousWithinAt
      (continuousAt_const.continuousWithinAt (f:=fun _ : ℂ=>(1:ℂ))) eq
    change g z*(g z)⁻¹=1 at limit
    rw [zero,mul_zero] at limit
    exact zero_ne_one limit

theorem GaussZeroPoleData.not_reversed {t a : ℝ} {ht : 0<t} {g : ℂ → ℂ}
    (data : GaussZeroPoleData t a ht g) : ¬GaussZeroPoleData t a ht (fun z=>g (-z)) := by
  intro reverse
  have analytic : AnalyticAt ℂ g (-(a:ℂ)) := by
    have base : AnalyticAt ℂ (fun z=>g (-z)) (-(-(a:ℂ))) := by simpa only [neg_neg] using reverse.positive_analytic
    have h:=base.comp (analyticAt_id.neg : AnalyticAt ℂ (fun z : ℂ=>-z) (-(a:ℂ)))
    simpa only [Function.comp_def,neg_neg] using h
  exact analytic_inverse_simple_zero_not_analytic data.negative_analytic data.negative_zero data.negative_simple analytic

theorem null_gauss_unique_marking_choice {t a : ℝ} (ht : 0<t) (ha : a∈Ioo (0:ℝ) 1)
    {p : ℂ → Fin 3 → ℂ} (hp : TwoAxisNullDifferential (rhombicPeriodPair t ht) p)
    (zeroL : ∀ z∈(rhombicPeriodPair t ht).lattice,p z=0)
    (analytic : ∀ z∉(rhombicPeriodPair t ht).lattice,∀ j,AnalyticAt ℂ (fun w=>p w j) z)
    {K : ℂ} (nonzero : K≠0)
    (height : ∀ z∉(rhombicPeriodPair t ht).lattice,
      p z 2=K*((rhombicPeriodPair t ht).weierstrassP z-(rhombicPeriodPair t ht).weierstrassP a)) :
    ∃! reversed : Bool,GaussZeroPoleData t a ht
      (fun z=>if reversed then nullGauss (p (-z)) else nullGauss (p z)) := by
  obtain ⟨q,choice,data⟩ := exists_oriented_null_gauss_data ht ha hp analytic nonzero height
  have flip : ∀ z,flipNullY (p z)=p (-z) := by
    intro z
    by_cases hz : z∈(rhombicPeriodPair t ht).lattice
    · rw [zeroL z hz,zeroL (-z) ((rhombicPeriodPair t ht).lattice.neg_mem hz)]
      ext j
      fin_cases j <;> simp [flipNullY]
    · exact (hp.neg z hz).symm
  rcases choice with rfl | rfl
  · refine ⟨false,by simpa using data,?_⟩
    intro b hb
    cases b with
    | false => rfl
    | true => exact False.elim (data.not_reversed (by simpa using hb))
  · have reversed : GaussZeroPoleData t a ht (fun z=>nullGauss (p (-z))) := by
      simpa only [flip] using data
    refine ⟨true,by simpa using reversed,?_⟩
    intro b hb
    cases b with
    | true => rfl
    | false =>
      have h : GaussZeroPoleData t a ht (fun z=>nullGauss (p z)):=by simpa using hb
      exact False.elim (h.not_reversed reversed)

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.analytic_inverse_simple_zero_not_analytic
#print axioms TwoAxisHelicoid.GaussZeroPoleData.not_reversed
#print axioms TwoAxisHelicoid.null_gauss_unique_marking_choice
