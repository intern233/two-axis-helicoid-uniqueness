import TwoAxisHelicoid.PaperQuadraticGaussPoleExclusion

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex

/-- Properness and embeddedness suffice to identify the order of any
actual logarithmic Gauss pole once complex height parametrizes the end.
There is no bound on curvature or on the degree of the pole in the input. -/
theorem proper_embedded_height_exterior_gauss_log_pole_simple
    {U : Set ℂ} (X : ℂ → Fin 3 → ℝ) (G : ℂ → ℂ)
    (exterior : ∀ᶠ z in 𝓝[≠] (0:ℂ), z⁻¹ ∈ U) (inj : InjOn X U)
    (height : ∀ z ∈ U, X z 2=z.re)
    (data : ∀ z ∈ U, DifferentiableAt ℂ G z ∧
      HasFDerivAt X (nullRealDerivative (weierstrassTriple (exp (G z)) 1)) z)
    (escape : Tendsto (fun z : ℂ => ‖X z⁻¹‖) (𝓝[≠] (0:ℂ)) atTop)
    (mer : MeromorphicAt (fun z : ℂ => G z⁻¹) 0)
    (neg : meromorphicOrderAt (fun z : ℂ => G z⁻¹) 0 < 0) :
    meromorphicOrderAt (fun z : ℂ => G z⁻¹) 0 = ((-1:ℤ):WithTop ℤ) := by
  obtain ⟨d,eq⟩ := WithTop.ne_top_iff_exists.mp neg.ne_top
  have negative : d < 0 := WithTop.coe_lt_coe.mp (by simpa only [eq,WithTop.coe_zero] using neg)
  have two := proper_embedded_height_exterior_excludes_quadratic_gauss_log_pole X G exterior inj
    height data escape mer
  have high := embedded_height_exterior_excludes_gauss_log_poles_ge_three X G exterior inj height data mer
  by_cases exactOne : d = -1
  · rw [←eq,exactOne]
  by_cases exactTwo : d = -2
  · exact False.elim (two (exactTwo ▸ eq.symm))
  let n := (-d-3).toNat
  have d3 : d = -(n+3 : ℕ) := by dsimp [n]; omega
  exact False.elim (high n (d3 ▸ eq.symm))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.proper_embedded_height_exterior_gauss_log_pole_simple
