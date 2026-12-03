import TwoAxisHelicoid.PaperVerticalAxisGaussLog
import TwoAxisHelicoid.PaperQuadraticPotential

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Bornology Function
open scoped Topology ComplexConjugate

/-- If a bounded holomorphic Gauss map has reciprocal symmetry under a
regular vertical half-turn, it extends holomorphically through the puncture
with unit modulus. -/
theorem bounded_reflected_gauss_extends_as_unit {g v : ℂ → ℂ}
    (rg : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ g z)
    (bounded : ∃ B : ℝ, ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖g z‖ ≤ B)
    (tv : Tendsto v (𝓝[≠] (0:ℂ)) (𝓝[≠] 0))
    (symm : ∀ᶠ z in 𝓝[≠] (0:ℂ), g (v z) * conj (g (conj z)) = 1) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ G =ᶠ[𝓝[≠] (0:ℂ)] g ∧ G 0 * conj (G 0) = 1 := by
  obtain ⟨B,hB⟩ := bounded
  have bd : IsBoundedUnder (· ≤ ·) (𝓝[≠] (0:ℂ)) (fun z => ‖g z - g 0‖) := by
    use B + ‖g 0‖
    change ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖g z - g 0‖ ≤ B + ‖g 0‖
    filter_upwards [hB] with z h using (norm_sub_le _ _).trans (add_le_add h le_rfl)
  let G := update g 0 (limUnder (𝓝[≠] (0:ℂ)) g)
  have e : G =ᶠ[𝓝[≠] (0:ℂ)] g := by
    filter_upwards [self_mem_nhdsWithin] with z hz using update_of_ne (show z≠0 from hz) _ _
  have cont : ContinuousAt G 0 := continuousAt_update_same.mpr
    (tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under rg bd)
  have aG : AnalyticAt ℂ G 0 := by
    apply analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ cont
    filter_upwards [rg,punctured_germ_eventually_local e] with z d eq using d.congr_of_eventuallyEq eq
  have t : Tendsto g (𝓝[≠] (0:ℂ)) (𝓝 (G 0)) := (cont.tendsto.mono_left nhdsWithin_le_nhds).congr' e
  have p := (t.comp tv).mul (Complex.continuous_conj.continuousAt.tendsto.comp (t.comp conjugation_tendsto_punctured_origin))
  exact ⟨G,aG,e,tendsto_nhds_unique_of_eventuallyEq p tendsto_const_nhds symm⟩

/-- For an analytic unit at the puncture the horizontal projection normal to the
limiting tangent plane cancels the double-pole coefficient in the null form. -/
theorem horizontal_projection_vanishes_for_unit_gauss {G : ℂ → ℂ}
    (aG : AnalyticAt ℂ G 0) (unit : G 0 * conj (G 0) = 1) :
    let q := fun z : ℂ => (G 0 / G z - conj (G 0) * G z)/2
    AnalyticAt ℂ q 0 ∧ q 0 = 0 ∧
    ∀ (p : Fin 3 → ℂ) (z : ℂ), ComplexNull p → p 2 ≠ 0 → nullGauss p=G z →
      (G 0).re * p 0 + (G 0).im * p 1 = q z * p 2 := by
  have n : G 0 ≠ 0 := fun h => by simp [h] at unit
  refine ⟨((analyticAt_const.div aG n).sub (analyticAt_const.mul aG)).div analyticAt_const (by norm_num),?_,?_⟩
  · simp [n,mul_comm (conj (G 0)),unit]
  · intro p z hp hn eq
    obtain ⟨x,y⟩ := null_gauss_reconstruct hp hn
    rw [← x,← y,eq]
    have pair : ((G 0).re : ℂ) + ((G 0).im : ℂ)*I = G 0 := Complex.re_add_im _
    have other : ((G 0).re : ℂ) - ((G 0).im : ℂ)*I = conj (G 0) := by
      apply Complex.ext <;> simp [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
    calc
      _ = ((((G 0).re:ℂ)+((G 0).im:ℂ)*I) / G z -
           (((G 0).re:ℂ)-((G 0).im:ℂ)*I)*G z) / 2 * p 2 := by
        simp only [div_eq_mul_inv]
        ring
      _ = _ := by rw [pair,other]

end TwoAxisHelicoid.Paper
