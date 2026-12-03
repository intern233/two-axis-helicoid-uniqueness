import TwoAxisHelicoid.HalfPlaneCrosscutEnergy
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter MeasureTheory Metric Complex Bornology
open scoped Topology Interval

/-- The change-of-variables formula bounds the real Dirichlet energy for a
bounded injective image when the two real singular values have bounded ratio. -/
theorem bounded_injective_real_energy {U : Set ℂ} (ms : MeasurableSet U) {f : ℂ → ℂ}
    (df : ∀ z ∈ U, DifferentiableAt ℝ f z) (inj : InjOn f U) (bounded : IsBounded (f '' U))
    {K : ℝ} (distort : ∀ z ∈ U, ‖fderiv ℝ f z‖ ^ 2 ≤ K * |(fderiv ℝ f z).det|) :
    IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) U := by
  have area := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume ms
    (fun z hz => (df z hz).hasFDerivAt.hasFDerivWithinAt) inj (fun _ : ℂ => (1:ℝ))).mp
    (integrableOn_const bounded.measure_lt_top.ne)
  have jac : IntegrableOn (fun z => |(fderiv ℝ f z).det|) U := by simpa using area
  apply (jac.const_mul K).mono' (by fun_prop) 
  filter_upwards [ae_restrict_mem (μ:=volume) ms] with z hz
  change |‖fderiv ℝ f z‖ ^ 2| ≤ _
  rw [abs_of_nonneg (sq_nonneg (‖fderiv ℝ f z‖))]
  exact distort z hz

/-- Finite mass on a ray gives arbitrarily far radii of small logarithmic density. -/
theorem large_radius_times_integrable {E : ℝ → ℝ} (integ : Integrable E)
    {P : ℝ → Prop} (good : ∀ᵐ r ∂volume, P r) {R η : ℝ} (ep : 0 < η) :
    ∃ r : ℝ, R < r ∧ 0 < r ∧ P r ∧ r * E r < η := by
  let c := max R 1
  have cp : 0 < c := zero_lt_one.trans_le (le_max_right _ _)
  by_contra no
  have fail (r : ℝ) (hr : r ∈ Ioi c) (pr : P r) : η ≤ r * E r :=
    le_of_not_gt (fun h => no ⟨r,(le_max_left R 1).trans_lt hr,cp.trans hr,pr,h⟩)
  have inv : IntegrableOn (fun r : ℝ => r⁻¹) (Ioi c) := by
    refine (integ.integrableOn.div_const η).mono' measurable_inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae good,ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r pr hr
    have rp := cp.trans hr
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp)]
    apply (le_div_iff₀ ep).mpr
    calc r⁻¹*η = η/r := by ring
         _ ≤ E r := (div_le_iff₀ rp).mpr ((fail r hr pr).trans_eq (mul_comm _ _))
  exact not_integrableOn_Ioi_inv inv

/-- Fubini selects arbitrarily distant rectangular crosscuts with small combined
trace energy. The density may vanish off the part of the half-plane under study. -/
theorem far_small_energy_slices {D : ℂ → ℝ} (energy : Integrable D) {R η : ℝ} (ep : 0 < η) :
    let J := fun x y : ℝ => D ⟨x, y⟩
    ∃ r : ℝ, R < r ∧ 0 < r ∧ Integrable (J r) ∧
      Integrable (fun x => J x r) ∧ Integrable (fun x => J x (-r)) ∧
      r * ((∫ y, J r y) + (∫ x, J x r) + (∫ x, J x (-r))) < η := by
  intro J
  have product : Integrable (fun p : ℝ×ℝ => J p.1 p.2) ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_of_integrable energy
  let H := fun r : ℝ => ∫ x, J x r
  let V := fun r : ℝ => ∫ y, J r y
  have hi : Integrable H := product.integral_prod_right
  have vi : Integrable V := product.integral_prod_left
  have mp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have negGood := mp.quasiMeasurePreserving.tendsto_ae.eventually product.prod_left_ae
  have good : ∀ᵐ r ∂volume, Integrable (J r) ∧ Integrable (fun x => J x r) ∧ Integrable (fun x => J x (-r)) := by
    filter_upwards [product.prod_right_ae,product.prod_left_ae,negGood] with r v a b using ⟨v,a,b⟩
  obtain ⟨r,hr,rp,ok,small⟩ := large_radius_times_integrable (R:=R)
    ((vi.add hi).add (mp.integrable_comp_of_integrable hi)) good ep
  exact ⟨r,hr,rp,ok.1,ok.2.1,ok.2.2,small⟩

end TwoAxisHelicoid.Paper
