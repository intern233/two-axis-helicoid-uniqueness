import TwoAxisHelicoid.PaperSpinDbarRegularizedCauchy
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology MeasureTheory Metric
open scoped Topology

private theorem spinCauchy_radial_mass (eps : ℝ) (pos : 0<eps) :
    let q := fun r : ℝ=>r*(eps/(r^2+eps)^2)
    IntegrableOn q (Ioi 0) ∧ (∫ r in Ioi (0:ℝ),q r) = 1/2 := by
  intro q
  let F (r : ℝ) := (-eps/2)/(r^2+eps)
  have derivative (r : ℝ) : HasDerivAt F (q r) r := by
    have nz : r^2+eps ≠ 0 := by positivity
    have h := (hasDerivAt_const r (-eps/2)).div (((hasDerivAt_id r).pow 2).add_const eps) nz
    convert h using 1
    · rfl
    · dsimp [q]
      field_simp
      ring
  have grows : Tendsto (fun r : ℝ=>r^2+eps) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2:ℕ)≠0)).atTop_add tendsto_const_nhds
  have lim : Tendsto F atTop (𝓝 0) := grows.const_div_atTop (-eps/2)
  have positive (r : ℝ) (hr : r∈Ioi 0) : 0 ≤ q r := by
    change 0<r at hr
    dsimp [q]
    positivity
  have integr := integrableOn_Ioi_deriv_of_nonneg' (fun r _=>derivative r) positive lim
  have total := integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _=>derivative r) positive lim
  refine ⟨integr,total.trans ?_⟩
  dsimp [F]
  field_simp
  ring

/-- The smooth planar Cauchy density has exactly mass π for every positive
regularization parameter, with Lebesgue measure of the original complex chart. -/
theorem spinCauchyDensity_mass (eps : ℝ) (pos : 0<eps) :
    Integrable (spinCauchyDensity eps) ∧ (∫ z, spinCauchyDensity eps z) = Real.pi := by
  let f (r : ℝ) := eps/(r^2+eps)^2
  obtain ⟨int,eq⟩ := spinCauchy_radial_mass eps pos
  have dim : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have ball : (volume : Measure ℂ).real (Metric.ball 0 1) = Real.pi := by
    simp [Measure.real]
  constructor
  · apply (integrable_fun_norm_addHaar (volume : Measure ℂ) (f:=f)).2
    simpa only [dim,show 2-1=1 by decide,pow_one,smul_eq_mul] using int
  · change (∫ z : ℂ,f ‖z‖) = _
    rw [integral_fun_norm_addHaar,dim,ball]
    simp only [show 2-1=1 by decide,pow_one,smul_eq_mul]
    rw [show (∫ r in Ioi (0:ℝ),r*f r) = 1/2 from eq]
    ring

theorem spinCauchyDensity_dilate (r : ℝ) (pos : 0<r) (z : ℂ) :
    spinCauchyDensity (r^2) (r • z) = (r^2)⁻¹ * spinCauchyDensity 1 z := by
  simp only [spinCauchyDensity,norm_smul,Real.norm_eq_abs,abs_of_pos pos,mul_pow]
  have nz : r ≠ 0 := ne_of_gt pos
  have den : ‖z‖^2+1 ≠ 0 := by positivity
  have fac : r^2*‖z‖^2+r^2 = r^2*(‖z‖^2+1) := by ring
  rw [fac]
  field_simp

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCauchyDensity_mass
#print axioms TwoAxisHelicoid.Paper.spinCauchyDensity_dilate
