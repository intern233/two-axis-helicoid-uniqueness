import TwoAxisHelicoid.PolarWeightedArea
import TwoAxisHelicoid.LocalPolarStabilityArea
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.Deriv

/-!
Gauss--Bonnet identities for metric disks in geodesic polar coordinates
(Colding--Minicozzi, Ann. of Math. 160 (2004) 69--92, Lemma 1.1 and
Corollaries 1.5 and 1.7), for a planar metric written in Gauss
coordinates.

The potential `V` is only required to satisfy the radial Jacobi identity
`V * J = 2 * ∂ᵣ² J` off the origin; for the exponential pullback of a
minimal surface this is `V = |A|² = -2K`. No area, curvature, length or
cut-locus hypothesis is assumed beyond that identity.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set MeasureTheory Filter
open scoped ContDiff Topology TwoAxisHelicoid.PlateauOperators

/-- The potential mass of the actual metric disk of radius `R`. -/
def polarDiskPotential (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (V : ℂ → ℝ) (R : ℝ) : ℝ :=
  ∫ z in Metric.ball (0:ℂ) R,V z*metricCartesianAreaDensity b z

theorem signedPolarDensity_parameter_nonneg (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
    {r : ℝ} (nonnegative : 0≤r) (θ : ℝ) :
    0≤signedPolarDensity b (polarParameterCLM (r,θ)) := by
  have realPart : (polarParameterCLM (r,θ)).re=r := by simp
  change 0≤(polarParameterCLM (r,θ)).re*polarAngularFactor b (polarParameterCLM (r,θ))
  rw [realPart]
  exact mul_nonneg nonnegative (Real.sqrt_nonneg _)

theorem polarPotentialIntegral_continuous {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (smoothB : ContDiff ℝ ∞ b) (positive : ∀ z v,v≠0 → 0<b z v v)
    {V : ℂ → ℝ} (continuousV : Continuous V) :
    Continuous (polarPotentialIntegral b V) := by
  unfold polarPotentialIntegral
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have parameter : Continuous (fun p : ℝ × ℝ => polarParameterCLM (p.1,p.2)) :=
    polarParameterCLM.continuous.comp (continuous_fst.prodMk continuous_snd)
  exact (continuousV.comp (polarCartesian_smooth.continuous.comp parameter)).mul
    ((signedPolarDensity_smooth smoothB positive).continuous.comp parameter)

theorem polarPotentialIntegral_nonneg {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    {V : ℂ → ℝ} (nonnegativeV : ∀ z,0≤V z) {r : ℝ} (nonnegative : 0≤r) :
    0≤polarPotentialIntegral b V r := by
  apply intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
  intro θ _
  exact mul_nonneg (nonnegativeV _) (signedPolarDensity_parameter_nonneg b nonnegative θ)

/-- Polar form of the potential mass. -/
theorem polarDiskPotential_eq_integral {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (continuousB : Continuous b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v)
    {V : ℂ → ℝ} (continuousV : Continuous V) {R : ℝ} (nonnegative : 0≤R) :
    polarDiskPotential b V R=∫ r in (0:ℝ)..R,polarPotentialIntegral b V r :=
  weighted_metric_disk_area_polar continuousB symmetric gauss origin continuousV nonnegative

theorem polarDiskPotential_continuousOn {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (smoothB : ContDiff ℝ ∞ b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v)
    {V : ℂ → ℝ} (continuousV : Continuous V) :
    ContinuousOn (polarDiskPotential b V) (Ici 0) := by
  have primitive : Continuous (fun R : ℝ => ∫ r in (0:ℝ)..R,polarPotentialIntegral b V r) :=
    intervalIntegral.continuous_primitive
      (fun a c => (polarPotentialIntegral_continuous smoothB positive continuousV).intervalIntegrable a c) 0
  exact primitive.continuousOn.congr (fun R hR =>
    polarDiskPotential_eq_integral smoothB.continuous symmetric gauss origin continuousV hR)

theorem polarDiskPotential_intervalIntegrable {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (smoothB : ContDiff ℝ ∞ b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v)
    {V : ℂ → ℝ} (continuousV : Continuous V) {a c : ℝ} (ha : 0≤a) (hc : 0≤c) :
    IntervalIntegrable (polarDiskPotential b V) volume a c := by
  apply ContinuousOn.intervalIntegrable
  apply (polarDiskPotential_continuousOn smoothB symmetric positive gauss origin continuousV).mono
  intro x hx
  rw [mem_uIcc] at hx
  change 0≤x
  rcases hx with h | h <;> linarith [h.1]

/-- Colding--Minicozzi (1.4): the radial derivative of the length of a
metric circle is `2π` plus half of the potential mass. -/
theorem polar_length_radial_derivative_gauss_bonnet
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (smoothB : ContDiff ℝ ∞ b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v)
    {V : ℂ → ℝ} (continuousV : Continuous V)
    (jacobi : ∀ z : ℂ,0<z.re → V (polarCartesian z)*signedPolarDensity b z=
      2*radialPartial (radialPartial (signedPolarDensity b)) z)
    {R : ℝ} (nonnegative : 0≤R) :
    polarLength (radialPartial (signedPolarDensity b)) R=
      2*Real.pi+polarDiskPotential b V R/2 := by
  obtain ⟨_,second,continuousSecond,_,initial⟩ := polarLength_second_derivative_data
    (signedPolarDensity_smooth smoothB positive) (signedPolarDensity_axis b)
    (signedPolarDensity_radial_derivative_at_origin smoothB positive origin)
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := R)
    (fun r _ => second r) (continuousSecond.intervalIntegrable 0 R)
  have halves : (∫ r in (0:ℝ)..R,
      polarLength (radialPartial (radialPartial (signedPolarDensity b))) r)=
      (∫ r in (0:ℝ)..R,polarPotentialIntegral b V r)/2 := by
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall (fun r hr => ?_)
    rw [uIoc_of_le nonnegative] at hr
    rw [polarPotentialIntegral_eq_twice_second_length_at_radius r
      (fun z hz => jacobi z (by rw [hz]; exact hr.1))]
    ring
  rw [polarDiskPotential_eq_integral smoothB.continuous symmetric gauss origin continuousV
    nonnegative,← halves,ftc,initial]
  ring

/-- Colding--Minicozzi (1.2): length of a metric circle. -/
theorem polar_length_gauss_bonnet
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (smoothB : ContDiff ℝ ∞ b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v)
    {V : ℂ → ℝ} (continuousV : Continuous V)
    (jacobi : ∀ z : ℂ,0<z.re → V (polarCartesian z)*signedPolarDensity b z=
      2*radialPartial (radialPartial (signedPolarDensity b)) z)
    {R : ℝ} (nonnegative : 0≤R) :
    polarLength (signedPolarDensity b) R=
      2*Real.pi*R+(∫ r in (0:ℝ)..R,polarDiskPotential b V r)/2 := by
  obtain ⟨first,_,_,atZero,_⟩ := polarLength_second_derivative_data
    (signedPolarDensity_smooth smoothB positive) (signedPolarDensity_axis b)
    (signedPolarDensity_radial_derivative_at_origin smoothB positive origin)
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := R)
    (fun r _ => first r)
    ((polarLength_smooth (radialPartial_smooth
      (signedPolarDensity_smooth smoothB positive))).continuous.intervalIntegrable 0 R)
  have congr : (∫ r in (0:ℝ)..R,polarLength (radialPartial (signedPolarDensity b)) r)=
      ∫ r in (0:ℝ)..R,(2*Real.pi+polarDiskPotential b V r/2) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le nonnegative] at hr
    exact polar_length_radial_derivative_gauss_bonnet smoothB symmetric positive gauss origin
      continuousV jacobi hr.1
  have integrable := polarDiskPotential_intervalIntegrable smoothB symmetric positive gauss
    origin continuousV le_rfl nonnegative
  rw [intervalIntegral.integral_add intervalIntegrable_const (integrable.div_const 2),
    intervalIntegral.integral_const,intervalIntegral.integral_div,ftc,atZero] at congr
  simp only [smul_eq_mul,sub_zero] at congr
  linarith

theorem polar_iterated_potential_continuousOn
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (smoothB : ContDiff ℝ ∞ b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v)
    {V : ℂ → ℝ} (continuousV : Continuous V) {R : ℝ} (nonnegative : 0≤R) :
    ContinuousOn (fun τ : ℝ => ∫ ρ in (0:ℝ)..τ,polarDiskPotential b V ρ) (uIcc 0 R) := by
  apply intervalIntegral.continuousOn_primitive_interval
  apply ContinuousOn.integrableOn_compact isCompact_uIcc
  apply (polarDiskPotential_continuousOn smoothB symmetric positive gauss origin continuousV).mono
  intro x hx
  rw [uIcc_of_le nonnegative] at hx
  exact hx.1

/-- Colding--Minicozzi (1.3): area of a metric disk. -/
theorem polar_disk_area_gauss_bonnet
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (smoothB : ContDiff ℝ ∞ b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v)
    {V : ℂ → ℝ} (continuousV : Continuous V)
    (jacobi : ∀ z : ℂ,0<z.re → V (polarCartesian z)*signedPolarDensity b z=
      2*radialPartial (radialPartial (signedPolarDensity b)) z)
    {R : ℝ} (nonnegative : 0≤R) :
    (∫ z in Metric.ball (0:ℂ) R,metricCartesianAreaDensity b z)=
      Real.pi*R^2+(∫ τ in (0:ℝ)..R,∫ ρ in (0:ℝ)..τ,polarDiskPotential b V ρ)/2 := by
  rw [metric_disk_area_eq_integral_polar_length smoothB.continuous symmetric gauss origin
    nonnegative]
  have congr : (∫ τ in (0:ℝ)..R,polarLength (signedPolarDensity b) τ)=
      ∫ τ in (0:ℝ)..R,(2*Real.pi*τ+(∫ ρ in (0:ℝ)..τ,polarDiskPotential b V ρ)/2) := by
    apply intervalIntegral.integral_congr
    intro τ hτ
    rw [uIcc_of_le nonnegative] at hτ
    exact polar_length_gauss_bonnet smoothB symmetric positive gauss origin continuousV
      jacobi hτ.1
  have linear : IntervalIntegrable (fun τ : ℝ => 2*Real.pi*τ) volume 0 R :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 R
  have iterated : IntervalIntegrable
      (fun τ : ℝ => (∫ ρ in (0:ℝ)..τ,polarDiskPotential b V ρ)/2) volume 0 R :=
    ((polar_iterated_potential_continuousOn smoothB symmetric positive gauss origin continuousV
      nonnegative).div_const 2).intervalIntegrable
  rw [congr,intervalIntegral.integral_add linear iterated,intervalIntegral.integral_const_mul,
    integral_id,intervalIntegral.integral_div]
  ring

/-- With a nonnegative potential the potential mass is monotone in the
radius. -/
theorem polarDiskPotential_monotoneOn
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (smoothB : ContDiff ℝ ∞ b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v)
    {V : ℂ → ℝ} (continuousV : Continuous V) (nonnegativeV : ∀ z,0≤V z) :
    MonotoneOn (polarDiskPotential b V) (Ici 0) := by
  intro r hr s hs order
  change 0≤r at hr
  change 0≤s at hs
  have continuousP := polarPotentialIntegral_continuous smoothB positive continuousV
  rw [polarDiskPotential_eq_integral smoothB.continuous symmetric gauss origin continuousV hr,
    polarDiskPotential_eq_integral smoothB.continuous symmetric gauss origin continuousV hs,
    ← intervalIntegral.integral_add_adjacent_intervals (continuousP.intervalIntegrable 0 r)
      (continuousP.intervalIntegrable r s)]
  have extra : 0≤∫ ρ in r..s,polarPotentialIntegral b V ρ :=
    intervalIntegral.integral_nonneg order (fun ρ hρ =>
      polarPotentialIntegral_nonneg nonnegativeV (hr.trans hρ.1))
  linarith

theorem polarDiskPotential_nonneg
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (smoothB : ContDiff ℝ ∞ b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v)
    {V : ℂ → ℝ} (continuousV : Continuous V) (nonnegativeV : ∀ z,0≤V z)
    {R : ℝ} (nonnegative : 0≤R) : 0≤polarDiskPotential b V R := by
  rw [polarDiskPotential_eq_integral smoothB.continuous symmetric gauss origin continuousV
    nonnegative]
  exact intervalIntegral.integral_nonneg nonnegative (fun ρ hρ =>
    polarPotentialIntegral_nonneg nonnegativeV hρ.1)

/-- Colding--Minicozzi Corollary 1.5 in potential form: with
`V = -2K ≥ 0`, the excess area of a metric disk is at most `R²/4`
times its potential mass. -/
theorem polar_disk_area_excess_le
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (smoothB : ContDiff ℝ ∞ b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v)
    {V : ℂ → ℝ} (continuousV : Continuous V) (nonnegativeV : ∀ z,0≤V z)
    (jacobi : ∀ z : ℂ,0<z.re → V (polarCartesian z)*signedPolarDensity b z=
      2*radialPartial (radialPartial (signedPolarDensity b)) z)
    {R : ℝ} (nonnegative : 0≤R) :
    (∫ z in Metric.ball (0:ℂ) R,metricCartesianAreaDensity b z)≤
      Real.pi*R^2+R^2/4*polarDiskPotential b V R := by
  rw [polar_disk_area_gauss_bonnet smoothB symmetric positive gauss origin continuousV jacobi
    nonnegative]
  have monotone := polarDiskPotential_monotoneOn smoothB symmetric positive gauss origin
    continuousV nonnegativeV
  have integrable (τ : ℝ) (hτ : 0≤τ) :=
    polarDiskPotential_intervalIntegrable smoothB symmetric positive gauss origin continuousV
      le_rfl hτ
  have innerBound (τ : ℝ) (hτ : τ∈Icc 0 R) :
      (∫ ρ in (0:ℝ)..τ,polarDiskPotential b V ρ)≤τ*polarDiskPotential b V R := by
    have bound := intervalIntegral.integral_mono_on hτ.1 (integrable τ hτ.1)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => polarDiskPotential b V R) volume 0 τ)
      (fun ρ hρ => monotone (Set.mem_Ici.mpr hρ.1) (Set.mem_Ici.mpr nonnegative) (hρ.2.trans hτ.2))
    simpa only [intervalIntegral.integral_const,smul_eq_mul,sub_zero] using bound
  have left : IntervalIntegrable (fun τ : ℝ => ∫ ρ in (0:ℝ)..τ,polarDiskPotential b V ρ)
      volume 0 R :=
    (polar_iterated_potential_continuousOn smoothB symmetric positive gauss origin continuousV
      nonnegative).intervalIntegrable
  have right : IntervalIntegrable (fun τ : ℝ => τ*polarDiskPotential b V R) volume 0 R :=
    (continuous_id.mul continuous_const).intervalIntegrable 0 R
  have outer := intervalIntegral.integral_mono_on nonnegative left right innerBound
  rw [intervalIntegral.integral_mul_const,integral_id] at outer
  nlinarith

/-- Colding--Minicozzi Corollary 1.7, first inequality: the potential
mass of a smaller disk is controlled by the iterated potential mass. -/
theorem polar_potential_caccioppoli
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (smoothB : ContDiff ℝ ∞ b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v)
    {V : ℂ → ℝ} (continuousV : Continuous V) (nonnegativeV : ∀ z,0≤V z)
    {R t : ℝ} (positiveT : 0≤t) (fits : 2*t≤R) :
    t^2*polarDiskPotential b V (R-2*t)≤
      ∫ τ in (0:ℝ)..R,∫ ρ in (0:ℝ)..τ,polarDiskPotential b V ρ := by
  have nonnegative : 0≤R := by linarith
  have monotone := polarDiskPotential_monotoneOn smoothB symmetric positive gauss origin
    continuousV nonnegativeV
  have nonnegD {ρ : ℝ} (hρ : 0≤ρ) := polarDiskPotential_nonneg smoothB symmetric gauss origin
    continuousV nonnegativeV hρ
  have integrable {a c : ℝ} (ha : 0≤a) (hc : 0≤c) :=
    polarDiskPotential_intervalIntegrable smoothB symmetric positive gauss origin continuousV
      ha hc
  have primitive := polar_iterated_potential_continuousOn smoothB symmetric positive gauss
    origin continuousV nonnegative
  let F := fun τ : ℝ => ∫ ρ in (0:ℝ)..τ,polarDiskPotential b V ρ
  have primitiveOn {a c : ℝ} (ha : 0≤a) (hc : c≤R) (order : a≤c) :
      IntervalIntegrable F volume a c := by
    apply ContinuousOn.intervalIntegrable
    apply primitive.mono
    intro x hx
    rw [uIcc_of_le order] at hx
    rw [uIcc_of_le nonnegative]
    exact ⟨ha.trans hx.1,hx.2.trans hc⟩
  have lowerF (τ : ℝ) (hτ : 0≤τ) : 0≤F τ :=
    intervalIntegral.integral_nonneg hτ (fun ρ hρ => nonnegD hρ.1)
  have tail (τ : ℝ) (hτ : τ∈Icc (R-t) R) : t*polarDiskPotential b V (R-2*t)≤F τ := by
    have start : 0≤R-2*t := by linarith
    have split := intervalIntegral.integral_add_adjacent_intervals
      (integrable le_rfl start) (integrable start (by linarith [hτ.1] : (0:ℝ)≤τ))
    have head : 0≤∫ ρ in (0:ℝ)..(R-2*t),polarDiskPotential b V ρ :=
      intervalIntegral.integral_nonneg start (fun ρ hρ => nonnegD hρ.1)
    have rest := intervalIntegral.integral_mono_on (by linarith [hτ.1] : R-2*t≤τ)
      (intervalIntegrable_const :
        IntervalIntegrable (fun _ : ℝ => polarDiskPotential b V (R-2*t)) volume (R-2*t) τ)
      (integrable start (by linarith [hτ.1]))
      (fun ρ hρ => monotone (Set.mem_Ici.mpr start) (Set.mem_Ici.mpr (start.trans hρ.1)) hρ.1)
    rw [intervalIntegral.integral_const,smul_eq_mul] at rest
    have width : t*polarDiskPotential b V (R-2*t)≤(τ-(R-2*t))*polarDiskPotential b V (R-2*t) :=
      mul_le_mul_of_nonneg_right (by linarith [hτ.1]) (nonnegD start)
    change t*polarDiskPotential b V (R-2*t)≤∫ ρ in (0:ℝ)..τ,polarDiskPotential b V ρ
    linarith
  have splitOuter := intervalIntegral.integral_add_adjacent_intervals
    (primitiveOn le_rfl (by linarith) (by linarith : (0:ℝ)≤R-t))
    (primitiveOn (by linarith) le_rfl (by linarith : R-t≤R))
  have first : 0≤∫ τ in (0:ℝ)..(R-t),F τ :=
    intervalIntegral.integral_nonneg (by linarith) (fun τ hτ => lowerF τ hτ.1)
  have second := intervalIntegral.integral_mono_on (by linarith : R-t≤R)
    (intervalIntegrable_const :
      IntervalIntegrable (fun _ : ℝ => t*polarDiskPotential b V (R-2*t)) volume (R-t) R)
    (primitiveOn (by linarith) le_rfl (by linarith)) tail
  rw [intervalIntegral.integral_const,smul_eq_mul] at second
  change t^2*polarDiskPotential b V (R-2*t)≤∫ τ in (0:ℝ)..R,F τ
  have value : (R-(R-t))*(t*polarDiskPotential b V (R-2*t))=t^2*polarDiskPotential b V (R-2*t) := by
    ring
  linarith

/-- With a nonnegative potential the length of metric circles is a
convex function of the radius. -/
theorem polar_length_convexOn
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (smoothB : ContDiff ℝ ∞ b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v)
    {V : ℂ → ℝ} (continuousV : Continuous V) (nonnegativeV : ∀ z,0≤V z)
    (jacobi : ∀ z : ℂ,0<z.re → V (polarCartesian z)*signedPolarDensity b z=
      2*radialPartial (radialPartial (signedPolarDensity b)) z) :
    ConvexOn ℝ (Ici 0) (polarLength (signedPolarDensity b)) := by
  obtain ⟨first,_,_,_,_⟩ := polarLength_second_derivative_data
    (signedPolarDensity_smooth smoothB positive) (signedPolarDensity_axis b)
    (signedPolarDensity_radial_derivative_at_origin smoothB positive origin)
  have monotone := polarDiskPotential_monotoneOn smoothB symmetric positive gauss origin
    continuousV nonnegativeV
  apply MonotoneOn.convexOn_of_deriv (convex_Ici 0)
  · exact (polarLength_smooth (signedPolarDensity_smooth smoothB positive)).continuous.continuousOn
  · exact fun r _ => (first r).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro r hr s hs order
    change 0<r at hr
    change 0<s at hs
    rw [(first r).deriv,(first s).deriv,
      polar_length_radial_derivative_gauss_bonnet smoothB symmetric positive gauss origin
        continuousV jacobi hr.le,
      polar_length_radial_derivative_gauss_bonnet smoothB symmetric positive gauss origin
        continuousV jacobi hs.le]
    have := monotone (Set.mem_Ici.mpr hr.le) (Set.mem_Ici.mpr hs.le) order
    linarith

/-- Colding--Minicozzi Corollary 1.7, last inequality: the iterated
potential mass, equal to twice the excess area, is bounded by the length
of the boundary circle. -/
theorem polar_iterated_potential_le_length
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (smoothB : ContDiff ℝ ∞ b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v)
    {V : ℂ → ℝ} (continuousV : Continuous V) (nonnegativeV : ∀ z,0≤V z)
    (jacobi : ∀ z : ℂ,0<z.re → V (polarCartesian z)*signedPolarDensity b z=
      2*radialPartial (radialPartial (signedPolarDensity b)) z)
    {R : ℝ} (nonnegative : 0≤R) :
    (∫ τ in (0:ℝ)..R,∫ ρ in (0:ℝ)..τ,polarDiskPotential b V ρ)≤
      R*polarLength (signedPolarDensity b) R-2*Real.pi*R^2 := by
  have area := polar_disk_area_gauss_bonnet smoothB symmetric positive gauss origin continuousV
    jacobi nonnegative
  rw [metric_disk_area_eq_integral_polar_length smoothB.continuous symmetric gauss origin
    nonnegative] at area
  rcases nonnegative.eq_or_lt with zero | positiveR
  · subst zero
    simp
  have convex := polar_length_convexOn smoothB symmetric positive gauss origin continuousV
    nonnegativeV jacobi
  have chord (τ : ℝ) (hτ : τ∈Icc 0 R) :
      polarLength (signedPolarDensity b) τ≤τ/R*polarLength (signedPolarDensity b) R := by
    have hR : R≠0 := positiveR.ne'
    have weightLeft : (0:ℝ)≤1-τ/R := by
      rw [sub_nonneg,div_le_one positiveR]
      exact hτ.2
    have weightRight : (0:ℝ)≤τ/R := div_nonneg hτ.1 nonnegative
    have weightSum : 1-τ/R+τ/R=(1:ℝ) := by ring
    have weights := convex.2 (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr nonnegative) weightLeft weightRight weightSum
    have point : (1-τ/R)•(0:ℝ)+(τ/R)•R=τ := by
      rw [smul_eq_mul,smul_eq_mul]
      field_simp
      ring
    rw [point,smul_eq_mul,smul_eq_mul,polarLength_initial (signedPolarDensity_axis b)] at weights
    linarith
  have left : IntervalIntegrable (polarLength (signedPolarDensity b)) volume 0 R :=
    (polarLength_smooth (signedPolarDensity_smooth smoothB positive)).continuous.intervalIntegrable 0 R
  have right : IntervalIntegrable
      (fun τ : ℝ => τ/R*polarLength (signedPolarDensity b) R) volume 0 R :=
    ((continuous_id.div_const R).mul continuous_const).intervalIntegrable 0 R
  have bound := intervalIntegral.integral_mono_on nonnegative left right chord
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_div,integral_id] at bound
  have half : (R^2-0^2)/2/R*polarLength (signedPolarDensity b) R=
      R*polarLength (signedPolarDensity b) R/2 := by
    field_simp
    ring
  rw [half] at bound
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.polar_length_gauss_bonnet
#print axioms TwoAxisHelicoid.polar_disk_area_gauss_bonnet
#print axioms TwoAxisHelicoid.polar_disk_area_excess_le
#print axioms TwoAxisHelicoid.polar_potential_caccioppoli
#print axioms TwoAxisHelicoid.polar_iterated_potential_le_length
