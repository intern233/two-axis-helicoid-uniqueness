import TwoAxisHelicoid.RadialStabilityAreaBound

set_option autoImplicit false
namespace TwoAxisHelicoid
open Set MeasureTheory

/-- Exact integration by parts for the squared radial cutoff. Its outer
edge is C1, so only the center must be regularized geometrically. -/
theorem radial_squared_cutoff_identity
    {L L₁ L₂ : ℝ → ℝ} {R : ℝ} (positive : 0<R)
    (first : ∀ r, HasDerivAt L (L₁ r) r)
    (second : ∀ r, HasDerivAt L₁ (L₂ r) r)
    (continuousSecond : Continuous L₂) :
    (∫ r in (0:ℝ)..R, (4/R^2)*(1-r/R)^2*L r-2*(1-r/R)^4*L₂ r)=
      2*L₁ 0+8*L 0/R-(20/R^2)*(∫ r in (0:ℝ)..R,(1-r/R)^2*L r) := by
  have nonzero : R≠0 := positive.ne'
  have continuousL : Continuous L := continuous_iff_continuousAt.mpr
    (fun r => (first r).continuousAt)
  let F := fun r : ℝ => -2*(1-r/R)^4*L₁ r-(8/R)*(1-r/R)^3*L r
  have derivative (r : ℝ) :
      HasDerivAt F ((24/R^2)*(1-r/R)^2*L r-2*(1-r/R)^4*L₂ r) r := by
    have linear : HasDerivAt (fun t : ℝ => 1-t/R) (-1/R) r := by
      simpa only [Pi.sub_apply,id_eq,zero_sub,neg_div] using!
        (hasDerivAt_const r 1).sub ((hasDerivAt_id r).div_const R)
    convert (((linear.pow 4).const_mul (-2)).mul (second r)).sub
      (((linear.pow 3).const_mul (8/R)).mul (first r)) using 1
    simp only [Pi.pow_apply]
    ring
  have continuousIntegrand : Continuous
      (fun r => (24/R^2)*(1-r/R)^2*L r-2*(1-r/R)^4*L₂ r) := by fun_prop
  have integralF := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := R) (fun r _ => derivative r) (continuousIntegrand.intervalIntegrable 0 R)
  have endpoint : F R-F 0=2*L₁ 0+8*L 0/R := by
    simp only [F,div_self nonzero,sub_self,zero_pow (by decide : 4≠0),
      zero_pow (by decide : 3≠0),mul_zero,zero_mul,sub_zero,zero_div,one_pow,mul_one]
    ring
  rw [endpoint] at integralF
  have weighted : Continuous (fun r : ℝ => (20/R^2)*((1-r/R)^2*L r)) := by fun_prop
  calc
    _ = ∫ r in (0:ℝ)..R, ((24/R^2)*(1-r/R)^2*L r-2*(1-r/R)^4*L₂ r)-
        (20/R^2)*((1-r/R)^2*L r) := by
      apply intervalIntegral.integral_congr
      intro r _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub (continuousIntegrand.intervalIntegrable 0 R)
        (weighted.intervalIntegrable 0 R),intervalIntegral.integral_const_mul,integralF]

theorem radial_squared_cutoff_weighted_area_bound
    {L L₁ L₂ : ℝ → ℝ} {R : ℝ} (positive : 0<R)
    (first : ∀ r, HasDerivAt L (L₁ r) r)
    (second : ∀ r, HasDerivAt L₁ (L₂ r) r)
    (continuousSecond : Continuous L₂)
    (atOrigin : L 0=0) (initialLength : L₁ 0=2*Real.pi)
    (stable : 0≤∫ r in (0:ℝ)..R, (4/R^2)*(1-r/R)^2*L r-2*(1-r/R)^4*L₂ r) :
    (∫ r in (0:ℝ)..R,(1-r/R)^2*L r)≤(Real.pi/5)*R^2 := by
  rw [radial_squared_cutoff_identity positive first second continuousSecond,
    atOrigin,initialLength,mul_zero,zero_div,add_zero] at stable
  have factor : 0<20/R^2 := by positivity
  have bound := (le_div_iff₀ factor).mpr
    (show (∫ r in (0:ℝ)..R,(1-r/R)^2*L r)*(20/R^2)≤4*Real.pi by linarith)
  convert bound using 1
  field_simp
  ring

/-- A bound using the squared C1 outer cutoff is already sufficient
for quadratic growth of the unweighted intrinsic disk area. -/
theorem radial_squared_cutoff_area_bound
    {L L₁ L₂ : ℝ → ℝ} {R : ℝ} (positive : 0<R)
    (first : ∀ r, HasDerivAt L (L₁ r) r)
    (second : ∀ r, HasDerivAt L₁ (L₂ r) r)
    (continuousSecond : Continuous L₂)
    (atOrigin : L 0=0) (initialLength : L₁ 0=2*Real.pi)
    (nonnegativeL : ∀ r,0≤r → 0≤L r)
    (stable : 0≤∫ r in (0:ℝ)..(2*R), (4/(2*R)^2)*(1-r/(2*R))^2*L r-
      2*(1-r/(2*R))^4*L₂ r) :
    (∫ r in (0:ℝ)..R,L r)≤(16*Real.pi/5)*R^2 := by
  have continuousL : Continuous L := continuous_iff_continuousAt.mpr
    (fun r => (first r).continuousAt)
  let w := fun r : ℝ => (1-r/(2*R))^2*L r
  have continuousW : Continuous w := by dsimp [w]; fun_prop
  have comparison : (∫ r in (0:ℝ)..R,L r)≤4*(∫ r in (0:ℝ)..R,w r) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on positive.le
      (continuousL.intervalIntegrable _ _) ((continuousW.const_mul 4).intervalIntegrable _ _)
    intro r hr
    have ratio : r/(2*R)≤(1:ℝ)/2 := (div_le_iff₀ (by positivity : 0<2*R)).mpr (by linarith [hr.2])
    have squareBound : 1≤4*(1-r/(2*R))^2 := by nlinarith
    have weighted := mul_le_mul_of_nonneg_right squareBound (nonnegativeL r hr.1)
    simpa only [one_mul,mul_assoc,w] using weighted
  have nonnegativeW : 0≤ᵐ[volume.restrict (Ioc (0:ℝ) (2*R))] w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact mul_nonneg (sq_nonneg _) (nonnegativeL r hr.1.le)
  have monotoneIntegral := intervalIntegral.integral_mono_interval
    (le_refl (0:ℝ)) positive.le (by linarith : R≤2*R)
    nonnegativeW (continuousW.intervalIntegrable 0 (2*R))
  have weighted := radial_squared_cutoff_weighted_area_bound (by positivity : 0<2*R)
    first second continuousSecond atOrigin initialLength stable
  have total : (∫ r in (0:ℝ)..R,L r)≤4*((Real.pi/5)*(2*R)^2) :=
    comparison.trans (mul_le_mul_of_nonneg_left (monotoneIntegral.trans weighted) (by norm_num))
  nlinarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.radial_squared_cutoff_weighted_area_bound
