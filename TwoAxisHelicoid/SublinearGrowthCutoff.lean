import TwoAxisHelicoid.HarmonicPlaneAreaVariation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
Colding–Minicozzi, *The space of embedded minimal surfaces of fixed genus
in a 3-manifold I*, Lemma II.2.1: the logarithmic cutoff on the universal
cover `P` of the punctured plane.

On `P` we use log-polar coordinates `z = log ρ + iθ`. The Dirichlet energy
of a function on a surface is conformally invariant, and the flat metric
of `P` is `ρ² (d(log ρ)² + dθ²)`, so the energy of a function on `P` is
its flat Dirichlet energy in the `z`-plane (`logPolarEnergy`). The cutoff
is a smooth radial logarithmic cutoff in the `z`-plane around
`log R + 0 i`: a smooth monotone profile in `log |z - log R|` whose slope
is at most the reciprocal of the length of its transition interval.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter MeasureTheory Metric Complex
open scoped Topology ContDiff RealInnerProductSpace

/-- The flat Dirichlet energy in log-polar coordinates `z = log ρ + iθ`;
by conformal invariance this is the Dirichlet energy on `P`. -/
def logPolarEnergy (φ : ℂ → ℝ) : ℝ :=
  ∫ z,(fderiv ℝ φ z 1)^2+(fderiv ℝ φ z I)^2

/-! ### The smooth logarithmic profile -/

/-- The plateau bump of the profile: `0` outside `(a,b)`, `1` on
`[a+η, b-η]`. -/
def logCutoffBump (a b η t : ℝ) : ℝ :=
  Real.smoothTransition ((t-a)/η)*Real.smoothTransition ((b-t)/η)

theorem logCutoffBump_contDiff (a b η : ℝ) : ContDiff ℝ ∞ (logCutoffBump a b η) := by
  unfold logCutoffBump
  fun_prop

theorem logCutoffBump_nonneg (a b η t : ℝ) : 0≤logCutoffBump a b η t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem logCutoffBump_le_one (a b η t : ℝ) : logCutoffBump a b η t≤1 := by
  have h1 := Real.smoothTransition.le_one ((t-a)/η)
  have h2 := Real.smoothTransition.le_one ((b-t)/η)
  have h3 := Real.smoothTransition.nonneg ((t-a)/η)
  have h4 := Real.smoothTransition.nonneg ((b-t)/η)
  unfold logCutoffBump
  nlinarith

theorem logCutoffBump_eq_zero_left {a b η t : ℝ} (positive : 0<η) (left : t≤a) :
    logCutoffBump a b η t=0 := by
  unfold logCutoffBump
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) positive.le),zero_mul]

theorem logCutoffBump_eq_zero_right {a b η t : ℝ} (positive : 0<η) (right : b≤t) :
    logCutoffBump a b η t=0 := by
  unfold logCutoffBump
  rw [Real.smoothTransition.zero_of_nonpos (x := (b-t)/η)
    (div_nonpos_of_nonpos_of_nonneg (by linarith) positive.le),mul_zero]

theorem logCutoffBump_eq_one {a b η t : ℝ} (positive : 0<η) (left : a+η≤t) (right : t≤b-η) :
    logCutoffBump a b η t=1 := by
  unfold logCutoffBump
  rw [Real.smoothTransition.one_of_one_le ((one_le_div positive).mpr (by linarith)),
    Real.smoothTransition.one_of_one_le ((one_le_div positive).mpr (by linarith)),mul_one]

/-- The total mass of the plateau bump. -/
def logCutoffMass (a b η : ℝ) : ℝ := ∫ t in a..b,logCutoffBump a b η t

theorem logCutoffMass_ge {a b η : ℝ} (positive : 0<η) (long : a+2*η≤b) :
    b-a-2*η≤logCutoffMass a b η := by
  have continuous := (logCutoffBump_contDiff a b η).continuous
  have integrable (x y : ℝ) : IntervalIntegrable (logCutoffBump a b η) volume x y :=
    continuous.intervalIntegrable x y
  have split₁ := intervalIntegral.integral_add_adjacent_intervals (integrable a (a+η))
    (integrable (a+η) b)
  have split₂ := intervalIntegral.integral_add_adjacent_intervals (integrable (a+η) (b-η))
    (integrable (b-η) b)
  have first : 0≤∫ t in a..a+η,logCutoffBump a b η t :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _ => logCutoffBump_nonneg a b η t)
  have last : 0≤∫ t in b-η..b,logCutoffBump a b η t :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _ => logCutoffBump_nonneg a b η t)
  have middle : (∫ t in a+η..b-η,logCutoffBump a b η t)=b-η-(a+η) := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) (by
      intro t ht
      rw [uIcc_of_le (by linarith)] at ht
      exact logCutoffBump_eq_one positive ht.1 ht.2)]
    simp
  unfold logCutoffMass
  linarith

theorem logCutoffMass_pos {a b η : ℝ} (positive : 0<η) (long : a+2*η<b) :
    0<logCutoffMass a b η := by
  have := logCutoffMass_ge positive long.le
  linarith

/-- The smooth logarithmic profile: `1` before `a`, `0` after `b`, with
slope `-(bump)/(mass)`. -/
def logCutoffProfile (a b η t : ℝ) : ℝ :=
  1-(∫ s in a..t,logCutoffBump a b η s)/logCutoffMass a b η

theorem logCutoffProfile_hasDerivAt (a b η t : ℝ) :
    HasDerivAt (logCutoffProfile a b η) (-(logCutoffBump a b η t/logCutoffMass a b η)) t := by
  have continuous := (logCutoffBump_contDiff a b η).continuous
  have primitive : HasDerivAt (fun u => ∫ s in a..u,logCutoffBump a b η s)
      (logCutoffBump a b η t) t :=
    intervalIntegral.integral_hasDerivAt_right (continuous.intervalIntegrable a t)
      (continuous.stronglyMeasurableAtFilter volume (𝓝 t)) continuous.continuousAt
  unfold logCutoffProfile
  exact (primitive.div_const (logCutoffMass a b η)).const_sub 1

theorem logCutoffProfile_deriv (a b η : ℝ) :
    deriv (logCutoffProfile a b η)=fun t => -(logCutoffBump a b η t/logCutoffMass a b η) := by
  funext t
  exact (logCutoffProfile_hasDerivAt a b η t).deriv

theorem logCutoffProfile_contDiff (a b η : ℝ) : ContDiff ℝ ∞ (logCutoffProfile a b η) := by
  rw [contDiff_infty_iff_deriv,logCutoffProfile_deriv]
  exact ⟨fun t => (logCutoffProfile_hasDerivAt a b η t).differentiableAt,
    ((logCutoffBump_contDiff a b η).div_const _).neg⟩

theorem logCutoffProfile_eq_one {a b η t : ℝ} (positive : 0<η) (left : t≤a) :
    logCutoffProfile a b η t=1 := by
  have zero : (∫ s in a..t,logCutoffBump a b η s)=0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (by
      intro s hs
      rw [uIcc_of_ge left] at hs
      exact logCutoffBump_eq_zero_left positive hs.2)]
    simp
  unfold logCutoffProfile
  rw [zero,zero_div,sub_zero]

theorem logCutoffProfile_eq_zero {a b η t : ℝ} (positive : 0<η) (long : a+2*η<b)
    (right : b≤t) : logCutoffProfile a b η t=0 := by
  have continuous := (logCutoffBump_contDiff a b η).continuous
  have tail : (∫ s in b..t,logCutoffBump a b η s)=0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (by
      intro s hs
      rw [uIcc_of_le right] at hs
      exact logCutoffBump_eq_zero_right positive hs.1)]
    simp
  have split := intervalIntegral.integral_add_adjacent_intervals
    (continuous.intervalIntegrable (μ := volume) a b) (continuous.intervalIntegrable (μ := volume) b t)
  have mass := (logCutoffMass_pos positive long).ne'
  unfold logCutoffProfile
  rw [← split,tail,add_zero]
  change 1-logCutoffMass a b η/logCutoffMass a b η=0
  rw [div_self mass,sub_self]

theorem logCutoffProfile_bounds {a b η : ℝ} (positive : 0<η) (long : a+2*η<b) (t : ℝ) :
    0≤logCutoffProfile a b η t ∧ logCutoffProfile a b η t≤1 := by
  have mass := logCutoffMass_pos positive long
  have antitone : Antitone (logCutoffProfile a b η) := by
    apply antitone_of_deriv_nonpos
      (fun t => (logCutoffProfile_hasDerivAt a b η t).differentiableAt)
    intro t
    rw [logCutoffProfile_deriv]
    exact neg_nonpos.mpr (div_nonneg (logCutoffBump_nonneg a b η t) mass.le)
  constructor
  · have := antitone (le_max_left t b)
    rw [logCutoffProfile_eq_zero positive long (le_max_right t b)] at this
    exact this
  · have := antitone (min_le_left t a)
    rw [logCutoffProfile_eq_one positive (min_le_right t a)] at this
    exact this

/-! ### The radial logarithmic cutoff -/

/-- The smooth radial logarithmic cutoff around `c` in the log-polar
plane. -/
def logPolarCutoff (c : ℂ) (a b η : ℝ) (z : ℂ) : ℝ :=
  logCutoffProfile a b η ((1/2)*Real.log (‖z-c‖^2))

theorem half_log_norm_sq (w : ℂ) : (1/2)*Real.log (‖w‖^2)=Real.log ‖w‖ := by
  rw [Real.log_pow]
  push_cast
  ring

theorem logPolarCutoff_eq_one {c : ℂ} {a b η : ℝ} (positive : 0<η) (nonnegative : 0≤a)
    {z : ℂ} (near : ‖z-c‖≤Real.exp a) : logPolarCutoff c a b η z=1 := by
  apply logCutoffProfile_eq_one positive
  rw [half_log_norm_sq]
  rcases (norm_nonneg (z-c)).eq_or_lt with zero|pos
  · rw [← zero,Real.log_zero]
    exact nonnegative
  · exact (Real.log_le_iff_le_exp pos).mpr near

theorem logPolarCutoff_eq_zero {c : ℂ} {a b η : ℝ} (positive : 0<η) (long : a+2*η<b)
    {z : ℂ} (far : Real.exp b≤‖z-c‖) : logPolarCutoff c a b η z=0 := by
  apply logCutoffProfile_eq_zero positive long
  rw [half_log_norm_sq]
  exact (Real.le_log_iff_exp_le ((Real.exp_pos b).trans_le far)).mpr far

theorem logPolarCutoff_bounds {c : ℂ} {a b η : ℝ} (positive : 0<η) (long : a+2*η<b) (z : ℂ) :
    0≤logPolarCutoff c a b η z ∧ logPolarCutoff c a b η z≤1 :=
  logCutoffProfile_bounds positive long _

theorem logPolarCutoff_hasFDerivAt (c : ℂ) (a b η : ℝ) {z : ℂ} (away : z≠c) :
    HasFDerivAt (logPolarCutoff c a b η)
      ((-(logCutoffBump a b η ((1/2)*Real.log (‖z-c‖^2))/logCutoffMass a b η)) •
        ((1/2:ℝ) • ((‖z-c‖^2)⁻¹ • (2 • (innerSL ℝ (z-c)).comp (ContinuousLinearMap.id ℝ ℂ))))) z := by
  have square : HasFDerivAt (fun w : ℂ => ‖w-c‖^2)
      (2 • (innerSL ℝ (z-c)).comp (ContinuousLinearMap.id ℝ ℂ)) z :=
    ((hasFDerivAt_id z).sub_const c).norm_sq
  have nonzero : ‖z-c‖^2≠0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr away))
  have logarithm := (square.log nonzero).const_mul (1/2:ℝ)
  have profile := logCutoffProfile_hasDerivAt a b η ((1/2)*Real.log (‖z-c‖^2))
  exact profile.comp_hasFDerivAt z logarithm

theorem complex_inner_one (w : ℂ) : ⟪w,(1:ℂ)⟫=w.re := by
  rw [Complex.inner]
  simp

theorem complex_inner_I (w : ℂ) : ⟪w,I⟫=w.im := by
  rw [Complex.inner]
  simp

/-- The Dirichlet integrand of the radial cutoff, as a function of the
distance to the centre. -/
def logPolarCutoffDensity (a b η r : ℝ) : ℝ :=
  (logCutoffBump a b η (Real.log r)/logCutoffMass a b η)^2/r^2

theorem logPolarCutoff_energy_density {c : ℂ} {a b η : ℝ} (positive : 0<η) (nonnegative : 0≤a)
    (z : ℂ) : (fderiv ℝ (logPolarCutoff c a b η) z 1)^2+(fderiv ℝ (logPolarCutoff c a b η) z I)^2=
      logPolarCutoffDensity a b η ‖z-c‖ := by
  by_cases centre : z=c
  · subst centre
    have locally : logPolarCutoff z a b η =ᶠ[𝓝 z] fun _ => 1 := by
      filter_upwards [ball_mem_nhds z (Real.exp_pos a)] with w hw
      exact logPolarCutoff_eq_one positive nonnegative (le_of_lt (by simpa [dist_eq_norm] using hw))
    have zero : fderiv ℝ (logPolarCutoff z a b η) z=0 := by
      rw [locally.fderiv_eq]
      simp
    rw [zero]
    simp [logPolarCutoffDensity]
  · have derivative := (logPolarCutoff_hasFDerivAt c a b η centre).fderiv
    have positiveNorm : 0<‖z-c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr centre)
    rw [derivative]
    simp only [smul_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply,innerSL_apply_apply,smul_eq_mul,nsmul_eq_mul]
    have square : ‖z-c‖^2=(z-c).re^2+(z-c).im^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      ring
    rw [complex_inner_one,complex_inner_I,half_log_norm_sq]
    unfold logPolarCutoffDensity
    have nonzero : (z-c).re^2+(z-c).im^2≠0 := by
      rw [← square]
      positivity
    rw [square]
    field_simp
    ring

/-- The flat energy of the radial logarithmic cutoff is at most `2π` over
the mass of its profile. -/
theorem logPolarCutoff_energy_le {c : ℂ} {a b η : ℝ} (positive : 0<η) (nonnegative : 0≤a)
    (long : a+2*η<b) :
    logPolarEnergy (logPolarCutoff c a b η)≤2*Real.pi/logCutoffMass a b η := by
  have mass := logCutoffMass_pos positive long
  let F := logPolarCutoffDensity a b η
  -- the energy as a radial integral
  have radial : logPolarEnergy (logPolarCutoff c a b η)=
      2*Real.pi*∫ y in Ioi (0:ℝ),y*F y := by
    unfold logPolarEnergy
    simp_rw [logPolarCutoff_energy_density positive nonnegative]
    have translate : (∫ z : ℂ,F ‖z-c‖)=∫ z : ℂ,F ‖z‖ := by
      simpa only [sub_eq_add_neg] using integral_add_right_eq_self (μ := volume)
        (fun z : ℂ => F ‖z‖) (-c)
    rw [translate,integral_fun_norm_addHaar volume F,Complex.finrank_real_complex]
    have ballVolume : (volume : Measure ℂ).real (ball (0:ℂ) 1)=Real.pi := by
      simp [Measure.real,Complex.volume_ball]
    rw [ballVolume]
    simp only [nsmul_eq_mul,smul_eq_mul]
    push_cast
    ring_nf
  -- the comparison function and its integral
  let bump := logCutoffBump a b η
  let Φ : ℝ → ℝ := fun t => ∫ s in a..t,bump s
  have continuousBump : Continuous bump := (logCutoffBump_contDiff a b η).continuous
  have primitive (t : ℝ) : HasDerivAt Φ (bump t) t :=
    intervalIntegral.integral_hasDerivAt_right (continuousBump.intervalIntegrable a t)
      (continuousBump.stronglyMeasurableAtFilter volume (𝓝 t)) continuousBump.continuousAt
  have Φzero {t : ℝ} (left : t≤a) : Φ t=0 := by
    change (∫ s in a..t,bump s)=0
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (by
      intro s hs
      rw [uIcc_of_ge left] at hs
      exact logCutoffBump_eq_zero_left positive hs.2)]
    simp
  have Φmass {t : ℝ} (right : b≤t) : Φ t=logCutoffMass a b η := by
    change (∫ s in a..t,bump s)=_
    have split := intervalIntegral.integral_add_adjacent_intervals
      (continuousBump.intervalIntegrable (μ := volume) a b)
      (continuousBump.intervalIntegrable (μ := volume) b t)
    have tail : (∫ s in b..t,bump s)=0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (by
        intro s hs
        rw [uIcc_of_le right] at hs
        exact logCutoffBump_eq_zero_right positive hs.1)]
      simp
    rw [← split,tail,add_zero]
    rfl
  have integrableBump : IntegrableOn (fun y : ℝ => bump (Real.log y)/y) (Ioi 0) := by
    have onIcc : IntegrableOn (fun y : ℝ => bump (Real.log y)/y) (Icc (Real.exp a) (Real.exp b)) := by
      apply ContinuousOn.integrableOn_Icc
      intro y hy
      have positiveY : 0<y := (Real.exp_pos a).trans_le hy.1
      exact ((continuousBump.continuousAt.comp (Real.continuousAt_log positiveY.ne')).div
        continuousAt_id positiveY.ne').continuousWithinAt
    apply onIcc.of_forall_sdiff_eq_zero measurableSet_Ioi
    intro y hy
    have positiveY : 0<y := hy.1
    change logCutoffBump a b η (Real.log y)/y=0
    rcases le_or_gt y (Real.exp a) with small|large
    · rw [logCutoffBump_eq_zero_left positive ((Real.log_le_iff_le_exp positiveY).mpr small),
        zero_div]
    · have big : Real.exp b<y := by
        by_contra notBig
        exact hy.2 ⟨large.le,not_lt.mp notBig⟩
      rw [logCutoffBump_eq_zero_right positive
        ((Real.le_log_iff_exp_le positiveY).mpr big.le),zero_div]
  have value : (∫ y in Ioi (0:ℝ),bump (Real.log y)/y)=logCutoffMass a b η := by
    have fundamental := integral_Ioi_of_hasDerivAt_of_tendsto (f := fun y => Φ (Real.log y))
      (f' := fun y => bump (Real.log y)/y) (m := logCutoffMass a b η) (a := 0)
      (by
        apply (continuousWithinAt_const :
          ContinuousWithinAt (fun _ : ℝ => (0:ℝ)) (Ici 0) 0).congr_of_eventuallyEq
        · filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Iio_mem_nhds (Real.exp_pos a))] with y hy small
          apply Φzero
          rcases (show (0:ℝ)≤y from hy).eq_or_lt with zero|positiveY
          · rw [← zero,Real.log_zero]
            exact nonnegative
          · exact (Real.log_le_iff_le_exp positiveY).mpr (le_of_lt small)
        · rw [Real.log_zero]
          exact Φzero nonnegative)
      (by
        intro y hy
        have h : HasDerivAt (fun y => Φ (Real.log y)) (bump (Real.log y)*y⁻¹) y :=
          (primitive (Real.log y)).comp y (Real.hasDerivAt_log (ne_of_gt hy))
        rw [div_eq_mul_inv]
        exact h)
      integrableBump
      (by
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop (Real.exp b)] with y hy
        exact (Φmass ((Real.le_log_iff_exp_le ((Real.exp_pos b).trans_le hy)).mpr hy)).symm)
    rw [fundamental]
    change logCutoffMass a b η-Φ (Real.log 0)=_
    rw [Real.log_zero,Φzero nonnegative,sub_zero]
  have compare : (∫ y in Ioi (0:ℝ),y*F y)≤
      ∫ y in Ioi (0:ℝ),bump (Real.log y)/y/(logCutoffMass a b η)^2 := by
    apply integral_mono_of_nonneg
    · apply ae_restrict_of_forall_mem measurableSet_Ioi
      intro y hy
      exact mul_nonneg (le_of_lt hy) (by
        unfold F logPolarCutoffDensity
        positivity)
    · exact integrableBump.div_const _
    · apply ae_restrict_of_forall_mem measurableSet_Ioi
      intro y hy
      have positiveY : 0<y := hy
      have b0 := logCutoffBump_nonneg a b η (Real.log y)
      have b1 := logCutoffBump_le_one a b η (Real.log y)
      change y*((bump (Real.log y)/logCutoffMass a b η)^2/y^2)≤
        bump (Real.log y)/y/(logCutoffMass a b η)^2
      have equality : y*((bump (Real.log y)/logCutoffMass a b η)^2/y^2)=
          bump (Real.log y)^2/y/(logCutoffMass a b η)^2 := by
        field_simp
      rw [equality]
      gcongr
      nlinarith
  rw [radial]
  have upper : (∫ y in Ioi (0:ℝ),bump (Real.log y)/y/(logCutoffMass a b η)^2)=
      1/logCutoffMass a b η := by
    rw [integral_div,value]
    field_simp
  calc 2*Real.pi*∫ y in Ioi (0:ℝ),y*F y≤2*Real.pi*(1/logCutoffMass a b η) := by
        rw [← upper]
        exact mul_le_mul_of_nonneg_left compare (by positivity)
    _=2*Real.pi/logCutoffMass a b η := by ring

/-! ### The numerical threshold of Colding–Minicozzi -/

theorem cm_cutoff_threshold {N : ℝ} (large : 36/(1-Real.exp (-1/3))^2<N) :
    324<N ∧ Real.log N/2≤Real.log (N-1)-Real.log 10-1/4 := by
  have e1 : 2/3≤Real.exp (-1/3) := by
    have := Real.add_one_le_exp (-1/3)
    linarith
  have e2 : Real.exp (-1/3)<1 := by
    calc Real.exp (-1/3)<Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
      _=1 := Real.exp_zero
  have d0 : 0<1-Real.exp (-1/3) := by linarith
  have d1 : (1-Real.exp (-1/3))^2≤1/9 := by nlinarith
  have big : 324≤36/(1-Real.exp (-1/3))^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have N324 : 324<N := lt_of_le_of_lt big large
  refine ⟨N324,?_⟩
  set s := Real.sqrt N with hs_def
  have hs : s^2=N := Real.sq_sqrt (by linarith)
  have s18 : 18≤s := by
    rw [hs_def,show (18:ℝ)=Real.sqrt 324 by
      rw [show (324:ℝ)=18^2 by norm_num,Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt N324.le
  have positiveS : 0<s := by linarith
  have logN : Real.log N=2*Real.log s := by
    rw [← hs,Real.log_pow]
    push_cast
    ring
  have quarter : (1:ℝ)/4≤Real.log (13/10) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have power : Real.exp (1/4)^4=Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have e : Real.exp 1<2.7182818286 := Real.exp_one_lt_d9
    by_contra notLe
    have : (13/10:ℝ)^4<Real.exp (1/4)^4 :=
      pow_lt_pow_left₀ (lt_of_not_ge notLe) (by norm_num) (by norm_num)
    rw [power] at this
    norm_num at this
    linarith
  have key : 13*s≤N-1 := by nlinarith
  have logKey : Real.log (13*s)≤Real.log (N-1) := Real.log_le_log (by positivity) key
  rw [Real.log_mul (by norm_num) positiveS.ne'] at logKey
  have split : Real.log 13=Real.log 10+Real.log (13/10) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [logN]
  linarith

/-! ### Lemma II.2.1 -/

/-- **Colding–Minicozzi I, Lemma II.2.1** (in log-polar coordinates
`z = log ρ + iθ` on `P`, where the energy is the flat Dirichlet energy by
conformal invariance). For `N > 36/(1 - e^{-1/3})²` there is a smooth
compactly supported `0 ≤ φ ≤ 1` with `φ = 1` on `R/e ≤ ρ ≤ eR`, `|θ| ≤ 3π`,
`φ = 0` when `ρ ≤ e^{-N} R`, `ρ ≥ e^N R` or `|θ| ≥ πN`, support inside the
open region `e^{-N} R < ρ < e^N R`, `|θ| < πN`, and energy at most
`4π / log N`. -/
theorem cm_logarithmic_cutoff {N : ℝ} (large : 36/(1-Real.exp (-1/3))^2<N) (R : ℝ) :
    ∃ φ : ℂ → ℝ,ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ z,0≤φ z ∧ φ z≤1) ∧
      (∀ z : ℂ,|z.re-Real.log R|≤1 → |z.im|≤3*Real.pi → φ z=1) ∧
      (∀ z : ℂ,N≤|z.re-Real.log R| ∨ Real.pi*N≤|z.im| → φ z=0) ∧
      tsupport φ⊆{z : ℂ | |z.re-Real.log R|<N ∧ |z.im|<Real.pi*N} ∧
      logPolarEnergy φ≤4*Real.pi/Real.log N := by
  obtain ⟨N324,numeric⟩ := cm_cutoff_threshold large
  let c : ℂ := (Real.log R : ℂ)
  let a := Real.log 10
  let b := Real.log (N-1)
  let η : ℝ := 1/8
  have positiveη : 0<η := by norm_num
  have nonnegativeA : 0≤a := Real.log_nonneg (by norm_num)
  have logN : 0<Real.log N := Real.log_pos (by linarith)
  have long : a+2*η<b := by
    change Real.log 10+2*(1/8)<Real.log (N-1)
    linarith
  have expA : Real.exp a=10 := Real.exp_log (by norm_num)
  have expB : Real.exp b=N-1 := Real.exp_log (by linarith)
  let φ := logPolarCutoff c a b η
  have reNorm (z : ℂ) : |z.re-Real.log R|≤‖z-c‖ := by
    have h := Complex.abs_re_le_norm (z-c)
    simpa [c] using h
  have imNorm (z : ℂ) : |z.im|≤‖z-c‖ := by
    have h := Complex.abs_im_le_norm (z-c)
    simpa [c] using h
  have zeroOutside (z : ℂ) (far : N-1≤‖z-c‖) : φ z=0 := by
    apply logPolarCutoff_eq_zero positiveη long
    rw [expB]
    exact far
  have supportBall : tsupport φ⊆closedBall c (N-1) := by
    apply closure_minimal _ isClosed_closedBall
    intro z hz
    by_contra notIn
    apply hz
    apply zeroOutside
    rw [mem_closedBall,dist_eq_norm] at notIn
    linarith
  have pi1 : 1≤Real.pi := by linarith [Real.pi_gt_three]
  refine ⟨φ,?_,?_,fun z => logPolarCutoff_bounds positiveη long z,?_,?_,?_,?_⟩
  · -- smoothness
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases centre : z=c
    · have locally : φ =ᶠ[𝓝 z] fun _ => 1 := by
        filter_upwards [ball_mem_nhds z (Real.exp_pos a)] with w hw
        apply logPolarCutoff_eq_one positiveη nonnegativeA
        rw [← centre]
        exact le_of_lt (by simpa [dist_eq_norm] using hw)
      exact contDiffAt_const.congr_of_eventuallyEq locally
    · have nonzero : ‖z-c‖^2≠0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr centre))
      have inner : ContDiffAt ℝ ∞ (fun w : ℂ => (1/2)*Real.log (‖w-c‖^2)) z :=
        contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ |>.log nonzero)
      exact (logCutoffProfile_contDiff a b η).contDiffAt.comp z inner
  · -- compact support
    exact (isCompact_closedBall c (N-1)).of_isClosed_subset (isClosed_tsupport φ) supportBall
  · -- plateau
    intro z hre him
    apply logPolarCutoff_eq_one positiveη nonnegativeA
    rw [expA]
    have square : ‖z-c‖^2=(z.re-Real.log R)^2+z.im^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp [c]
      ring
    have pi : Real.pi<3.15 := Real.pi_lt_d2
    have bound : ‖z-c‖^2≤10^2 := by
      rw [square]
      have h1 : (z.re-Real.log R)^2≤1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (z.re-Real.log R)]
      have h2 : z.im^2≤(3*Real.pi)^2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg z.im]
      nlinarith [Real.pi_pos]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).mp bound
  · -- vanishing
    intro z far
    apply zeroOutside
    rcases far with farRe|farIm
    · linarith [reNorm z]
    · have : N≤Real.pi*N := le_mul_of_one_le_left (by linarith) pi1
      linarith [imNorm z]
  · -- support inside the open region
    intro z hz
    have inBall := supportBall hz
    rw [mem_closedBall,dist_eq_norm] at inBall
    refine ⟨by linarith [reNorm z],?_⟩
    have : N<Real.pi*N := by nlinarith [Real.pi_gt_three]
    linarith [imNorm z]
  · -- energy
    have energy := logPolarCutoff_energy_le (c := c) positiveη nonnegativeA long
    have mass := logCutoffMass_ge positiveη long.le
    have massLarge : Real.log N/2≤logCutoffMass a b η := by
      change Real.log N/2≤logCutoffMass (Real.log 10) (Real.log (N-1)) (1/8)
      have : Real.log (N-1)-Real.log 10-2*(1/8)=Real.log (N-1)-Real.log 10-1/4 := by ring
      change Real.log (N-1)-Real.log 10-2*(1/8)≤logCutoffMass (Real.log 10) (Real.log (N-1)) (1/8)
        at mass
      linarith
    have positiveHalf : 0<Real.log N/2 := by linarith
    calc logPolarEnergy φ≤2*Real.pi/logCutoffMass a b η := energy
      _≤2*Real.pi/(Real.log N/2) :=
        div_le_div_of_nonneg_left (by positivity) positiveHalf massLarge
      _=4*Real.pi/Real.log N := by
        field_simp
        ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.logPolarCutoff_energy_le
#print axioms TwoAxisHelicoid.cm_cutoff_threshold
#print axioms TwoAxisHelicoid.cm_logarithmic_cutoff
