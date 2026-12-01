import TwoAxisHelicoid.PolarDiagonalCurvature
import TwoAxisHelicoid.CoefficientCurvatureGerm
import TwoAxisHelicoid.GaussianCurvatureCoordinates
import TwoAxisHelicoid.AlmostFlatSubsectorScaleHalfStable
import TwoAxisHelicoid.DiskCutLocusFreeLocal
import TwoAxisHelicoid.TubeTransition
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Conformal.OfContDiff
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Completeness.PositiveDomain
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# Conformal `K ≤ 0` Completion of an Incomplete Disk (`CM1ConformalCompletion`)

Given any smooth conformal metric `g = λ(z)² |dz|²` with `K_g ≤ 0` on `ball (0 : ℂ) 1` and
any radii `0 < r_a < r_b < 1`, constructs an explicit smooth complete conformal metric `g̃` on
`D_b := ball (0 : ℂ) r_b` such that:

1. `g̃` agrees identically with `g` on `ball (0 : ℂ) r_a`;
2. `K_{g̃} ≤ 0` everywhere on `D_b` (computed via `coefficientSectional_mul_sqrt_eq_fderiv_sub`
   on the subharmonic radial weight `F(z) = expNegInvGlue ((‖z‖² - r_a²) / 2) / (r_b² - ‖z‖²)`);
3. every closed `g̃`-ball `{x : D_b | riemannianEDistOf g̃ p x ≤ ENNReal.ofReal R}` is compact;
4. `framedExpMap g̃ p : ℂ → D_b` is globally defined and globally injective for every `p : D_b`
   (by `disk_cut_locus_free_local_global_disk`).
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric Topology Real
open scoped Manifold ContDiff Topology ENNReal NNReal TwoAxisHelicoid.PlateauOperators RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ## 1. Conformal bilinear field `e^{2 u(z)} (dx² + dy²)` and Gaussian curvature `-e^{-2u} Δu` -/

/-- The smooth conformal bilinear coefficient field `e^{2 u(z)} (dx² + dy²)` on `ℂ`. -/
def cm1ConformalBilinear (u : ℂ → ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  Real.exp (2 * u z) •
    (Complex.reCLM.smulRight Complex.reCLM + Complex.imCLM.smulRight Complex.imCLM)

theorem cm1ConformalBilinear_apply (u : ℂ → ℝ) (z v w : ℂ) :
    cm1ConformalBilinear u z v w = Real.exp (2 * u z) * (v.re * w.re + v.im * w.im) := by
  simp only [cm1ConformalBilinear, _root_.smul_apply, _root_.add_apply,
    ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]

theorem cm1ConformalBilinear_smooth {u : ℂ → ℝ} {n : WithTop ℕ∞}
    (hu : ContDiff ℝ n u) : ContDiff ℝ n (cm1ConformalBilinear u) := by
  let _ : NormedAddCommGroup (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let _ : NormedAddCommGroup (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  exact ((contDiff_const.mul hu).exp).smul contDiff_const

theorem cm1ConformalBilinear_symmetric (u : ℂ → ℝ) (z v w : ℂ) :
    cm1ConformalBilinear u z v w = cm1ConformalBilinear u z w v := by
  rw [cm1ConformalBilinear_apply, cm1ConformalBilinear_apply]; ring

theorem cm1ConformalBilinear_positive (u : ℂ → ℝ) (z v : ℂ) (hv : v ≠ 0) :
    0 < cm1ConformalBilinear u z v v := by
  rw [cm1ConformalBilinear_apply]
  refine mul_pos (Real.exp_pos _) ?_
  have hsq : v.re * v.re + v.im * v.im = ‖v‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [hsq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hv)

@[simp] theorem cm1ConformalBilinear_one (u : ℂ → ℝ) (z : ℂ) :
    cm1ConformalBilinear u z 1 1 = Real.exp (2 * u z) := by
  simp [cm1ConformalBilinear_apply]

@[simp] theorem cm1ConformalBilinear_cross (u : ℂ → ℝ) (z : ℂ) :
    cm1ConformalBilinear u z 1 I = 0 := by
  simp [cm1ConformalBilinear_apply]

@[simp] theorem cm1ConformalBilinear_I (u : ℂ → ℝ) (z : ℂ) :
    cm1ConformalBilinear u z I I = Real.exp (2 * u z) := by
  simp [cm1ConformalBilinear_apply]

private lemma cm1_exp_two_fderiv {u : ℂ → ℝ} (hu : Differentiable ℝ u) (z v : ℂ) :
    fderiv ℝ (fun w => Real.exp (2 * u w)) z v = 2 * Real.exp (2 * u z) * fderiv ℝ u z v := by
  have h1 : HasFDerivAt (fun w => 2 * u w) ((2 : ℝ) • fderiv ℝ u z) z :=
    (hu z).hasFDerivAt.const_mul 2
  have h2 : HasFDerivAt (fun w => Real.exp (2 * u w))
      (Real.exp (2 * u z) • ((2 : ℝ) • fderiv ℝ u z)) z :=
    h1.exp
  rw [h2.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul]
  ring

theorem cm1_conformal_connection_P {u : ℂ → ℝ} (hu : Differentiable ℝ u) :
    surfaceConnectionP (cm1ConformalBilinear u) 1 I = fun z => -(fderiv ℝ u z I) := by
  funext z
  have hexp : 0 < Real.exp (2 * u z) := Real.exp_pos _
  have h0 : fderiv ℝ (fun _ : ℂ => (0 : ℝ)) z 1 = 0 := by rw [fderiv_const_apply]; rfl
  simp only [surfaceConnectionP, cm1ConformalBilinear_one, cm1ConformalBilinear_cross,
    cm1ConformalBilinear_I, surfaceGramDet, h0, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0),
    sub_zero, zero_sub,
    show Real.exp (2 * u z) * Real.exp (2 * u z) = Real.exp (2 * u z) ^ 2 by ring,
    Real.sqrt_sq hexp.le, cm1_exp_two_fderiv hu]
  field_simp [hexp.ne']

theorem cm1_conformal_connection_Q {u : ℂ → ℝ} (hu : Differentiable ℝ u) :
    surfaceConnectionQ (cm1ConformalBilinear u) 1 I = fun z => fderiv ℝ u z 1 := by
  funext z
  have hexp : 0 < Real.exp (2 * u z) := Real.exp_pos _
  simp only [surfaceConnectionQ, cm1ConformalBilinear_one, cm1ConformalBilinear_cross,
    cm1ConformalBilinear_I, surfaceGramDet, zero_mul, zero_pow (by decide : 2 ≠ 0), sub_zero,
    show Real.exp (2 * u z) * Real.exp (2 * u z) = Real.exp (2 * u z) ^ 2 by ring,
    Real.sqrt_sq hexp.le, cm1_exp_two_fderiv hu]
  field_simp [hexp.ne']

/-- Exact conformal Gaussian curvature formula: for `g = e^{2 u} (dx² + dy²)`,
`K * e^{2 u} = -(u_{11} + u_{II})`. -/
theorem cm1_conformal_bilinear_curvature {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) (z : ℂ) :
    coefficientSectional (cm1ConformalBilinear u) z 1 I * Real.exp (2 * u z) =
      -(fderiv ℝ (fun w => fderiv ℝ u w 1) z 1 + fderiv ℝ (fun w => fderiv ℝ u w I) z I) := by
  have independent : LinearIndependent ℝ ![(1 : ℂ), I] := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    have re := congrArg Complex.re h
    have im := congrArg Complex.im h
    simpa using And.intro re im
  have hdiff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hid := coefficientSectional_mul_sqrt_eq_fderiv_sub
    Complex.finrank_real_complex (cm1ConformalBilinear_smooth hu)
    (cm1ConformalBilinear_symmetric u) (cm1ConformalBilinear_positive u) independent z
  rw [cm1_conformal_connection_P hdiff, cm1_conformal_connection_Q hdiff] at hid
  have hsqrt : Real.sqrt (surfaceGramDet (cm1ConformalBilinear u) 1 I z) = Real.exp (2 * u z) := by
    simp only [surfaceGramDet, cm1ConformalBilinear_one, cm1ConformalBilinear_I,
      cm1ConformalBilinear_cross, zero_pow (by decide : 2 ≠ 0), sub_zero,
      show Real.exp (2 * u z) * Real.exp (2 * u z) = Real.exp (2 * u z) ^ 2 by ring]
    exact Real.sqrt_sq (Real.exp_pos _).le
  rw [hsqrt] at hid
  have hneg : fderiv ℝ (fun w => -(fderiv ℝ u w I)) z I =
      -(fderiv ℝ (fun w => fderiv ℝ u w I) z I) := by
    rw [fderiv_fun_neg]; rfl
  rw [hneg] at hid
  linarith only [hid]

/-! ## 2. Explicit radial subharmonic completeness weight `f(‖z‖²)` on `ball (0 : ℂ) r_b` -/

/-- Explicit smooth radial completeness factor `f(s) = expNegInvGlue ((s - a) / 2) / (b - s)`
on `(-∞, b)` for `0 < a < b < 1`. -/
def cm1RadialFactor (a b s : ℝ) : ℝ :=
  expNegInvGlue ((s - a) / 2) / (b - s)

theorem cm1RadialFactor_zero_of_le {a b s : ℝ} (hs : s ≤ a) :
    cm1RadialFactor a b s = 0 := by
  unfold cm1RadialFactor
  have hle : (s - a) / 2 ≤ 0 := by linarith only [hs]
  rw [expNegInvGlue.zero_of_nonpos hle, zero_div]

theorem cm1RadialFactor_nonneg {a b s : ℝ} (hs : s < b) :
    0 ≤ cm1RadialFactor a b s := by
  unfold cm1RadialFactor
  exact div_nonneg (expNegInvGlue.nonneg _) (sub_pos.mpr hs).le

theorem cm1RadialFactor_contDiffOn (a b : ℝ) :
    ContDiffOn ℝ ∞ (cm1RadialFactor a b) (Iio b) := by
  unfold cm1RadialFactor
  have hnum : ContDiff ℝ ∞ (fun s : ℝ => expNegInvGlue ((s - a) / 2)) :=
    expNegInvGlue.contDiff.comp ((contDiff_id.sub contDiff_const).div_const 2)
  have hden : ContDiffOn ℝ ∞ (fun s : ℝ => b - s) (Iio b) :=
    (contDiff_const.sub contDiff_id).contDiffOn
  exact hnum.contDiffOn.div hden (fun s hs => sub_ne_zero.mpr (ne_of_gt hs))

private lemma cm1_contDiffAt_deriv_infty {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (deriv f) x := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (m := ∞) (by simp)
  have heq : deriv f = fun y => fderiv ℝ f y 1 := by
    funext y; unfold deriv; rfl
  rw [heq]
  exact h1.clm_apply contDiffAt_const

theorem cm1RadialFactor_deriv_nonneg {a b : ℝ} (hab : a < b) {s : ℝ} (hs : s < b) :
    0 ≤ deriv (cm1RadialFactor a b) s := by
  have hsm := cm1RadialFactor_contDiffOn a b
  by_cases hsa : s < a
  · have hev : cm1RadialFactor a b =ᶠ[𝓝 s] (fun _ => (0 : ℝ)) := by
      filter_upwards [isOpen_Iio.mem_nhds hsa] with t ht
      exact cm1RadialFactor_zero_of_le ht.le
    rw [hev.deriv_eq, deriv_const]
  · rcases eq_or_lt_of_le (not_lt.mp hsa) with rfl | hgt
    · have hcont : ContinuousAt (deriv (cm1RadialFactor a b)) a :=
        (cm1_contDiffAt_deriv_infty (hsm.contDiffAt (isOpen_Iio.mem_nhds hab))).continuousAt
      have hev : ∀ᶠ t in 𝓝[<] a, deriv (cm1RadialFactor a b) t = 0 := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hev0 : cm1RadialFactor a b =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
          filter_upwards [isOpen_Iio.mem_nhds ht] with u hu
          exact cm1RadialFactor_zero_of_le hu.le
        rw [hev0.deriv_eq, deriv_const]
      have htend : Tendsto (deriv (cm1RadialFactor a b)) (𝓝[<] a) (𝓝 0) :=
        tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
      have htend2 : Tendsto (deriv (cm1RadialFactor a b)) (𝓝[<] a)
          (𝓝 (deriv (cm1RadialFactor a b) a)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
      have h0 : deriv (cm1RadialFactor a b) a = 0 := tendsto_nhds_unique htend2 htend
      linarith only [h0]
    · set t : ℝ := (s - a) / 2
      have ht_pos : 0 < t := by dsimp [t]; linarith only [hgt]
      have hba : 0 < b - s := sub_pos.mpr hs
      have h1 : HasDerivAt (fun x => expNegInvGlue ((x - a) / 2))
          ((Real.exp (-t⁻¹) * (t ^ 2)⁻¹) * (1 / 2)) s := by
        have hg := tube_expNegInvGlue_hasDerivAt ht_pos
        have hl : HasDerivAt (fun x : ℝ => (x - a) / 2) (1 / 2) s := by
          simpa using ((hasDerivAt_id s).sub_const a).div_const 2
        exact hg.comp s hl
      have h2 : HasDerivAt (fun x : ℝ => b - x) (-1) s := by
        have h := (hasDerivAt_const s b).fun_sub (hasDerivAt_id s)
        simpa using h
      have hdiv : HasDerivAt (cm1RadialFactor a b)
          ((Real.exp (-t⁻¹) * (t ^ 2)⁻¹ * (1 / 2) * (b - s) -
            expNegInvGlue t * -1) / (b - s) ^ 2) s := by
        exact h1.fun_div h2 hba.ne'
      rw [hdiv.deriv]
      have he : 0 ≤ expNegInvGlue t := expNegInvGlue.nonneg t
      have hterm1 : 0 ≤ Real.exp (-t⁻¹) * (t ^ 2)⁻¹ * (1 / 2) * (b - s) := by positivity
      exact div_nonneg (by linarith only [hterm1, he]) (sq_nonneg _)

theorem cm1RadialFactor_deriv2_nonneg {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b < 1)
    {s : ℝ} (hs : s < b) :
    0 ≤ deriv (deriv (cm1RadialFactor a b)) s := by
  have hsm := cm1RadialFactor_contDiffOn a b
  by_cases hsa : s < a
  · have hev : deriv (cm1RadialFactor a b) =ᶠ[𝓝 s] (fun _ => (0 : ℝ)) := by
      filter_upwards [isOpen_Iio.mem_nhds hsa] with u hu
      have hev0 : cm1RadialFactor a b =ᶠ[𝓝 u] (fun _ => (0 : ℝ)) := by
        filter_upwards [isOpen_Iio.mem_nhds hu] with v hv
        exact cm1RadialFactor_zero_of_le hv.le
      rw [hev0.deriv_eq, deriv_const]
    rw [hev.deriv_eq, deriv_const]
  · rcases eq_or_lt_of_le (not_lt.mp hsa) with rfl | hgt
    · have hcont : ContinuousAt (deriv (deriv (cm1RadialFactor a b))) a :=
        (cm1_contDiffAt_deriv_infty
          (cm1_contDiffAt_deriv_infty (hsm.contDiffAt (isOpen_Iio.mem_nhds hab)))).continuousAt
      have hev : ∀ᶠ u in 𝓝[<] a, deriv (deriv (cm1RadialFactor a b)) u = 0 := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hev1 : deriv (cm1RadialFactor a b) =ᶠ[𝓝 u] (fun _ => (0 : ℝ)) := by
          filter_upwards [isOpen_Iio.mem_nhds hu] with v hv
          have hev0 : cm1RadialFactor a b =ᶠ[𝓝 v] (fun _ => (0 : ℝ)) := by
            filter_upwards [isOpen_Iio.mem_nhds hv] with w hw
            exact cm1RadialFactor_zero_of_le hw.le
          rw [hev0.deriv_eq, deriv_const]
        rw [hev1.deriv_eq, deriv_const]
      have htend : Tendsto (deriv (deriv (cm1RadialFactor a b))) (𝓝[<] a) (𝓝 0) :=
        tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
      have htend2 : Tendsto (deriv (deriv (cm1RadialFactor a b))) (𝓝[<] a)
          (𝓝 (deriv (deriv (cm1RadialFactor a b)) a)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
      have h0 : deriv (deriv (cm1RadialFactor a b)) a = 0 := tendsto_nhds_unique htend2 htend
      linarith only [h0]
    · let g : ℝ → ℝ := fun x => Real.exp (-((x - a) / 2)⁻¹)
      let g1 : ℝ → ℝ := fun x => Real.exp (-((x - a) / 2)⁻¹) * (((x - a) / 2) ^ 2)⁻¹ * (1 / 2)
      let h : ℝ → ℝ := fun x => (b - x)⁻¹
      let h1 : ℝ → ℝ := fun x => ((b - x) ^ 2)⁻¹
      have hg_d : ∀ x ∈ Ioo a b, HasDerivAt g (g1 x) x := by
        intro x hx
        have htx : 0 < (x - a) / 2 := by linarith only [hx.1]
        have hlin : HasDerivAt (fun y : ℝ => (y - a) / 2) (1 / 2) x := by
          simpa using ((hasDerivAt_id x).sub_const a).div_const 2
        have hinv : HasDerivAt (fun y : ℝ => -((y - a) / 2)⁻¹)
            (-(-(1 / 2) / ((x - a) / 2) ^ 2)) x := (hlin.inv htx.ne').neg
        have hexp := hinv.exp
        convert hexp using 1
        dsimp only [g, g1]; field_simp [htx.ne']
      have hh_d : ∀ x ∈ Ioo a b, HasDerivAt h (h1 x) x := by
        intro x hx
        have hbx : b - x ≠ 0 := (sub_pos.mpr hx.2).ne'
        have hlin : HasDerivAt (fun y : ℝ => b - y) (-1) x := by
          have := (hasDerivAt_const x b).fun_sub (hasDerivAt_id x); simpa using this
        have hinv := hlin.inv hbx
        convert hinv using 1
        dsimp only [h1]; field_simp [hbx]
      have hev_d1 : deriv (cm1RadialFactor a b) =ᶠ[𝓝 s] fun x => g1 x * h x + g x * h1 x := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt, hs⟩] with x hx
        have hloc : cm1RadialFactor a b =ᶠ[𝓝 x] fun y => g y * h y := by
          filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
          have hty : 0 < (y - a) / 2 := by linarith only [hy.1]
          dsimp only [cm1RadialFactor, g, h]
          rw [tube_expNegInvGlue_eq hty, div_eq_mul_inv]
        rw [hloc.deriv_eq, ((hg_d x hx).fun_mul (hh_d x hx)).deriv]
      rw [hev_d1.deriv_eq]
      set t : ℝ := (s - a) / 2
      have ht_pos : 0 < t := by dsimp [t]; linarith only [hgt]
      have ht_lt : t < 1 / 2 := by dsimp [t]; linarith only [ha0, hs, hb1]
      have hba : 0 < b - s := sub_pos.mpr hs
      have hg1_d : HasDerivAt g1 (Real.exp (-t⁻¹) * (1 - 2 * t) / (4 * t ^ 4)) s := by
        have hlin : HasDerivAt (fun y : ℝ => (y - a) / 2) (1 / 2) s := by
          simpa using ((hasDerivAt_id s).sub_const a).div_const 2
        have hpow : HasDerivAt (fun y : ℝ => ((y - a) / 2) ^ 2) (2 * t * (1 / 2)) s := by
          have := hlin.fun_pow 2
          simpa [t] using this
        have hinv2 : HasDerivAt (fun y : ℝ => (((y - a) / 2) ^ 2)⁻¹)
            (-(2 * t * (1 / 2)) / (t ^ 2) ^ 2) s := hpow.inv (pow_ne_zero 2 ht_pos.ne')
        have hm := ((hg_d s ⟨hgt, hs⟩).fun_mul hinv2).mul_const (1 / 2)
        convert hm using 1
        dsimp only [g, g1, t]
        field_simp [ht_pos.ne']
        ring
      have hh1_d : HasDerivAt h1 (2 / (b - s) ^ 3) s := by
        have hlin : HasDerivAt (fun y : ℝ => b - y) (-1) s := by
          have := (hasDerivAt_const s b).fun_sub (hasDerivAt_id s); simpa using this
        have hpow : HasDerivAt (fun y : ℝ => (b - y) ^ 2) (2 * (b - s) * (-1)) s := by
          have := hlin.fun_pow 2
          simpa using this
        have hinv := hpow.inv (pow_ne_zero 2 hba.ne')
        convert hinv using 1
        field_simp [hba.ne']
      have hsum_d := ((hg1_d.fun_mul (hh_d s ⟨hgt, hs⟩)).fun_add ((hg_d s ⟨hgt, hs⟩).fun_mul hh1_d))
      rw [hsum_d.deriv]
      have h12t : 0 < 1 - 2 * t := by linarith only [ht_lt]
      have hterm1 : 0 ≤ Real.exp (-t⁻¹) * (1 - 2 * t) / (4 * t ^ 4) * h s := by
        dsimp only [h]; positivity
      have hterm2 : 0 ≤ g1 s * h1 s := by dsimp only [g1, h1]; positivity
      have hterm4 : 0 ≤ g s * (2 / (b - s) ^ 3) := by dsimp only [g]; positivity
      linarith only [hterm1, hterm2, hterm4]

theorem cm1RadialFactor_exp_lower {a b s : ℝ} (hab : a < b) (hmid : (a + b) / 2 ≤ s) (hs : s < b) :
    Real.exp (-4 / (b - a)) / (b - s) ≤ Real.exp (cm1RadialFactor a b s) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hbs : 0 < b - s := sub_pos.mpr hs
  have ht_ge : (b - a) / 4 ≤ (s - a) / 2 := by linarith only [hmid]
  have ht_pos : 0 < (s - a) / 2 := lt_of_lt_of_le (by positivity) ht_ge
  have hinv_le : ((s - a) / 2)⁻¹ ≤ 4 / (b - a) := by
    rw [inv_le_comm₀ ht_pos (by positivity)]
    have h4 : (4 / (b - a))⁻¹ = (b - a) / 4 := by field_simp [hba.ne']
    rw [h4]; exact ht_ge
  have hg_ge : Real.exp (-4 / (b - a)) ≤ expNegInvGlue ((s - a) / 2) := by
    rw [tube_expNegInvGlue_eq ht_pos, neg_div]
    exact Real.exp_le_exp.mpr (by linarith only [hinv_le])
  have hf_ge : Real.exp (-4 / (b - a)) / (b - s) ≤ cm1RadialFactor a b s :=
    div_le_div_of_nonneg_right hg_ge hbs.le
  have hexp_ge : cm1RadialFactor a b s ≤ Real.exp (cm1RadialFactor a b s) := by
    linarith only [Real.add_one_le_exp (cm1RadialFactor a b s)]
  exact hf_ge.trans hexp_ge

/-- The radial completeness weight `F(z) = cm1RadialFactor (r_a²) (r_b²) (‖z‖²)` on `ℂ`. -/
def cm1DiskRadialFactor (ra rb : ℝ) (z : ℂ) : ℝ :=
  cm1RadialFactor (ra ^ 2) (rb ^ 2) (z.re ^ 2 + z.im ^ 2)

theorem cm1DiskRadialFactor_zero {ra rb : ℝ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) ra) :
    cm1DiskRadialFactor ra rb z = 0 := by
  have hnorm : ‖z‖ < ra := by simpa [mem_ball, dist_zero_right] using hz
  have hsq : z.re ^ 2 + z.im ^ 2 ≤ ra ^ 2 := by
    have h1 : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [h1]
    exact pow_le_pow_left₀ (norm_nonneg z) hnorm.le 2
  exact cm1RadialFactor_zero_of_le hsq

theorem cm1DiskRadialFactor_contDiffOn {ra rb : ℝ} :
    ContDiffOn ℝ ∞ (cm1DiskRadialFactor ra rb) (ball (0 : ℂ) rb) := by
  have hsq : ContDiff ℝ ∞ (fun z : ℂ => z.re ^ 2 + z.im ^ 2) :=
    (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
  refine (cm1RadialFactor_contDiffOn (ra ^ 2) (rb ^ 2)).comp hsq.contDiffOn ?_
  intro z hz
  have hnorm : ‖z‖ < rb := by simpa [mem_ball, dist_zero_right] using hz
  have h1 : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  change z.re ^ 2 + z.im ^ 2 < rb ^ 2
  rw [h1]
  exact pow_lt_pow_left₀ hnorm (norm_nonneg z) (by decide)

theorem cm1DiskRadialFactor_laplacian_nonneg {ra rb : ℝ} (hra : 0 < ra) (hrab : ra < rb)
    (hrb1 : rb < 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) rb) :
    0 ≤ fderiv ℝ (fun w => fderiv ℝ (cm1DiskRadialFactor ra rb) w 1) z 1 +
      fderiv ℝ (fun w => fderiv ℝ (cm1DiskRadialFactor ra rb) w I) z I := by
  set a : ℝ := ra ^ 2
  set b : ℝ := rb ^ 2
  have ha0 : 0 ≤ a := sq_nonneg ra
  have hab : a < b := pow_lt_pow_left₀ hrab hra.le (by decide)
  have hb1 : b < 1 := by nlinarith only [hra, hrab, hrb1]
  let f : ℝ → ℝ := cm1RadialFactor a b
  let sqC : ℂ → ℝ := fun w => w.re ^ 2 + w.im ^ 2
  have hsq_mem : ∀ w ∈ ball (0 : ℂ) rb, sqC w < b := by
    intro w hw
    have hnorm : ‖w‖ < rb := by simpa [mem_ball, dist_zero_right] using hw
    have h1 : sqC w = ‖w‖ ^ 2 := by dsimp [sqC]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [h1]; exact pow_lt_pow_left₀ hnorm (norm_nonneg w) (by decide)
  have hf_sm : ∀ w ∈ ball (0 : ℂ) rb, ContDiffAt ℝ ∞ f (sqC w) := fun w hw =>
    (cm1RadialFactor_contDiffOn a b).contDiffAt (isOpen_Iio.mem_nhds (hsq_mem w hw))
  have hsq_d : ∀ w : ℂ, HasFDerivAt sqC
      ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM) w := by
    intro w
    have h1 : HasFDerivAt (fun y : ℂ => y.re ^ 2) ((2 * w.re) • Complex.reCLM) w := by
      have h := Complex.reCLM.hasFDerivAt (x := w)
      have hm : HasFDerivAt (fun y : ℂ => y.re * y.re)
          (w.re • Complex.reCLM + w.re • Complex.reCLM) w := h.fun_mul h
      have heq : (fun y : ℂ => y.re ^ 2) = fun y : ℂ => y.re * y.re := by funext y; ring
      have hlin : w.re • Complex.reCLM + w.re • Complex.reCLM = (2 * w.re) • Complex.reCLM := by
        ext v; simp; ring
      rw [heq, ← hlin]; exact hm
    have h2 : HasFDerivAt (fun y : ℂ => y.im ^ 2) ((2 * w.im) • Complex.imCLM) w := by
      have h := Complex.imCLM.hasFDerivAt (x := w)
      have hm : HasFDerivAt (fun y : ℂ => y.im * y.im)
          (w.im • Complex.imCLM + w.im • Complex.imCLM) w := h.fun_mul h
      have heq : (fun y : ℂ => y.im ^ 2) = fun y : ℂ => y.im * y.im := by funext y; ring
      have hlin : w.im • Complex.imCLM + w.im • Complex.imCLM = (2 * w.im) • Complex.imCLM := by
        ext v; simp; ring
      rw [heq, ← hlin]; exact hm
    exact h1.fun_add h2
  have hfd1_ev : (fun w => fderiv ℝ (cm1DiskRadialFactor ra rb) w 1) =ᶠ[𝓝 z]
      (fun w => deriv f (sqC w) * (2 * w.re)) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have hcomp := ((hf_sm w hw).differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt w (hsq_d w)
    rw [show cm1DiskRadialFactor ra rb = f ∘ sqC from rfl, hcomp.fderiv]
    simp [_root_.smul_apply, _root_.add_apply, smul_eq_mul]
  have hfdI_ev : (fun w => fderiv ℝ (cm1DiskRadialFactor ra rb) w I) =ᶠ[𝓝 z]
      (fun w => deriv f (sqC w) * (2 * w.im)) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have hcomp := ((hf_sm w hw).differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt w (hsq_d w)
    rw [show cm1DiskRadialFactor ra rb = f ∘ sqC from rfl, hcomp.fderiv]
    simp [_root_.smul_apply, _root_.add_apply, smul_eq_mul]
  have hdf_d : HasDerivAt (deriv f) (deriv (deriv f) (sqC z)) (sqC z) :=
    ((cm1_contDiffAt_deriv_infty (hf_sm z hz)).differentiableAt (by simp)).hasDerivAt
  have hcomp2 : HasFDerivAt (fun w => deriv f (sqC w))
      (deriv (deriv f) (sqC z) • ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM)) z :=
    hdf_d.comp_hasFDerivAt z (hsq_d z)
  have h2re : HasFDerivAt (fun w : ℂ => 2 * w.re) ((2 : ℝ) • Complex.reCLM) z :=
    Complex.reCLM.hasFDerivAt.const_mul 2
  have h2im : HasFDerivAt (fun w : ℂ => 2 * w.im) ((2 : ℝ) • Complex.imCLM) z :=
    Complex.imCLM.hasFDerivAt.const_mul 2
  have h11 : fderiv ℝ (fun w => fderiv ℝ (cm1DiskRadialFactor ra rb) w 1) z 1 =
      deriv (deriv f) (sqC z) * (2 * z.re) ^ 2 + 2 * deriv f (sqC z) := by
    rw [hfd1_ev.fderiv_eq, (hcomp2.fun_mul h2re).fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      Complex.one_re, Complex.one_im, smul_eq_mul]
    ring
  have hII : fderiv ℝ (fun w => fderiv ℝ (cm1DiskRadialFactor ra rb) w I) z I =
      deriv (deriv f) (sqC z) * (2 * z.im) ^ 2 + 2 * deriv f (sqC z) := by
    rw [hfdI_ev.fderiv_eq, (hcomp2.fun_mul h2im).fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      Complex.I_re, Complex.I_im, smul_eq_mul]
    ring
  rw [h11, hII]
  have hd1 := cm1RadialFactor_deriv_nonneg hab (hsq_mem z hz)
  have hd2 := cm1RadialFactor_deriv2_nonneg ha0 hab hb1 (hsq_mem z hz)
  nlinarith only [hd1, hd2, sq_nonneg z.re, sq_nonneg z.im]

/-! ## 3. Complete `K ≤ 0` conformal metric on `D_b = ball (0 : ℂ) r_b` -/

/-- Open subdisk `ball (0 : ℂ) r` as a `TopologicalSpace.Opens ℂ`. -/
def cm1OpenDisk (r : ℝ) : TopologicalSpace.Opens ℂ :=
  ⟨ball (0 : ℂ) r, isOpen_ball⟩

/-- Explicit homeomorphism `ball (0 : ℂ) r ≃ₜ ball (0 : ℂ) 1` for `0 < r`. -/
def cm1OpenDiskHomeomorphUnitBall {r : ℝ} (hr : 0 < r) :
    cm1OpenDisk r ≃ₜ ball (0 : ℂ) 1 where
  toFun z := ⟨(r⁻¹ : ℝ) • (z : ℂ), by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    have hz : ‖(z : ℂ)‖ < r := mem_ball_zero_iff.mp z.2
    exact (inv_mul_lt_iff₀ hr).mpr (by simpa [mul_one] using hz)⟩
  invFun w := ⟨r • (w : ℂ), by
    change r • (w : ℂ) ∈ ball (0 : ℂ) r
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
    have hw : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.mp w.2
    nlinarith only [hr, hw]⟩
  left_inv z := Subtype.ext (by simp [hr.ne'])
  right_inv w := Subtype.ext (by simp [hr.ne'])
  continuous_toFun :=
    ((continuous_const : Continuous fun _ : cm1OpenDisk r => r⁻¹).smul
      continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((continuous_const : Continuous fun _ : ball (0 : ℂ) 1 => r).smul
      continuous_subtype_val).subtype_mk _

/-- Curvature formula for a conformal metric `e^{2 u} |dz|²` on `cm1OpenDisk r`:
`K * e^{2 u} = -(u_{11} + u_{II})`. -/
theorem cm1_conformal_openDisk_gaussian {r : ℝ}
    (hmet : SmoothRiemannianMetric 𝓘(ℝ,ℂ) (cm1OpenDisk r))
    {u : ℂ → ℝ} (hu_sm : ContDiffOn ℝ ∞ u (ball (0 : ℂ) r))
    (hu_in : ∀ (x : cm1OpenDisk r) (v w : ℂ),
      hmet.inner x v w = Real.exp (2 * u x.1) * inner ℝ v w)
    (x : cm1OpenDisk r) :
    surfaceGaussianCurvature hmet x * Real.exp (2 * u x.1) =
      -(fderiv ℝ (fun w => fderiv ℝ u w 1) x.1 1 +
        fderiv ℝ (fun w => fderiv ℝ u w I) x.1 I) := by
  classical
  have hx_ball : x.1 ∈ ball (0 : ℂ) r := x.2
  set ρ : ℝ := (r - ‖x.1‖) / 2
  have hρ_pos : 0 < ρ := by
    have h1 : ‖x.1‖ < r := mem_ball_zero_iff.mp hx_ball
    dsimp [ρ]; linarith only [h1]
  have hball_sub : ball x.1 ρ ⊆ ball (0 : ℂ) r := by
    intro w hw
    rw [mem_ball_zero_iff]
    have h1 : ‖w - x.1‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hw
    have htri := norm_add_le (w - x.1) x.1
    rw [sub_add_cancel] at htri
    have h2 : ‖x.1‖ < r := mem_ball_zero_iff.mp hx_ball
    dsimp [ρ] at h1; linarith only [htri, h1, h2]
  let bump : ContDiffBump x.1 := ⟨ρ / 2, ρ, half_pos hρ_pos, half_lt_self hρ_pos⟩
  let u_ext : ℂ → ℝ := fun w => if w ∈ ball (0 : ℂ) r then bump w * u w else 0
  have hu_ext_eq : u_ext =ᶠ[𝓝 x.1] u := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos hρ_pos))] with w hw
    have hwb : w ∈ ball (0 : ℂ) r := hball_sub (ball_subset_ball (half_lt_self hρ_pos).le hw)
    have hb1 : bump w = 1 := bump.one_of_mem_closedBall (ball_subset_closedBall hw)
    dsimp only [u_ext]
    rw [ite_eq_left_iff.mpr (fun h => absurd hwb h), hb1, one_mul]
  have hu_ext_sm : ContDiff ℝ ∞ u_ext := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w ∈ ball (0 : ℂ) r
    · have hev : u_ext =ᶠ[𝓝 w] fun y => bump y * u y := by
        filter_upwards [isOpen_ball.mem_nhds hw] with y hy
        dsimp only [u_ext]
        exact ite_eq_left_iff.mpr (fun h => absurd hy h)
      exact (bump.contDiff.contDiffAt.mul (hu_sm.contDiffAt (isOpen_ball.mem_nhds hw))).congr_of_eventuallyEq hev
    · have hopen_out : IsOpen (closedBall x.1 ρ)ᶜ := isClosed_closedBall.isOpen_compl
      have hw_out : w ∈ (closedBall x.1 ρ)ᶜ := by
        intro hmem
        apply hw
        rw [mem_ball_zero_iff]
        have h1 : ‖w - x.1‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hmem
        have htri := norm_add_le (w - x.1) x.1
        rw [sub_add_cancel] at htri
        have h2 : ‖x.1‖ < r := mem_ball_zero_iff.mp hx_ball
        dsimp [ρ] at h1; linarith only [htri, h1, h2]
      have hev : u_ext =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
        filter_upwards [hopen_out.mem_nhds hw_out] with y hy
        have h0 : bump y = 0 := by
          apply bump.zero_of_le_dist
          have : ρ < dist y x.1 := by simpa [mem_closedBall] using hy
          exact this.le
        dsimp only [u_ext]
        by_cases hyb : y ∈ ball (0 : ℂ) r
        · rw [ite_eq_left_iff.mpr (fun h => absurd hyb h), h0, zero_mul]
        · exact ite_eq_right_iff.mpr (fun h => absurd h hyb)
      exact contDiffAt_const.congr_of_eventuallyEq hev
  -- Local diffeomorphism `Φ := (PartialDiffeomorph.subtypeVal (cm1OpenDisk r) ⟨x⟩).symm`
  let ψ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (cm1OpenDisk r) ℂ ∞ :=
    DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (cm1OpenDisk r) ⟨x⟩
  let Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ (cm1OpenDisk r) ∞ := ψ.symm
  have hΦ_source_eq : Φ.source = ball (0 : ℂ) r := by
    change ((cm1OpenDisk r).openPartialHomeomorphSubtypeCoe ⟨x⟩).target = ball (0 : ℂ) r
    exact TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target (cm1OpenDisk r) ⟨x⟩
  have hΦ_src : x.1 ∈ Φ.source := hΦ_source_eq.symm ▸ hx_ball
  have hΦ_loc : IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ Φ x.1 :=
    ⟨Φ, hΦ_src, fun _ _ => rfl⟩
  have hΦ_x : Φ x.1 = x := by
    apply Subtype.ext
    exact ψ.right_inv hΦ_src
  have hK_eq : surfaceGaussianCurvature hmet x =
      coefficientSectional (pullbackMetricCoefficients hmet Φ) x.1 1 I := by
    have h := local_diffeomorph_gaussian_curvature hmet hΦ_loc
    rw [hΦ_x] at h
    exact h.symm
  have hpb_germ : pullbackMetricCoefficients hmet Φ =ᶠ[𝓝 x.1] cm1ConformalBilinear u_ext := by
    filter_upwards [isOpen_ball.mem_nhds hx_ball, hu_ext_eq.eventuallyEq_nhds] with w hw huw
    have hw_src : w ∈ Φ.source := hΦ_source_eq.symm ▸ hw
    have hΦw : Φ w = ⟨w, hw⟩ := by
      apply Subtype.ext
      exact ψ.right_inv hw_src
    have hcomp_id : (fun y : ℂ => (Φ y).1) =ᶠ[𝓝 w] id := by
      filter_upwards [isOpen_ball.mem_nhds hw] with y hy
      have hy_src : y ∈ Φ.source := hΦ_source_eq.symm ▸ hy
      exact ψ.right_inv hy_src
    have hmf_val : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Subtype.val : cm1OpenDisk r → ℂ) (Φ w) =
        ContinuousLinearMap.id ℝ ℂ := by
      ext v; exact mfderiv_subtype_val_apply (cm1OpenDisk r) (Φ w) v
    have hmf_comp : (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Subtype.val : cm1OpenDisk r → ℂ) (Φ w)).comp
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ w) = ContinuousLinearMap.id ℝ ℂ := by
      have h1 := mfderiv_comp (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,ℂ)) (I'' := 𝓘(ℝ,ℂ)) w
        ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) (Φ w))
        ((Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hw_src)).mdifferentiableAt (by simp))
      change (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (fun y : ℂ => (Φ y).1) w) = _ at h1
      rw [← h1, mfderiv_eq_fderiv, hcomp_id.fderiv_eq, fderiv_id]
      ext v; rfl
    have hmf : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ w = ContinuousLinearMap.id ℝ ℂ := by
      ext v
      have hv : (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Subtype.val : cm1OpenDisk r → ℂ) (Φ w))
          ((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ w) v) = v :=
        congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hmf_comp
      rw [hmf_val] at hv
      exact hv
    ext v₁ v₂
    rw [pullbackMetricCoefficients_apply, hmf]
    change hmet.inner (Φ w) v₁ v₂ = cm1ConformalBilinear u_ext w v₁ v₂
    rw [hΦw, hu_in ⟨w, hw⟩ v₁ v₂, cm1ConformalBilinear_apply, huw.self_of_nhds]
    have hin : inner ℝ v₁ v₂ = v₁.re * v₂.re + v₁.im * v₂.im := by
      change (v₂ * star v₁).re = _
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    rw [hin]
  have hsec := cm1_conformal_bilinear_curvature (hu_ext_sm.of_le (by simp)) x.1
  rw [hK_eq, coefficientSectional_germ hpb_germ, ← hu_ext_eq.self_of_nhds, hsec]
  have hd1 : (fun w => fderiv ℝ u_ext w 1) =ᶠ[𝓝 x.1] (fun w => fderiv ℝ u w 1) := by
    filter_upwards [hu_ext_eq.eventuallyEq_nhds] with w hw
    rw [hw.fderiv_eq]
  have hdI : (fun w => fderiv ℝ u_ext w I) =ᶠ[𝓝 x.1] (fun w => fderiv ℝ u w I) := by
    filter_upwards [hu_ext_eq.eventuallyEq_nhds] with w hw
    rw [hw.fderiv_eq]
  rw [hd1.fderiv_eq, hdI.fderiv_eq]

/-- **Conformal `K ≤ 0` completion on `ball (0 : ℂ) r_b`**:
given any smooth conformal metric `g = λ(z)² |dz|²` with `K_g ≤ 0` on `ball (0 : ℂ) 1` and
radii `0 < r_a < r_b < 1`, produces a smooth Riemannian metric `g̃` on `D_b = ball (0 : ℂ) r_b`
agreeing identically with `g` on `ball (0 : ℂ) r_a`, with `K_{g̃} ≤ 0` everywhere, compact closed
intrinsic balls of every radius, and globally defined, globally injective `framedExpMap g̃ p`. -/
theorem cm1_conformal_disk_complete_nonpositive
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) (cm1OpenDisk 1))
    {lam : ℂ → ℝ} (hlam_sm : ContDiffOn ℝ ∞ lam (ball (0 : ℂ) 1))
    (hlam_pos : ∀ z ∈ ball (0 : ℂ) 1, 0 < lam z)
    (hconf : ∀ (x : cm1OpenDisk 1) (v w : ℂ),
      g.inner x v w = (lam x.1) ^ 2 * inner ℝ v w)
    (hnonpos : ∀ (x : cm1OpenDisk 1) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    {ra rb : ℝ} (hra : 0 < ra) (hrab : ra < rb) (hrb1 : rb < 1) :
    ∃ gtilde : SmoothRiemannianMetric 𝓘(ℝ,ℂ) (cm1OpenDisk rb),
      (∀ (x : cm1OpenDisk rb), (x : ℂ) ∈ ball (0 : ℂ) ra → ∀ v w : ℂ,
        gtilde.inner x v w =
          g.inner ⟨x.1, ball_subset_ball hrb1.le x.2⟩ v w) ∧
      (∀ (x : cm1OpenDisk rb) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
        gtilde.inner x (riemannOp (LeviCivita gtilde) x v Z Z) v ≤ 0) ∧
      (∀ (p : cm1OpenDisk rb) (R : ℝ),
        IsCompact {x : cm1OpenDisk rb | riemannianEDistOf gtilde p x ≤ ENNReal.ofReal R}) ∧
      (∀ (p : cm1OpenDisk rb) (R : ℝ), 0 < R →
        InjOn (framedExpMap gtilde p) (ball (0 : ℂ) R)) := by
  have hrb_pos : 0 < rb := hra.trans hrab
  let logLam : ℂ → ℝ := fun w => Real.log (lam w)
  have hlogLam_sm : ContDiffOn ℝ ∞ logLam (ball (0 : ℂ) 1) := fun w hw =>
    ((Real.contDiffAt_log (n := ∞)).mpr (hlam_pos w hw).ne').comp_contDiffWithinAt w (hlam_sm w hw)
  let uTot : ℂ → ℝ := fun w => logLam w + cm1DiskRadialFactor ra rb w
  have huTot_sm : ContDiffOn ℝ ∞ uTot (ball (0 : ℂ) rb) :=
    (hlogLam_sm.mono (ball_subset_ball hrb1.le)).add cm1DiskRadialFactor_contDiffOn
  have huTot_mdiff : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ (fun x : cm1OpenDisk rb => uTot x.1) := fun x =>
    (huTot_sm.contDiffAt (isOpen_ball.mem_nhds x.2)).contMDiffAt.comp x
      contMDiff_subtype_val.contMDiffAt
  let gtilde : SmoothRiemannianMetric 𝓘(ℝ,ℂ) (cm1OpenDisk rb) :=
    conformalMetricOfContDiff ((euclideanMetric (E := ℂ)).restrictOpen (cm1OpenDisk rb))
      (fun x : cm1OpenDisk rb => uTot x.1) huTot_mdiff
  have huTot_in : ∀ (x : cm1OpenDisk rb) (v w : ℂ),
      gtilde.inner x v w = Real.exp (2 * uTot x.1) * inner ℝ v w := fun x v w => rfl
  have hgt_inner : ∀ (x : cm1OpenDisk rb) (v w : ℂ),
      gtilde.inner x v w =
        Real.exp (2 * cm1DiskRadialFactor ra rb x.1) * ((lam x.1) ^ 2 * inner ℝ v w) := by
    intro x v w
    rw [huTot_in]
    have hlam2 : Real.exp (2 * logLam x.1) = (lam x.1) ^ 2 := by
      dsimp only [logLam]
      rw [two_mul, Real.exp_add, Real.exp_log (hlam_pos x.1 (ball_subset_ball hrb1.le x.2)), sq]
    dsimp only [uTot]
    rw [mul_add, Real.exp_add, hlam2]; ring
  -- 1. Agreement on `ball (0 : ℂ) ra`
  have hagree : ∀ (x : cm1OpenDisk rb), (x : ℂ) ∈ ball (0 : ℂ) ra → ∀ v w : ℂ,
      gtilde.inner x v w = g.inner ⟨x.1, ball_subset_ball hrb1.le x.2⟩ v w := by
    intro x hx v w
    rw [hgt_inner, cm1DiskRadialFactor_zero hx, mul_zero, Real.exp_zero, one_mul, hconf]
  -- 2. Nonpositive curvature of `gtilde` everywhere on `cm1OpenDisk rb`
  have hgt_nonpos : ∀ (x : cm1OpenDisk rb) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      gtilde.inner x (riemannOp (LeviCivita gtilde) x v Z Z) v ≤ 0 := by
    intro x v Z
    apply almost_flat_scale_nonpositive_of_gaussian gtilde x
    have hlogLam_in : ∀ (p : cm1OpenDisk 1) (a b : ℂ),
        g.inner p a b = Real.exp (2 * logLam p.1) * inner ℝ a b := by
      intro p a b
      rw [hconf p a b]
      congr 1
      dsimp only [logLam]
      rw [two_mul, Real.exp_add, Real.exp_log (hlam_pos p.1 p.2), sq]
    let x1 : cm1OpenDisk 1 := ⟨x.1, ball_subset_ball hrb1.le x.2⟩
    have hKg := cm1_conformal_openDisk_gaussian g hlogLam_sm hlogLam_in x1
    have hKgt := cm1_conformal_openDisk_gaussian gtilde huTot_sm huTot_in x
    have hKg_le : surfaceGaussianCurvature g x1 ≤ 0 := by
      unfold surfaceGaussianCurvature
      have hrm : metricRm04StandardAt g x1 (normalFrame g x1 1) (normalFrame g x1 I)
          (normalFrame g x1 I) (normalFrame g x1 1) =
          g.inner x1 (riemannOp (LeviCivita g) x1 (normalFrame g x1 1) (normalFrame g x1 I)
            (normalFrame g x1 I)) (normalFrame g x1 1) := by
        rw [rm04_eq_inner_riem, g.symm]
      rw [hrm]
      exact hnonpos x1 (normalFrame g x1 1) (normalFrame g x1 I)
    have hΔlog : 0 ≤ fderiv ℝ (fun w => fderiv ℝ logLam w 1) x.1 1 +
        fderiv ℝ (fun w => fderiv ℝ logLam w I) x.1 I := by
      have hle : surfaceGaussianCurvature g x1 * Real.exp (2 * logLam x.1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hKg_le (Real.exp_pos _).le
      linarith only [hKg, hle]
    have hΔF := cm1DiskRadialFactor_laplacian_nonneg hra hrab hrb1 x.2
    have hΔtot :
        fderiv ℝ (fun w => fderiv ℝ uTot w 1) x.1 1 +
        fderiv ℝ (fun w => fderiv ℝ uTot w I) x.1 I =
        (fderiv ℝ (fun w => fderiv ℝ logLam w 1) x.1 1 +
          fderiv ℝ (fun w => fderiv ℝ logLam w I) x.1 I) +
        (fderiv ℝ (fun w => fderiv ℝ (cm1DiskRadialFactor ra rb) w 1) x.1 1 +
          fderiv ℝ (fun w => fderiv ℝ (cm1DiskRadialFactor ra rb) w I) x.1 I) := by
      have hlog_at : ContDiffAt ℝ ∞ logLam x.1 :=
        hlogLam_sm.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball hrb1.le x.2))
      have hF_at : ContDiffAt ℝ ∞ (cm1DiskRadialFactor ra rb) x.1 :=
        cm1DiskRadialFactor_contDiffOn.contDiffAt (isOpen_ball.mem_nhds x.2)
      have hev1 : (fun w => fderiv ℝ uTot w 1) =ᶠ[𝓝 x.1]
          fun w => fderiv ℝ logLam w 1 + fderiv ℝ (cm1DiskRadialFactor ra rb) w 1 := by
        filter_upwards [isOpen_ball.mem_nhds x.2] with w hw
        have d1 := ((hlogLam_sm.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball hrb1.le hw))).differentiableAt (by simp))
        have d2 := (((cm1DiskRadialFactor_contDiffOn (ra := ra) (rb := rb)).contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by simp))
        change fderiv ℝ (fun y => logLam y + cm1DiskRadialFactor ra rb y) w 1 = _
        rw [fderiv_fun_add d1 d2]; rfl
      have hevI : (fun w => fderiv ℝ uTot w I) =ᶠ[𝓝 x.1]
          fun w => fderiv ℝ logLam w I + fderiv ℝ (cm1DiskRadialFactor ra rb) w I := by
        filter_upwards [isOpen_ball.mem_nhds x.2] with w hw
        have d1 := ((hlogLam_sm.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball hrb1.le hw))).differentiableAt (by simp))
        have d2 := (((cm1DiskRadialFactor_contDiffOn (ra := ra) (rb := rb)).contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by simp))
        change fderiv ℝ (fun y => logLam y + cm1DiskRadialFactor ra rb y) w I = _
        rw [fderiv_fun_add d1 d2]; rfl
      have hd1_log := ((hlog_at.fderiv_right (m := 1) (by simp)).clm_apply
        (contDiffAt_const (c := (1 : ℂ)))).differentiableAt (by simp)
      have hd1_F := ((hF_at.fderiv_right (m := 1) (by simp)).clm_apply
        (contDiffAt_const (c := (1 : ℂ)))).differentiableAt (by simp)
      have hdI_log := ((hlog_at.fderiv_right (m := 1) (by simp)).clm_apply
        (contDiffAt_const (c := (I : ℂ)))).differentiableAt (by simp)
      have hdI_F := ((hF_at.fderiv_right (m := 1) (by simp)).clm_apply
        (contDiffAt_const (c := (I : ℂ)))).differentiableAt (by simp)
      rw [hev1.fderiv_eq, hevI.fderiv_eq, fderiv_fun_add hd1_log hd1_F, fderiv_fun_add hdI_log hdI_F]
      simp only [_root_.add_apply]; ring
    have hprod_le : surfaceGaussianCurvature gtilde x * Real.exp (2 * uTot x.1) ≤ 0 := by
      rw [hKgt, hΔtot]; linarith only [hΔlog, hΔF]
    exact nonpos_of_mul_nonpos_left hprod_le (Real.exp_pos _)
  -- 3. Compactness of every closed `gtilde`-ball via proper 1-Lipschitz exhaustion
  have hcompact : ∀ (p : cm1OpenDisk rb) (R : ℝ),
      IsCompact {x : cm1OpenDisk rb | riemannianEDistOf gtilde p x ≤ ENNReal.ofReal R} := by
    have hcb_sub : closedBall (0 : ℂ) rb ⊆ ball (0 : ℂ) 1 := by
      intro z hz
      rw [mem_ball_zero_iff]
      exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) hrb1
    obtain ⟨z_min, hz_min, hmin_le⟩ := (isCompact_closedBall (0 : ℂ) rb).exists_isMinOn
      ⟨0, mem_closedBall_self hrb_pos.le⟩ (hlam_sm.continuousOn.mono hcb_sub)
    set m : ℝ := lam z_min
    have hm_pos : 0 < m := hlam_pos z_min (hcb_sub hz_min)
    have hm_le : ∀ z ∈ ball (0 : ℂ) rb, m ≤ lam z := fun z hz => hmin_le (ball_subset_closedBall hz)
    set a : ℝ := ra ^ 2
    set b : ℝ := rb ^ 2
    have hab : a < b := pow_lt_pow_left₀ hrab hra.le (by decide)
    have hba : 0 < b - a := sub_pos.mpr hab
    set c_exp : ℝ := Real.exp (-4 / (b - a))
    set c0 : ℝ := m * min ((b - a) / 2) c_exp / (4 * rb)
    have hc0_pos : 0 < c0 := by
      have : 0 < min ((b - a) / 2) c_exp := lt_min (by positivity) (Real.exp_pos _)
      dsimp [c0]; positivity
    let hexh_ℂ : ℂ → ℝ := fun w => -c0 * Real.log (b - (w.re ^ 2 + w.im ^ 2))
    let hexh : cm1OpenDisk rb → ℝ := fun x => hexh_ℂ x.1
    have hb_sub_pos : ∀ x : cm1OpenDisk rb, 0 < b - (x.1.re ^ 2 + x.1.im ^ 2) := by
      intro x
      have h1 : x.1.re ^ 2 + x.1.im ^ 2 = ‖x.1‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have h2 : ‖x.1‖ < rb := mem_ball_zero_iff.mp x.2
      rw [h1]; dsimp [b]; nlinarith only [h2, norm_nonneg x.1, hrb_pos]
    have hhexh_sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ hexh := by
      intro x
      let poly : ℂ → ℝ := fun w => b - (w.re ^ 2 + w.im ^ 2)
      have hpoly : ContDiffAt ℝ ∞ poly x.1 :=
        contDiffAt_const.sub ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).contDiffAt
      have hlog_at : ContDiffAt ℝ ∞ Real.log (poly x.1) :=
        (Real.contDiffAt_log (n := ∞)).mpr (hb_sub_pos x).ne'
      have hlog1 : ContDiffAt ℝ ∞ (Real.log ∘ poly) x.1 :=
        ContDiffAt.comp x.1 hlog_at hpoly
      have hlog : ContDiffAt ℝ ∞ hexh_ℂ x.1 :=
        (contDiffAt_const (c := -c0)).mul hlog1
      exact hlog.contMDiffAt.comp x contMDiff_subtype_val.contMDiffAt
    have hbound : ∀ (x : cm1OpenDisk rb) (v : TangentSpace 𝓘(ℝ,ℂ) x),
        mvfderiv (I := 𝓘(ℝ,ℂ)) hexh x v * mvfderiv (I := 𝓘(ℝ,ℂ)) hexh x v ≤ gtilde.inner x v v := by
      intro x v
      let vC : ℂ := v
      set s : ℝ := x.1.re ^ 2 + x.1.im ^ 2
      have hs_eq : s = ‖x.1‖ ^ 2 := by dsimp [s]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hx_lt : ‖x.1‖ < rb := mem_ball_zero_iff.mp x.2
      have hbs : 0 < b - s := hb_sub_pos x
      have hderiv_raw : HasFDerivAt hexh_ℂ
          ((c0 / (b - s)) • ((2 * x.1.re) • Complex.reCLM + (2 * x.1.im) • Complex.imCLM)) x.1 := by
        have h1 : HasFDerivAt (fun w : ℂ => w.re ^ 2 + w.im ^ 2)
            ((2 * x.1.re) • Complex.reCLM + (2 * x.1.im) • Complex.imCLM) x.1 := by
          have ha : HasFDerivAt (fun y : ℂ => y.re ^ 2) ((2 * x.1.re) • Complex.reCLM) x.1 := by
            have h := Complex.reCLM.hasFDerivAt (x := x.1)
            have hm : HasFDerivAt (fun y : ℂ => y.re * y.re)
                (x.1.re • Complex.reCLM + x.1.re • Complex.reCLM) x.1 := h.fun_mul h
            have heq : (fun y : ℂ => y.re ^ 2) = fun y : ℂ => y.re * y.re := by funext y; ring
            have hlin : x.1.re • Complex.reCLM + x.1.re • Complex.reCLM =
                (2 * x.1.re) • Complex.reCLM := by ext y; simp; ring
            rw [heq, ← hlin]; exact hm
          have hb : HasFDerivAt (fun y : ℂ => y.im ^ 2) ((2 * x.1.im) • Complex.imCLM) x.1 := by
            have h := Complex.imCLM.hasFDerivAt (x := x.1)
            have hm : HasFDerivAt (fun y : ℂ => y.im * y.im)
                (x.1.im • Complex.imCLM + x.1.im • Complex.imCLM) x.1 := h.fun_mul h
            have heq : (fun y : ℂ => y.im ^ 2) = fun y : ℂ => y.im * y.im := by funext y; ring
            have hlin : x.1.im • Complex.imCLM + x.1.im • Complex.imCLM =
                (2 * x.1.im) • Complex.imCLM := by ext y; simp; ring
            rw [heq, ← hlin]; exact hm
          exact ha.fun_add hb
        have h2 := (hasFDerivAt_const b x.1).fun_sub h1
        have h3 := (h2.log hbs.ne').const_mul (-c0)
        convert h3 using 1; ext y; simp; dsimp only [s]; field_simp [hbs.ne']; ring
      have hmvf : mvfderiv (I := 𝓘(ℝ,ℂ)) hexh x v =
          (2 * c0 / (b - s)) * (x.1.re * vC.re + x.1.im * vC.im) := by
        change (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) (fun y : cm1OpenDisk rb => hexh_ℂ y.1) x v : ℝ) = _
        rw [DifferentialGeometry.mfderiv_restrict_open, mfderiv_eq_fderiv]
        change (fderiv ℝ hexh_ℂ x.1 vC : ℝ) = _
        rw [hderiv_raw.fderiv]
        simp only [_root_.smul_apply, _root_.add_apply, Complex.reCLM_apply, Complex.imCLM_apply,
          smul_eq_mul]
        ring
      have hcs : (x.1.re * vC.re + x.1.im * vC.im) ^ 2 ≤ rb ^ 2 * ‖vC‖ ^ 2 := by
        have h1 : (x.1.re * vC.re + x.1.im * vC.im) ^ 2 ≤
            s * (vC.re ^ 2 + vC.im ^ 2) := by
          dsimp only [s]; nlinarith only [sq_nonneg (x.1.re * vC.im - x.1.im * vC.re)]
        have hv : vC.re ^ 2 + vC.im ^ 2 = ‖vC‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [hs_eq, hv] at h1
        have hxr : ‖x.1‖ ^ 2 ≤ rb ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx_lt.le 2
        exact h1.trans (mul_le_mul_of_nonneg_right hxr (sq_nonneg _))
      have hcoeff : 2 * c0 * rb / (b - s) ≤ Real.exp (cm1DiskRadialFactor ra rb x.1) * m := by
        by_cases hmid : (a + b) / 2 ≤ s
        · have hexp_lo := cm1RadialFactor_exp_lower hab hmid (sub_pos.mp hbs)
          have hc0_le : 2 * c0 * rb ≤ m * c_exp := by
            have hmin : min ((b - a) / 2) c_exp ≤ c_exp := min_le_right _ _
            have h1 : 2 * c0 * rb = m * min ((b - a) / 2) c_exp / 2 := by
              dsimp [c0]; field_simp [hrb_pos.ne']; ring
            rw [h1]
            nlinarith only [hm_pos, hmin, Real.exp_pos (-4 / (b - a))]
          calc 2 * c0 * rb / (b - s)
              ≤ (m * c_exp) / (b - s) := div_le_div_of_nonneg_right hc0_le hbs.le
            _ = (c_exp / (b - s)) * m := by ring
            _ ≤ Real.exp (cm1DiskRadialFactor ra rb x.1) * m :=
                mul_le_mul_of_nonneg_right hexp_lo hm_pos.le
        · push Not at hmid
          have hbs_ge : (b - a) / 2 ≤ b - s := by linarith only [hmid]
          have hexp_ge : 1 ≤ Real.exp (cm1DiskRadialFactor ra rb x.1) :=
            Real.one_le_exp (cm1RadialFactor_nonneg (sub_pos.mp hbs))
          have hc0_le : 2 * c0 * rb ≤ m * ((b - a) / 2) := by
            have hmin : min ((b - a) / 2) c_exp ≤ (b - a) / 2 := min_le_left _ _
            have h1 : 2 * c0 * rb = m * min ((b - a) / 2) c_exp / 2 := by
              dsimp [c0]; field_simp [hrb_pos.ne']; ring
            rw [h1]
            nlinarith only [hm_pos, hmin, hba]
          calc 2 * c0 * rb / (b - s)
              ≤ (m * ((b - a) / 2)) / ((b - a) / 2) := by
                refine (div_le_div_of_nonneg_right hc0_le hbs.le).trans ?_
                exact div_le_div_of_nonneg_left (by positivity) (by positivity) hbs_ge
            _ = 1 * m := by field_simp [hba.ne']
            _ ≤ Real.exp (cm1DiskRadialFactor ra rb x.1) * m :=
                mul_le_mul_of_nonneg_right hexp_ge hm_pos.le
      have hlam_ge : m ≤ lam x.1 := hm_le x.1 x.2
      have hgt_ge : (Real.exp (cm1DiskRadialFactor ra rb x.1) * m) ^ 2 * ‖vC‖ ^ 2 ≤
          gtilde.inner x v v := by
        change _ ≤ gtilde.inner x vC vC
        rw [hgt_inner, real_inner_self_eq_norm_sq, two_mul, Real.exp_add]
        have h1 : m ^ 2 ≤ (lam x.1) ^ 2 := pow_le_pow_left₀ hm_pos.le hlam_ge 2
        have h2 : (Real.exp (cm1DiskRadialFactor ra rb x.1) * m) ^ 2 * ‖vC‖ ^ 2 =
            (Real.exp (cm1DiskRadialFactor ra rb x.1) * Real.exp (cm1DiskRadialFactor ra rb x.1)) *
              (m ^ 2 * ‖vC‖ ^ 2) := by ring
        rw [h2]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖vC‖)) (by positivity)
      calc mvfderiv (I := 𝓘(ℝ,ℂ)) hexh x v * mvfderiv (I := 𝓘(ℝ,ℂ)) hexh x v
          = (2 * c0 / (b - s)) ^ 2 * (x.1.re * vC.re + x.1.im * vC.im) ^ 2 := by
            rw [hmvf]; ring
        _ ≤ (2 * c0 / (b - s)) ^ 2 * (rb ^ 2 * ‖vC‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = (2 * c0 * rb / (b - s)) ^ 2 * ‖vC‖ ^ 2 := by ring
        _ ≤ (Real.exp (cm1DiskRadialFactor ra rb x.1) * m) ^ 2 * ‖vC‖ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) hcoeff 2) (sq_nonneg _)
        _ ≤ gtilde.inner x v v := hgt_ge
    intro p R
    let _ : LocallyCompactSpace (cm1OpenDisk rb) := isOpen_ball.locallyCompactSpace
    let _ : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : cm1OpenDisk rb → Type _) :=
      ⟨gtilde.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle ℂ (TangentSpace 𝓘(ℝ,ℂ) : cm1OpenDisk rb → Type _) :=
      ⟨⟨gtilde.inner, gtilde.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
    let instEM : EMetricSpace (cm1OpenDisk rb) :=
      EMetricSpace.ofRiemannianMetric 𝓘(ℝ,ℂ) (cm1OpenDisk rb)
    have hclosed : IsClosed {x : cm1OpenDisk rb | riemannianEDistOf gtilde p x ≤ ENNReal.ofReal R} := by
      have heq : {x : cm1OpenDisk rb | riemannianEDistOf gtilde p x ≤ ENNReal.ofReal R} =
          @Metric.closedEBall (cm1OpenDisk rb) instEM.toEDist p (ENNReal.ofReal R) := by
        ext x
        simp only [Set.mem_ofPred_eq, Metric.mem_closedEBall]
        change riemannianEDistOf gtilde p x ≤ ENNReal.ofReal R ↔
          riemannianEDistOf gtilde x p ≤ ENNReal.ofReal R
        rw [riemannianEDistOf_comm]
      rw [heq]
      exact @Metric.isClosed_closedEBall (cm1OpenDisk rb) instEM.toPseudoEMetricSpace p
        (ENNReal.ofReal R)
    set C : ℝ := hexh p + max R 0
    have hsub : {x : cm1OpenDisk rb | riemannianEDistOf gtilde p x ≤ ENNReal.ofReal R} ⊆
        {x : cm1OpenDisk rb | hexh x ≤ C} := by
      intro x hx
      have hlip := ofReal_abs_sub_le_riemannianEDistOf gtilde hexh hhexh_sm hbound p x
      have hle := hlip.trans hx
      have habs : |hexh p - hexh x| ≤ max R 0 := by
        have h1 : ENNReal.ofReal |hexh p - hexh x| ≤ ENNReal.ofReal (max R 0) :=
          hle.trans (ENNReal.ofReal_le_ofReal (le_max_left R 0))
        exact (ENNReal.ofReal_le_ofReal_iff (le_max_right R 0)).mp h1
      have := (abs_le.mp habs).1
      dsimp [C]; linarith only [this]
    have hsub_comp : IsCompact {x : cm1OpenDisk rb | hexh x ≤ C} := by
      let Kc : Set ℂ := {w : ℂ | Real.exp (-C / c0) ≤ b - (w.re ^ 2 + w.im ^ 2)}
      have hKc_sub : Kc ⊆ ball (0 : ℂ) rb := by
        intro w hw
        have h1 : 0 < b - (w.re ^ 2 + w.im ^ 2) := (Real.exp_pos _).trans_le hw
        have h2 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [h2] at h1
        rw [mem_ball_zero_iff]
        nlinarith only [h1, hrb_pos, norm_nonneg w]
      have hKc_closed : IsClosed Kc :=
        isClosed_le continuous_const
          (continuous_const.sub ((Complex.continuous_re.pow 2).add (Complex.continuous_im.pow 2)))
      have hKc_comp : IsCompact Kc :=
        (isCompact_closedBall (0 : ℂ) rb).of_isClosed_subset hKc_closed
          (hKc_sub.trans ball_subset_closedBall)
      have hpre : IsCompact ((Subtype.val : cm1OpenDisk rb → ℂ) ⁻¹' Kc) :=
        Topology.IsInducing.subtypeVal.isCompact_preimage' hKc_comp
          (by rw [Subtype.range_coe]; exact hKc_sub)
      convert hpre using 1
      ext x
      change -c0 * Real.log (b - (x.1.re ^ 2 + x.1.im ^ 2)) ≤ C ↔
        Real.exp (-C / c0) ≤ b - (x.1.re ^ 2 + x.1.im ^ 2)
      rw [← Real.le_log_iff_exp_le (hb_sub_pos x), div_le_iff₀ hc0_pos]
      constructor <;> intro h <;> nlinarith only [h, hc0_pos]
    exact hsub_comp.of_isClosed_subset hclosed hsub
  -- 4. Global cut-locus-free injectivity on `cm1OpenDisk rb`
  have hinj : ∀ (p : cm1OpenDisk rb) (R : ℝ), 0 < R →
      InjOn (framedExpMap gtilde p) (ball (0 : ℂ) R) := by
    intro p R hR
    have _ : LocallyCompactSpace (cm1OpenDisk rb) := isOpen_ball.locallyCompactSpace
    have _ : SigmaCompactSpace (cm1OpenDisk rb) := inferInstance
    have _ : PreconnectedSpace (cm1OpenDisk rb) :=
      Subtype.preconnectedSpace (convex_ball (0 : ℂ) rb).isPreconnected
    exact disk_cut_locus_free_local_global_disk gtilde p (le_rfl : R ≤ R)
      (hcompact p R) hgt_nonpos (cm1OpenDiskHomeomorphUnitBall hrb_pos)
  exact ⟨gtilde, hagree, hgt_nonpos, hcompact, hinj⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_conformal_bilinear_curvature
#print axioms TwoAxisHelicoid.cm1DiskRadialFactor_laplacian_nonneg
#print axioms TwoAxisHelicoid.cm1_conformal_openDisk_gaussian
#print axioms TwoAxisHelicoid.cm1_conformal_disk_complete_nonpositive
