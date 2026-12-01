import TwoAxisHelicoid.TubeTIPolarJet
import TwoAxisHelicoid.MinimalSurfaceReparametrization

/-!
# Polar calculus for the sheet height

For `D : ℂ → ℝ` analytic at `l = R e^{iΘ}` and `D̄ = D ∘ branchPolar`, with `e = e^{iΘ}`,
`D' = fderiv D l` and `B = fderiv (fderiv D) l`:
* `∂_R D̄ = D' e` and `∂_Θ D̄ = D' (l i)`;
* `∂_R² D̄ = B e e`, `∂_R ∂_Θ D̄ = B e (l i) + D' (e i)`, and `∂_Θ² D̄ = B (l i) (l i) − D' l`.

Consequences:
* `polar_laplacian`, the polar Laplacian identity
  `R² (B 1 1 + B i i) = R² ∂_R² D̄ + R ∂_R D̄ + ∂_Θ² D̄`;
* `clm_norm_le_of_unit` and `polar_cartesian_bounds`, operator-norm bounds of `D'` and `B` by the
  polar partials.

**Clash-free copy (2026-11-29, batch 15).** This module is a verbatim copy of
TwoAxisHelicoid/TubeBranchPolarCalculus.lean in the namespace `TwoAxisHelicoid.TI`. The original chain declares
`TwoAxisHelicoid.radialPartial`, which clashes with TwoAxisHelicoid/PolarLengthCalculus.lean, a dependency of
TwoAxisHelicoid/TubeStableDisk.lean and TwoAxisHelicoid/ConformalDomainRegularLocus.lean. So the original chain
cannot be imported together with the F6 Morrey-disk API. Use this `TwoAxisHelicoid.TI` chain instead.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.TI
open Complex Set Metric Filter Topology InnerProductSpace
open scoped Topology NNReal ComplexConjugate

theorem branchPolar_radial_hasDerivAt (R Θ : ℝ) :
    HasDerivAt (fun t : ℝ => branchPolar t Θ) (exp ((Θ : ℂ) * I)) R := by
  have base := (hasDerivAt_id R).ofReal_comp.mul_const (exp ((Θ : ℂ) * I))
  exact base.congr_deriv (by simp)

theorem polar_radial_eq {D : ℂ → ℝ} {p : ℝ × ℝ}
    (hD : DifferentiableAt ℝ D (branchPolar p.1 p.2)) :
    radialPartial (fun q : ℝ × ℝ => D (branchPolar q.1 q.2)) p =
      fderiv ℝ D (branchPolar p.1 p.2) (exp ((p.2 : ℂ) * I)) := by
  have diff : DifferentiableAt ℝ (fun q : ℝ × ℝ => D (branchPolar q.1 q.2)) p :=
    DifferentiableAt.comp (f := fun q : ℝ × ℝ => branchPolar q.1 q.2) p hD
      (branchPolar_analyticAt p).differentiableAt
  have h1 := radial_hasDerivAt diff
  have h2 : HasDerivAt (fun t => D (branchPolar t p.2))
      (fderiv ℝ D (branchPolar p.1 p.2) (exp ((p.2 : ℂ) * I))) p.1 :=
    hD.hasFDerivAt.comp_hasDerivAt_of_eq p.1 (branchPolar_radial_hasDerivAt p.1 p.2) rfl
  exact h1.unique h2

theorem polar_angular_eq {D : ℂ → ℝ} {p : ℝ × ℝ}
    (hD : DifferentiableAt ℝ D (branchPolar p.1 p.2)) :
    angularPartial (fun q : ℝ × ℝ => D (branchPolar q.1 q.2)) p =
      fderiv ℝ D (branchPolar p.1 p.2) (branchPolar p.1 p.2 * I) := by
  have diff : DifferentiableAt ℝ (fun q : ℝ × ℝ => D (branchPolar q.1 q.2)) p :=
    DifferentiableAt.comp (f := fun q : ℝ × ℝ => branchPolar q.1 q.2) p hD
      (branchPolar_analyticAt p).differentiableAt
  have h1 := angular_hasDerivAt diff
  have h2 : HasDerivAt (fun t => D (branchPolar p.1 t))
      (fderiv ℝ D (branchPolar p.1 p.2) (branchPolar p.1 p.2 * I)) p.2 :=
    hD.hasFDerivAt.comp_hasDerivAt_of_eq p.2 (branchPolar_hasDerivAt p.1 p.2) rfl
  exact h1.unique h2

/-- **Polar partials up to second order.** -/
theorem polar_second_partials {D : ℂ → ℝ} {R Θ : ℝ}
    (analytic : AnalyticAt ℝ D (branchPolar R Θ)) :
    radialPartial (radialPartial (fun q : ℝ × ℝ => D (branchPolar q.1 q.2))) (R, Θ) =
        fderiv ℝ (fderiv ℝ D) (branchPolar R Θ) (exp ((Θ : ℂ) * I)) (exp ((Θ : ℂ) * I)) ∧
      radialPartial (angularPartial (fun q : ℝ × ℝ => D (branchPolar q.1 q.2))) (R, Θ) =
        fderiv ℝ (fderiv ℝ D) (branchPolar R Θ) (exp ((Θ : ℂ) * I)) (branchPolar R Θ * I) +
          fderiv ℝ D (branchPolar R Θ) (exp ((Θ : ℂ) * I) * I) ∧
      angularPartial (angularPartial (fun q : ℝ × ℝ => D (branchPolar q.1 q.2))) (R, Θ) =
        fderiv ℝ (fderiv ℝ D) (branchPolar R Θ) (branchPolar R Θ * I) (branchPolar R Θ * I) -
          fderiv ℝ D (branchPolar R Θ) (branchPolar R Θ) := by
  set p₀ : ℝ × ℝ := (R, Θ) with hp₀
  have nearAn : ∀ᶠ q in 𝓝 p₀, AnalyticAt ℝ D (branchPolar q.1 q.2) :=
    ((branchPolar_analyticAt p₀).continuousAt.eventually analytic.eventually_analyticAt)
  have hB : HasFDerivAt (fderiv ℝ D) (fderiv ℝ (fderiv ℝ D) (branchPolar R Θ)) (branchPolar R Θ) :=
    analytic.fderiv.differentiableAt.hasFDerivAt
  -- the first partials near `p₀`
  have radialNear : radialPartial (fun q : ℝ × ℝ => D (branchPolar q.1 q.2)) =ᶠ[𝓝 p₀]
      fun q => fderiv ℝ D (branchPolar q.1 q.2) (exp ((q.2 : ℂ) * I)) := by
    filter_upwards [nearAn] with q hq
    exact polar_radial_eq hq.differentiableAt
  have angularNear : angularPartial (fun q : ℝ × ℝ => D (branchPolar q.1 q.2)) =ᶠ[𝓝 p₀]
      fun q => fderiv ℝ D (branchPolar q.1 q.2) (branchPolar q.1 q.2 * I) := by
    filter_upwards [nearAn] with q hq
    exact polar_angular_eq hq.differentiableAt
  -- the curves along which we differentiate
  have curveR : HasDerivAt (fun t => fderiv ℝ D (branchPolar t Θ))
      (fderiv ℝ (fderiv ℝ D) (branchPolar R Θ) (exp ((Θ : ℂ) * I))) R :=
    hB.comp_hasDerivAt_of_eq R (branchPolar_radial_hasDerivAt R Θ) rfl
  have curveΘ : HasDerivAt (fun t => fderiv ℝ D (branchPolar R t))
      (fderiv ℝ (fderiv ℝ D) (branchPolar R Θ) (branchPolar R Θ * I)) Θ :=
    hB.comp_hasDerivAt_of_eq Θ (branchPolar_hasDerivAt R Θ) rfl
  -- differentiability of the first partials as functions of `q`
  have diffC : DifferentiableAt ℝ (fun q : ℝ × ℝ => fderiv ℝ D (branchPolar q.1 q.2)) p₀ :=
    DifferentiableAt.comp (f := fun q : ℝ × ℝ => branchPolar q.1 q.2) p₀
      analytic.fderiv.differentiableAt (branchPolar_analyticAt p₀).differentiableAt
  have diffE : DifferentiableAt ℝ (fun q : ℝ × ℝ => exp ((q.2 : ℂ) * I)) p₀ := by
    have inner : DifferentiableAt ℝ (fun q : ℝ × ℝ => (q.2 : ℂ) * I) p₀ :=
      ((Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).differentiableAt).mul_const I
    exact inner.cexp
  have diffL : DifferentiableAt ℝ (fun q : ℝ × ℝ => branchPolar q.1 q.2 * I) p₀ :=
    (branchPolar_analyticAt p₀).differentiableAt.mul_const I
  have diffRad : DifferentiableAt ℝ
      (fun q : ℝ × ℝ => fderiv ℝ D (branchPolar q.1 q.2) (exp ((q.2 : ℂ) * I))) p₀ :=
    diffC.clm_apply diffE
  have diffAng : DifferentiableAt ℝ
      (fun q : ℝ × ℝ => fderiv ℝ D (branchPolar q.1 q.2) (branchPolar q.1 q.2 * I)) p₀ :=
    diffC.clm_apply diffL
  refine ⟨?_, ?_, ?_⟩
  · have step : radialPartial (radialPartial (fun q : ℝ × ℝ => D (branchPolar q.1 q.2))) p₀ =
        radialPartial (fun q => fderiv ℝ D (branchPolar q.1 q.2) (exp ((q.2 : ℂ) * I))) p₀ := by
      show fderiv ℝ _ p₀ ((1 : ℝ), (0 : ℝ)) = fderiv ℝ _ p₀ ((1 : ℝ), (0 : ℝ))
      rw [radialNear.fderiv_eq]
    rw [step]
    have h1 := radial_hasDerivAt diffRad
    have h2 : HasDerivAt (fun t => fderiv ℝ D (branchPolar t Θ) (exp ((Θ : ℂ) * I)))
        (fderiv ℝ (fderiv ℝ D) (branchPolar R Θ) (exp ((Θ : ℂ) * I)) (exp ((Θ : ℂ) * I))) R := by
      have := curveR.clm_apply (hasDerivAt_const R (exp ((Θ : ℂ) * I)))
      simpa using this
    exact h1.unique h2
  · have step : radialPartial (angularPartial (fun q : ℝ × ℝ => D (branchPolar q.1 q.2))) p₀ =
        radialPartial (fun q => fderiv ℝ D (branchPolar q.1 q.2) (branchPolar q.1 q.2 * I)) p₀ := by
      show fderiv ℝ _ p₀ ((1 : ℝ), (0 : ℝ)) = fderiv ℝ _ p₀ ((1 : ℝ), (0 : ℝ))
      rw [angularNear.fderiv_eq]
    rw [step]
    have h1 := radial_hasDerivAt diffAng
    have h2 : HasDerivAt (fun t => fderiv ℝ D (branchPolar t Θ) (branchPolar t Θ * I))
        (fderiv ℝ (fderiv ℝ D) (branchPolar R Θ) (exp ((Θ : ℂ) * I)) (branchPolar R Θ * I) +
          fderiv ℝ D (branchPolar R Θ) (exp ((Θ : ℂ) * I) * I)) R :=
      curveR.clm_apply ((branchPolar_radial_hasDerivAt R Θ).mul_const I)
    exact h1.unique h2
  · have step : angularPartial (angularPartial (fun q : ℝ × ℝ => D (branchPolar q.1 q.2))) p₀ =
        angularPartial (fun q => fderiv ℝ D (branchPolar q.1 q.2) (branchPolar q.1 q.2 * I)) p₀ := by
      show fderiv ℝ _ p₀ ((0 : ℝ), (1 : ℝ)) = fderiv ℝ _ p₀ ((0 : ℝ), (1 : ℝ))
      rw [angularNear.fderiv_eq]
    rw [step]
    have h1 := angular_hasDerivAt diffAng
    have h2 : HasDerivAt (fun t => fderiv ℝ D (branchPolar R t) (branchPolar R t * I))
        (fderiv ℝ (fderiv ℝ D) (branchPolar R Θ) (branchPolar R Θ * I) (branchPolar R Θ * I) +
          fderiv ℝ D (branchPolar R Θ) (branchPolar R Θ * I * I)) Θ :=
      curveΘ.clm_apply ((branchPolar_hasDerivAt R Θ).mul_const I)
    rw [h1.unique h2]
    have e : branchPolar R Θ * I * I = -branchPolar R Θ := by
      rw [mul_assoc, Complex.I_mul_I, mul_neg_one]
    rw [e, map_neg, sub_eq_add_neg]

/-- **The polar Laplacian identity.** -/
theorem polar_laplacian {D : ℂ → ℝ} {R Θ : ℝ} (analytic : AnalyticAt ℝ D (branchPolar R Θ)) :
    R ^ 2 * (fderiv ℝ (fderiv ℝ D) (branchPolar R Θ) 1 1 +
        fderiv ℝ (fderiv ℝ D) (branchPolar R Θ) I I) =
      R ^ 2 * radialPartial (radialPartial (fun q : ℝ × ℝ => D (branchPolar q.1 q.2))) (R, Θ) +
        R * radialPartial (fun q : ℝ × ℝ => D (branchPolar q.1 q.2)) (R, Θ) +
        angularPartial (angularPartial (fun q : ℝ × ℝ => D (branchPolar q.1 q.2))) (R, Θ) := by
  obtain ⟨hRR, -, hΘΘ⟩ := polar_second_partials analytic
  rw [hRR, hΘΘ, polar_radial_eq (p := (R, Θ)) analytic.differentiableAt]
  set B := fderiv ℝ (fderiv ℝ D) (branchPolar R Θ) with hB
  set D' := fderiv ℝ D (branchPolar R Θ) with hD'
  set e := exp ((Θ : ℂ) * I) with he
  have sym : B I 1 = B 1 I :=
    ((analytic.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)).eq I 1
  have lval : branchPolar R Θ = (R : ℂ) * e := rfl
  have smulR : (R : ℂ) * e = R • e := (Complex.real_smul).symm
  have D'l : D' (branchPolar R Θ) = R * D' e := by
    rw [lval, smulR, map_smul, smul_eq_mul]
  have Bl : B (branchPolar R Θ) (branchPolar R Θ) = R ^ 2 * B e e := by
    rw [lval, smulR, show B (R • e) = R • B e from map_smul B R e]
    simp only [FunLike.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul]
    ring
  have trace : ∀ v : ℂ, B v v + B (v * I) (v * I) = (v.re ^ 2 + v.im ^ 2) * (B 1 1 + B I I) := by
    intro v
    rw [symmetric_complex_plane_bilinear_expansion B sym v v,
      symmetric_complex_plane_bilinear_expansion B sym (v * I) (v * I)]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, smul_eq_mul]
    ring
  have normsq : (branchPolar R Θ).re ^ 2 + (branchPolar R Θ).im ^ 2 = R ^ 2 := by
    have h := branchPolar_norm_abs R Θ
    have h2 : ‖branchPolar R Θ‖ ^ 2 = (branchPolar R Θ).re ^ 2 + (branchPolar R Θ).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [← h2, h, sq_abs]
  have key := trace (branchPolar R Θ)
  rw [normsq, Bl] at key
  rw [D'l]
  linarith

/-- The norm of a real-linear map on `ℂ` is controlled by its values on an orthonormal pair. -/
theorem clm_norm_le_of_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℂ →L[ℝ] E) {e : ℂ} (he : ‖e‖ = 1) : ‖L‖ ≤ ‖L e‖ + ‖L (e * I)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound L (by positivity) fun v => ?_
  set w := conj e * v with hw
  have ee : e * conj e = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he]
    norm_num
  have decomp : v = w.re • e + w.im • (e * I) := by
    rw [Complex.real_smul, Complex.real_smul]
    have : (w.re : ℂ) * e + (w.im : ℂ) * (e * I) = e * ((w.re : ℂ) + (w.im : ℂ) * I) := by ring
    rw [this, Complex.re_add_im, hw, ← mul_assoc, ee, one_mul]
  have normw : ‖w‖ = ‖v‖ := by
    rw [hw, norm_mul, Complex.norm_conj, he, one_mul]
  calc ‖L v‖ = ‖w.re • L e + w.im • L (e * I)‖ := by
        conv_lhs => rw [decomp]
        rw [map_add, map_smul, map_smul]
    _ ≤ ‖w.re • L e‖ + ‖w.im • L (e * I)‖ := norm_add_le _ _
    _ = |w.re| * ‖L e‖ + |w.im| * ‖L (e * I)‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖w‖ * ‖L e‖ + ‖w‖ * ‖L (e * I)‖ := by
        gcongr
        · exact Complex.abs_re_le_norm w
        · exact Complex.abs_im_le_norm w
    _ = (‖L e‖ + ‖L (e * I)‖) * ‖v‖ := by rw [normw]; ring

/-- **Cartesian derivative norms from polar partials** at `l = R e^{iΘ}`, `R > 0`. -/
theorem polar_cartesian_bounds {D : ℂ → ℝ} {R Θ : ℝ} (positive : 0 < R)
    (analytic : AnalyticAt ℝ D (branchPolar R Θ)) :
    ‖fderiv ℝ D (branchPolar R Θ)‖ ≤
        |radialPartial (fun q : ℝ × ℝ => D (branchPolar q.1 q.2)) (R, Θ)| +
          |angularPartial (fun q : ℝ × ℝ => D (branchPolar q.1 q.2)) (R, Θ)| / R ∧
      ‖fderiv ℝ (fderiv ℝ D) (branchPolar R Θ)‖ ≤
        |radialPartial (radialPartial (fun q : ℝ × ℝ => D (branchPolar q.1 q.2))) (R, Θ)| +
          2 * ((|radialPartial (angularPartial (fun q : ℝ × ℝ => D (branchPolar q.1 q.2))) (R, Θ)| +
            |angularPartial (fun q : ℝ × ℝ => D (branchPolar q.1 q.2)) (R, Θ)| / R) / R) +
          (|angularPartial (angularPartial (fun q : ℝ × ℝ => D (branchPolar q.1 q.2))) (R, Θ)| +
            R * |radialPartial (fun q : ℝ × ℝ => D (branchPolar q.1 q.2)) (R, Θ)|) / R ^ 2 := by
  obtain ⟨hRR, hRΘ, hΘΘ⟩ := polar_second_partials analytic
  have hR := polar_radial_eq (p := (R, Θ)) analytic.differentiableAt
  have hΘ := polar_angular_eq (p := (R, Θ)) analytic.differentiableAt
  set B := fderiv ℝ (fderiv ℝ D) (branchPolar R Θ) with hB
  set D' := fderiv ℝ D (branchPolar R Θ) with hD'
  set e := exp ((Θ : ℂ) * I) with he
  have unit : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I Θ
  have sym : ∀ v w, B v w = B w v :=
    fun v w => ((analytic.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)).eq v w
  have lval : branchPolar R Θ = R • e := by
    change (R : ℂ) * e = R • e
    exact (Complex.real_smul).symm
  have Rne : R ≠ 0 := positive.ne'
  -- first derivatives
  have D'e : D' e = radialPartial (fun q : ℝ × ℝ => D (branchPolar q.1 q.2)) (R, Θ) := hR.symm
  have D'eI : D' (e * I) = angularPartial (fun q : ℝ × ℝ => D (branchPolar q.1 q.2)) (R, Θ) / R := by
    rw [hΘ, lval, smul_mul_assoc, map_smul, smul_eq_mul]
    field_simp
  refine ⟨?_, ?_⟩
  · have := clm_norm_le_of_unit D' unit
    rw [Real.norm_eq_abs, Real.norm_eq_abs, D'e, D'eI, abs_div, abs_of_pos positive] at this
    exact this
  · have bound := clm_norm_le_of_unit B unit
    have be := clm_norm_le_of_unit (B e) unit
    have beI := clm_norm_le_of_unit (B (e * I)) unit
    have Bee : B e e = radialPartial (radialPartial (fun q : ℝ × ℝ => D (branchPolar q.1 q.2))) (R, Θ) :=
      hRR.symm
    have BeeI : B e (e * I) =
        (radialPartial (angularPartial (fun q : ℝ × ℝ => D (branchPolar q.1 q.2))) (R, Θ) -
          D' (e * I)) / R := by
      rw [hRΘ, lval, smul_mul_assoc, map_smul, smul_eq_mul]
      field_simp
      ring
    have BeIeI : B (e * I) (e * I) =
        (angularPartial (angularPartial (fun q : ℝ × ℝ => D (branchPolar q.1 q.2))) (R, Θ) +
          D' (branchPolar R Θ)) / R ^ 2 := by
      rw [hΘΘ, lval, smul_mul_assoc, show B (R • (e * I)) = R • B (e * I) from map_smul B R _]
      simp only [FunLike.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul]
      field_simp
      ring
    have D'l : D' (branchPolar R Θ) = R * radialPartial (fun q : ℝ × ℝ => D (branchPolar q.1 q.2)) (R, Θ) := by
      rw [lval, map_smul, smul_eq_mul, D'e]
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at be beI
    rw [sym (e * I) e] at beI
    rw [Bee, BeeI] at be
    rw [BeeI, BeIeI, D'l] at beI
    set a := radialPartial (fun q : ℝ × ℝ => D (branchPolar q.1 q.2)) (R, Θ)
    set b := angularPartial (fun q : ℝ × ℝ => D (branchPolar q.1 q.2)) (R, Θ)
    set c := radialPartial (radialPartial (fun q : ℝ × ℝ => D (branchPolar q.1 q.2))) (R, Θ)
    set f := radialPartial (angularPartial (fun q : ℝ × ℝ => D (branchPolar q.1 q.2))) (R, Θ)
    set d := angularPartial (angularPartial (fun q : ℝ × ℝ => D (branchPolar q.1 q.2))) (R, Θ)
    rw [D'eI] at be beI
    have t1 : |(f - b / R) / R| ≤ (|f| + |b| / R) / R := by
      rw [abs_div, abs_of_pos positive]
      gcongr
      calc |f - b / R| ≤ |f| + |b / R| := abs_sub _ _
        _ = |f| + |b| / R := by rw [abs_div, abs_of_pos positive]
    have t2 : |(d + R * a) / R ^ 2| ≤ (|d| + R * |a|) / R ^ 2 := by
      rw [abs_div, abs_of_pos (pow_pos positive 2)]
      gcongr
      calc |d + R * a| ≤ |d| + |R * a| := abs_add_le _ _
        _ = |d| + R * |a| := by rw [abs_mul, abs_of_pos positive]
    linarith

end TwoAxisHelicoid.TI

#print axioms TwoAxisHelicoid.TI.polar_second_partials
#print axioms TwoAxisHelicoid.TI.polar_laplacian
#print axioms TwoAxisHelicoid.TI.polar_cartesian_bounds
