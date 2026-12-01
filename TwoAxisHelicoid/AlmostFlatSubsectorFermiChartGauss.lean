import TwoAxisHelicoid.AlmostFlatSubsectorFermiChartRay
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Comparison.Variation.Curve.SpeedDerivative

/-!
# CM I §II.1, Package A11: the Gauss lemma along a curve

For the Fermi map `Φ(t + s i) = exp_{γ(s)} (t ν(s))`,
`g(∂_tΦ, ∂_sΦ) = 0` on the whole Fermi domain.

Proof (the first-variation argument of the vendored `intrinsic_gauss`, along
a curve instead of at a point): `∂_t g(∂_tΦ, ∂_sΦ) = g(D_t∂_tΦ, ∂_sΦ) +
g(∂_tΦ, D_t∂_sΦ) = 0 + g(∂_tΦ, D_s∂_tΦ) = ½ ∂_s g(∂_tΦ, ∂_tΦ) = 0`, since the
rays are unit-speed geodesics; at `t = 0` the value is `g(ν, γ') = 0`.
The vendored symmetry lemma `commute_ds_dt_intrinsic` needs a globally smooth
variation, so near each point the Fermi map is composed with a smooth squashing
of the parameters that is the identity near the point.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric
open scoped Manifold ContDiff Topology ENNReal NNReal TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- A smooth function that is the identity on `(-ε, ε)` with values in `(-2ε, 2ε)`. -/
theorem almost_flat_fermi_chart_squash {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ x, |τ x| < 2 * ε) ∧ ∀ x, |x| < ε → τ x = x := by
  let χ : ContDiffBump (0 : ℝ) := ⟨ε, 2 * ε, hε, by linarith⟩
  refine ⟨fun x => x * χ x, contDiff_id.mul χ.contDiff, ?_, ?_⟩
  · intro x
    by_cases hx : |x| < 2 * ε
    · have h1 : χ x ≤ 1 := χ.le_one
      have h0 : 0 ≤ χ x := χ.nonneg
      show |x * χ x| < 2 * ε
      rw [abs_mul, abs_of_nonneg h0]
      calc |x| * χ x ≤ |x| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg x)
        _ < 2 * ε := by rw [mul_one]; exact hx
    · have hzero : χ x = 0 := χ.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero]
        exact not_lt.mp hx)
      show |x * χ x| < 2 * ε
      rw [hzero, mul_zero, abs_zero]
      linarith
  · intro x hx
    have hone : χ x = 1 := χ.one_of_mem_closedBall (by
      rw [mem_closedBall, Real.dist_eq, sub_zero]
      exact hx.le)
    show x * χ x = x
    rw [hone, mul_one]

theorem almost_flat_fermi_chart_parameter_smul (a b : ℝ) :
    polarParameterCLM (a, b) = a • (1 : ℂ) + b • I := by
  rw [polarParameterCLM_apply, Complex.real_smul, Complex.real_smul, mul_one]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]

/-- The metric is a function of the base point and two vectors of `ℂ`. -/
theorem almost_flat_fermi_chart_inner_congr3 (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {x y : M} {a a' b b' : ℂ} (same : x = y) (first : a = a') (second : b = b') :
    g.inner x a b = g.inner y a' b' := by
  subst same first second
  rfl

omit [IsManifold 𝓘(ℝ,ℂ) ∞ M] in
/-- The `s`-derivative of a map of the strip along a shifted vertical line. -/
theorem almost_flat_fermi_chart_lateral_shift_mfderiv {F : ℂ → M} {t s : ℝ}
    (hF : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F (polarParameterCLM (t, s))) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun u => F (polarParameterCLM (t, s + u))) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F (polarParameterCLM (t, s)) I := by
  have hderiv : HasDerivAt (fun u : ℝ => polarParameterCLM (t, s + u)) I 0 := by
    have h := (((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).const_add (s : ℂ)).mul_const I).const_add
      (t : ℂ)
    have h' : HasDerivAt (fun u : ℝ => (t : ℂ) + ((s : ℂ) + (u : ℂ)) * I) I 0 := by
      convert h using 1
      · funext u
        rw [Complex.ofRealCLM_apply]
      · rw [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul]
    convert h' using 1
    funext u
    rw [polarParameterCLM_apply, Complex.ofReal_add]
  have hline : HasFDerivAt (fun u : ℝ => polarParameterCLM (t, s + u))
      ((1 : ℝ →L[ℝ] ℝ).smulRight I) 0 := hderiv.hasFDerivAt
  have inner : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun u : ℝ => polarParameterCLM (t, s + u)) 0 (1 : ℝ) =
      I := by
    rw [mfderiv_eq_fderiv, hline.fderiv]
    change (1 : ℝ) • I = I
    exact one_smul ℝ I
  have hcomp := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℂ)) (I'' := 𝓘(ℝ,ℂ))
    (f := fun u : ℝ => polarParameterCLM (t, s + u)) (g := F) (x := 0)
    (y := polarParameterCLM (t, s)) hF hline.differentiableAt.mdifferentiableAt
    (by simp only [add_zero]) (1 : ℝ)
  exact hcomp.trans (congrArg (fun a => mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F (polarParameterCLM (t, s)) a)
    inner)

variable [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

omit [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] in
/-- Near each point of the Fermi domain, the Fermi map is a globally smooth
variation after a squashing of the parameters. -/
theorem almost_flat_fermi_chart_variation (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (smoothν : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ).tangent ∞ ν)
    {t₀ s₀ : ℝ} (hz : polarParameterCLM (t₀, s₀) ∈ almostFlatFermiChartDomain g ν) :
    ∃ (F : ℝ → ℝ → M) (ε : ℝ), 0 < ε ∧ Variation.IsSmoothVariation (I := 𝓘(ℝ,ℂ)) F ∧
      ∀ s t, |s| < ε → |t - t₀| < ε →
        F s t = almostFlatFermiMap g ν (polarParameterCLM (t, s₀ + s)) ∧
          polarParameterCLM (t, s₀ + s) ∈ almostFlatFermiChartDomain g ν := by
  obtain ⟨r, hr, ball⟩ :=
    Metric.isOpen_iff.mp (almost_flat_fermi_chart_domain_open g smoothν) _ hz
  obtain ⟨τ, smoothτ, boundτ, idτ⟩ := almost_flat_fermi_chart_squash (ε := r / 5) (by positivity)
  let σ : ℝ × ℝ → ℂ := fun p => polarParameterCLM (t₀ + τ (p.2 - t₀), s₀ + τ p.1)
  have inside (a b : ℝ) (ha : |a| < 2 * (r / 5)) (hb : |b| < 2 * (r / 5)) :
      polarParameterCLM (t₀ + a, s₀ + b) ∈ almostFlatFermiChartDomain g ν := by
    apply ball
    rw [mem_ball, dist_eq_norm]
    have e : polarParameterCLM (t₀ + a, s₀ + b) - polarParameterCLM (t₀, s₀) =
        polarParameterCLM (a, b) := by
      rw [← map_sub, Prod.mk_sub_mk, add_sub_cancel_left, add_sub_cancel_left]
    rw [e]
    calc ‖polarParameterCLM (a, b)‖ ≤
          |(polarParameterCLM (a, b)).re| + |(polarParameterCLM (a, b)).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = |a| + |b| := by rw [polarParameterCLM_re, polarParameterCLM_im]
      _ < r := by linarith
  have hσ : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℂ) ∞ σ := by
    have hA : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ (fun p : ℝ × ℝ => t₀ + τ (p.2 - t₀)) :=
      (contDiff_const.add (smoothτ.comp (contDiff_id.sub contDiff_const))).contMDiff.comp
        contMDiff_snd
    have hB : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ (fun p : ℝ × ℝ => s₀ + τ p.1) :=
      (contDiff_const.add smoothτ).contMDiff.comp contMDiff_fst
    have hone : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℂ) ∞ (fun _ : ℝ × ℝ => (1 : ℂ)) :=
      contMDiff_const
    have hI : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℂ) ∞ (fun _ : ℝ × ℝ => I) := contMDiff_const
    have hsum := (hA.smul hone).add (hB.smul hI)
    convert hsum using 1
    funext p
    exact almost_flat_fermi_chart_parameter_smul _ _
  refine ⟨fun s t => almostFlatFermiMap g ν (σ (s, t)), r / 5, by positivity, ?_, ?_⟩
  · exact ((almost_flat_fermi_chart_smooth g smoothν).comp_contMDiff hσ
      (fun p => inside _ _ (boundτ _) (boundτ _))).of_le ENat.LEInfty.out
  · intro s t hs ht
    have e1 : τ s = s := idτ s hs
    have e2 : τ (t - t₀) = t - t₀ := idτ _ ht
    have e3 : t₀ + (t - t₀) = t := by ring
    have point : σ (s, t) = polarParameterCLM (t, s₀ + s) := by
      show polarParameterCLM (t₀ + τ (t - t₀), s₀ + τ s) = _
      rw [e1, e2, e3]
    refine ⟨congrArg (almostFlatFermiMap g ν) point, ?_⟩
    rw [← point]
    exact inside _ _ (boundτ _) (boundτ _)

/-- The derivative form of the Gauss lemma along the curve. -/
theorem almost_flat_fermi_chart_gauss_hasDerivAt (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (smoothν : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ).tangent ∞ ν)
    (unit : ∀ s, g.inner (ν s).proj (ν s).snd (ν s).snd = 1) {t₀ s₀ : ℝ}
    (hz : polarParameterCLM (t₀, s₀) ∈ almostFlatFermiChartDomain g ν) :
    HasDerivAt (fun t : ℝ => g.inner (almostFlatFermiMap g ν (polarParameterCLM (t, s₀)))
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (almostFlatFermiMap g ν) (polarParameterCLM (t, s₀)) (1 : ℂ))
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (almostFlatFermiMap g ν) (polarParameterCLM (t, s₀)) I)) 0 t₀ := by
  obtain ⟨F, ε, hε, hF, key⟩ := almost_flat_fermi_chart_variation g smoothν hz
  have zeroε : |(0 : ℝ)| < ε := by rw [abs_zero]; exact hε
  have nearT (t : ℝ) (ht : t ∈ Ioo (t₀ - ε) (t₀ + ε)) : |t - t₀| < ε :=
    abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have nbhdT : Ioo (t₀ - ε) (t₀ + ε) ∈ 𝓝 t₀ :=
    Ioo_mem_nhds (by linarith) (by linarith)
  -- the central ray is a geodesic
  have ray0 : (fun t => F 0 t) =ᶠ[𝓝 t₀]
      (fun t => almostFlatFermiMap g ν (polarParameterCLM (t, s₀))) := by
    filter_upwards [nbhdT] with t ht
    rw [(key 0 t zeroε (nearT t ht)).1, add_zero]
  have geo : Geodesic.HasGeodesicEquationAt g (fun t => F 0 t) t₀ :=
    Geodesic.HasGeodesicEquationAt.congr_of_eventuallyEq_at ray0.eq_of_nhds ray0
      (almost_flat_fermi_chart_ray_geodesic g ν hz)
  have hincl : ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) (8 : ℕ) (fun t : ℝ => ((0 : ℝ), t)) :=
    contMDiff_const.prodMk contMDiff_id
  have hγ : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 2 (fun t => F 0 t) t₀ :=
    (((hF : ContMDiff _ _ _ _).comp hincl).contMDiffAt).of_le (by norm_num)
  -- the speed of the neighbouring rays is constant `1`
  have speed1 : ∀ᶠ s in 𝓝 (0 : ℝ), Variation.speedSq g F s t₀ = 1 := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε) hε] with s hs
    have hs' : |s| < ε := abs_lt.mpr hs
    have slice : (fun u => F s u) =ᶠ[𝓝 t₀]
        (fun u => almostFlatFermiMap g ν (polarParameterCLM (u, s₀ + s))) := by
      filter_upwards [nbhdT] with u hu
      exact (key s u hs' (nearT u hu)).1
    have here := key s t₀ hs' (by rw [sub_self]; exact zeroε)
    have unitRay := almost_flat_fermi_chart_ray_speed g smoothν unit here.2
    have dv := slice.mfderiv_eq (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℂ))
    unfold Variation.speedSq
    rw [dv]
    exact (almost_flat_fermi_chart_inner_congr g here.1 _ _).trans unitRay
  have hspeed := Variation.speedSq_hasDerivAt g F t₀ hF
  have hzero : HasDerivAt (fun s => Variation.speedSq g F s t₀) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq speed1
  have twice := hspeed.unique hzero
  -- metric compatibility along the central ray
  have hVdiff := Variation.velocityField_chartRep_differentiableAt F hF t₀
  have hWdiff := Variation.variationField_chartRep_differentiableAt F hF t₀
  have hmc := Variation.inner_deriv_at (n := 2) (by norm_num) g (fun v => F 0 v)
    (fun v => mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun u => F 0 u) v (1 : ℝ))
    (fun v => mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun u => F u v) 0 (1 : ℝ)) t₀ hγ hVdiff hWdiff
  have hDV : CovariantDerivativeAlong.covDerivAlong g (fun v => F 0 v)
      (fun v => mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun u => F 0 u) v (1 : ℝ)) t₀ = 0 :=
    CovariantDerivativeAlong.covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_C2
      g (fun v => F 0 v) t₀ hγ geo
  have hcomm := Variation.commute_ds_dt_intrinsic g F hF t₀
  have hφ : HasDerivAt (fun r => g.inner (F 0 r)
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun u => F 0 u) r (1 : ℝ))
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun u => F u r) 0 (1 : ℝ))) 0 t₀ := by
    refine hmc.congr_deriv ?_
    rw [hDV, ← hcomm, g.symm (F 0 t₀) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun u => F 0 u) t₀ (1 : ℝ))]
    simp only [map_zero, zero_apply, zero_add]
    linarith
  -- transfer back to the Fermi map
  have transfer : (fun t : ℝ => g.inner (almostFlatFermiMap g ν (polarParameterCLM (t, s₀)))
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (almostFlatFermiMap g ν) (polarParameterCLM (t, s₀)) (1 : ℂ))
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (almostFlatFermiMap g ν) (polarParameterCLM (t, s₀)) I)) =ᶠ[𝓝 t₀]
      (fun r => g.inner (F 0 r)
        (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun u => F 0 u) r (1 : ℝ))
        (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun u => F u r) 0 (1 : ℝ))) := by
    filter_upwards [nbhdT] with r hr
    have here := key 0 r zeroε (nearT r hr)
    have hpt : F 0 r = almostFlatFermiMap g ν (polarParameterCLM (r, s₀)) := by
      rw [here.1, add_zero]
    have hDr : polarParameterCLM (r, s₀) ∈ almostFlatFermiChartDomain g ν := by
      have h := here.2
      rwa [add_zero] at h
    have hΦr := (almost_flat_fermi_chart_mdifferentiableAt g smoothν hDr).mdifferentiableAt
      (by simp)
    have evV : (fun u => F 0 u) =ᶠ[𝓝 r]
        (fun u => almostFlatFermiMap g ν (polarParameterCLM (u, s₀))) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with u hu
      rw [(key 0 u zeroε (nearT u hu)).1, add_zero]
    have evW : (fun u => F u r) =ᶠ[𝓝 (0 : ℝ)]
        (fun u => almostFlatFermiMap g ν (polarParameterCLM (r, s₀ + u))) := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε) hε] with u hu
      exact (key u r (abs_lt.mpr hu) (nearT r hr)).1
    have hV : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun u => F 0 u) r (1 : ℝ) =
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (almostFlatFermiMap g ν) (polarParameterCLM (r, s₀)) (1 : ℂ) :=
      (DFunLike.congr_fun (evV.mfderiv_eq (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℂ))) (1 : ℝ)).trans
        (almost_flat_fermi_chart_radial_mfderiv hΦr)
    have hW : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun u => F u r) 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (almostFlatFermiMap g ν) (polarParameterCLM (r, s₀)) I :=
      (DFunLike.congr_fun (evW.mfderiv_eq (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℂ))) (1 : ℝ)).trans
        (almost_flat_fermi_chart_lateral_shift_mfderiv hΦr)
    exact (almost_flat_fermi_chart_inner_congr3 g hpt hV hW).symm
  exact hφ.congr_of_eventuallyEq transfer

/-- **The Gauss lemma along the curve**: `g(∂_tΦ, ∂_sΦ) = 0` on the Fermi domain. -/
theorem almost_flat_fermi_chart_gauss (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (curve : AlmostFlatNormalCurve g ν) {t s : ℝ}
    (hz : polarParameterCLM (t, s) ∈ almostFlatFermiChartDomain g ν) :
    g.inner (almostFlatFermiMap g ν (polarParameterCLM (t, s)))
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (almostFlatFermiMap g ν) (polarParameterCLM (t, s)) (1 : ℂ))
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (almostFlatFermiMap g ν) (polarParameterCLM (t, s)) I) = 0 := by
  have constant := almost_flat_fermi_chart_eq_of_hasDerivAt_zero
    (f := fun τ : ℝ => g.inner (almostFlatFermiMap g ν (polarParameterCLM (τ, s)))
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (almostFlatFermiMap g ν) (polarParameterCLM (τ, s)) (1 : ℂ))
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (almostFlatFermiMap g ν) (polarParameterCLM (τ, s)) I))
    (a := 0) (b := t) (fun τ hτ => almost_flat_fermi_chart_gauss_hasDerivAt g curve.smooth
      curve.unit (almost_flat_fermi_chart_domain_uIcc g ν hz hτ))
  refine constant.trans ((almost_flat_fermi_chart_inner_congr3 g
    (almost_flat_fermi_chart_base g ν s) (almost_flat_fermi_chart_radial_base g curve.smooth s)
    (almost_flat_fermi_chart_lateral_base g curve.smooth s)).trans ?_)
  exact (g.symm _ _ _).trans (curve.normal s)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_squash
#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_lateral_shift_mfderiv
#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_variation
#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_gauss_hasDerivAt
#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_gauss
