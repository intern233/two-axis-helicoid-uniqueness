import TwoAxisHelicoid.CM2Lemma215BumpCore

/-!
# CM II Lemma 2.15, Part 2B: the small intrinsic bump family

Given a finite `2ρ'`-separated set `F ⊆ B_r(p)` covering `exp_p(D_r \ U)` and the local
normal-ball hypothesis `IsNormalIntrinsicBall g x (4 * ρ')` for `x ∈ B_r(p)`, this module
constructs the family of global `C¹` bumps `η : F → ℂ → ℝ` in exponential coordinates
(`cm2_intrinsic_bump_family`) satisfying every bump hypothesis of
`half_stable_decomposition_of_bumps` (`HalfStableCutoffAssembly.lean`), with overlap multiplicity
`≤ 22`, support area `≤ 12 π ρ'²`, and Dirichlet energy `≤ 300 π`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
section CM2Lemma215Bumps

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal NNReal TwoAxisHelicoid.PlateauOperators RealInnerProductSpace
open scoped Classical

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

private local instance cm2BumpsMeasurableSpace : MeasurableSpace M := borel M
private local instance cm2BumpsBorelSpace : BorelSpace M := ⟨rfl⟩

/-- Radial bump supported inside the target of a small normal chart `Φy`. -/
private def cm2SingleBump (Φy : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞) (ρ' : ℝ) (q : M) : ℝ :=
  if q ∈ Φy.target then cm2RadialBump ρ' (Φy.symm q) else 0

/-- Exponential pullback of `cm2SingleBump`, zero outside `ball 0 (r + 4 * ρ')`. -/
private def cm2ExpBump (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    (Φy : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞) (r ρ' : ℝ) (z : ℂ) : ℝ :=
  if z ∈ ball (0:ℂ) (r + 4 * ρ') then cm2SingleBump Φy ρ' (framedExpMap g p z) else 0

omit [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] in
/-- Metric pullback under a local transition `f₁ =ᶠ[𝓝 z] f₂ ∘ T`. -/
private theorem cm2_pullback_inner_comp
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {f₁ f₂ : ℂ → M} {T : ℂ → ℂ} {z : ℂ}
    (hf₂ : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f₂ (T z))
    (hT : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) T z)
    (hev : f₁ =ᶠ[𝓝 z] f₂ ∘ T) (u v : ℂ) :
    g.inner (f₁ z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f₁ z u) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f₁ z v) =
      g.inner (f₂ (T z))
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f₂ (T z) (fderiv ℝ T z u))
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f₂ (T z) (fderiv ℝ T z v)) := by
  have hcomp := mfderiv_comp z hf₂ hT
  have hderiv : ∀ w : ℂ,
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (f₂ ∘ T) z (show TangentSpace 𝓘(ℝ,ℂ) z from w) =
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f₂ (T z) (show TangentSpace 𝓘(ℝ,ℂ) (T z) from fderiv ℝ T z w) := by
    intro w
    have h : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (f₂ ∘ T) z (show TangentSpace 𝓘(ℝ,ℂ) z from w) =
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f₂ (T z)
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) T z (show TangentSpace 𝓘(ℝ,ℂ) z from w)) :=
      congrArg (fun L : TangentSpace 𝓘(ℝ,ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ,ℂ) ((f₂ ∘ T) z) =>
        L (show TangentSpace 𝓘(ℝ,ℂ) z from w)) hcomp
    have hTm : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) T z (show TangentSpace 𝓘(ℝ,ℂ) z from w) =
        (show TangentSpace 𝓘(ℝ,ℂ) (T z) from fderiv ℝ T z w) := by
      rw [mfderiv_eq_fderiv]; rfl
    rw [h, hTm]
  rw [hev.mfderiv_eq, hev.eq_of_nhds]
  have hcast :
      (tangentSpaceCast 𝓘(ℝ,ℂ) ((f₂ ∘ T) z) ((f₂ ∘ T) z) :
        TangentSpace 𝓘(ℝ,ℂ) ((f₂ ∘ T) z) →L[ℝ] TangentSpace 𝓘(ℝ,ℂ) ((f₂ ∘ T) z)) =
      ContinuousLinearMap.id ℝ _ := by
    ext w; rfl
  rw [hcast, ContinuousLinearMap.id_comp, hderiv u, hderiv v]
  rfl

omit [T2Space M] [SigmaCompactSpace M] in
/-- Pointwise Dirichlet energy bound for an exponential pullback of `cm2RadialBump ρ'`. -/
private theorem cm2_exp_bump_pointwise_energy
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p y : M)
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (hsymmB : ∀ z u v, b z u v = b z v u) (hposB : ∀ z v, v ≠ 0 → 0 < b z v v)
    (Φy : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    (hΦyCoe : (Φy : ℂ → M) = framedExpMap g y)
    {ρ' : ℝ} (hρ' : 0 < ρ')
    {z : ℂ} (hbz : b z = hadamardMetricCoefficients g p z)
    (hdomP : normalFrame g p z ∈ expDomain g p)
    (hxt : framedExpMap g p z ∈ Φy.target)
    (hdomY : normalFrame g y (Φy.symm (framedExpMap g p z)) ∈ expDomain g y)
    {η : ℂ → ℝ}
    (hevη : η =ᶠ[𝓝 z] fun q => cm2RadialBump ρ' (Φy.symm (framedExpMap g p q))) :
    planarCovectorEnergy b z (fderiv ℝ η z) ≤
      (25 / ρ' ^ 2) * metricCartesianAreaDensity b z := by
  let T : ℂ → ℂ := fun q => Φy.symm (framedExpMap g p q)
  let w : ℂ := T z
  have hcontExp : ContinuousAt (framedExpMap g p) z :=
    (contMDiffAt_framedExpMap g p hdomP).continuousAt
  have hmdExp : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g p) z :=
    (contMDiffAt_framedExpMap g p hdomP).mdifferentiableAt (by simp)
  have hmdSymm : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φy.symm : M → ℂ) (framedExpMap g p z) :=
    (Φy.contMDiffOn_invFun.contMDiffAt (Φy.open_target.mem_nhds hxt)).mdifferentiableAt (by simp)
  have hmdT : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) T z := hmdSymm.comp z hmdExp
  have hdiffT : DifferentiableAt ℝ T z := mdifferentiableAt_iff_differentiableAt.mp hmdT
  have hmdExpY : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g y) w :=
    (contMDiffAt_framedExpMap g y hdomY).mdifferentiableAt (by simp)
  have hevExp : framedExpMap g p =ᶠ[𝓝 z] framedExpMap g y ∘ T := by
    filter_upwards [hcontExp.preimage_mem_nhds (Φy.open_target.mem_nhds hxt)] with q hq
    change framedExpMap g p q = framedExpMap g y (Φy.symm (framedExpMap g p q))
    rw [← hΦyCoe]
    exact (Φy.toPartialEquiv.right_inv hq).symm
  have hisomT : ∀ u v : ℂ,
      b z u v = hadamardMetricCoefficients g y w (fderiv ℝ T z u) (fderiv ℝ T z v) := by
    intro u v
    rw [hbz]
    exact cm2_pullback_inner_comp g hmdExpY hmdT hevExp u v
  have hinjL : Injective (fderiv ℝ T z) := by
    intro u₁ u₂ hu
    by_contra hne
    have hsub : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
    have hpos := hposB z (u₁ - u₂) hsub
    rw [hisomT (u₁ - u₂) (u₁ - u₂), map_sub, hu, sub_self, map_zero] at hpos
    exact lt_irrefl 0 hpos
  let L : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ T z : ℂ →ₗ[ℝ] ℂ) hinjL).toContinuousLinearEquiv
  have hL : ∀ u : ℂ, L u = fderiv ℝ T z u := fun _ => rfl
  obtain ⟨c, hfc, hcb⟩ := cm2RadialBump_hasFDerivAt hρ' w
  let gradZ : ℂ := L.symm (c • w)
  have hLgrad : fderiv ℝ T z gradZ = c • w := by
    rw [← hL]; exact L.apply_symm_apply (c • w)
  have hpair : ∀ v : ℂ, b z gradZ v = fderiv ℝ η z v := by
    intro v
    rw [hisomT gradZ v, hLgrad]
    have hgauss : hadamardMetricCoefficients g y w (c • w) (fderiv ℝ T z v) =
        (c • innerSL ℝ w) (fderiv ℝ T z v) := by
      have hg : hadamardMetricCoefficients g y w w (fderiv ℝ T z v) = ⟪w, fderiv ℝ T z v⟫ :=
        gauss_lemma_framedExpMap g y (fderiv ℝ T z v) hdomY
      simp only [map_smul, _root_.smul_apply, smul_eq_mul, hg, innerSL_apply_apply]
    rw [hgauss, ← hfc.fderiv, hevη.fderiv_eq]
    have hcomp := hfc.comp z hdiffT.hasFDerivAt
    change fderiv ℝ (cm2RadialBump ρ') w (fderiv ℝ T z v) =
      fderiv ℝ (cm2RadialBump ρ' ∘ T) z v
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hfc.fderiv]
  rw [planarCovectorEnergy_eq_of_pairing hsymmB hposB hpair]
  have hself : b z gradZ gradZ = (c * ‖w‖) ^ 2 := by
    rw [hisomT gradZ gradZ, hLgrad]
    have hg : hadamardMetricCoefficients g y w w w = ⟪w, w⟫ :=
      gauss_lemma_framedExpMap g y w hdomY
    simp only [map_smul, _root_.smul_apply, smul_eq_mul, hg, real_inner_self_eq_norm_sq]
    ring
  rw [hself]
  have hsq : (c * ‖w‖) ^ 2 ≤ 25 / ρ' ^ 2 := by
    have h1 : (|c| * ‖w‖) ^ 2 ≤ (5 / ρ') ^ 2 := pow_le_pow_left₀ (by positivity) hcb 2
    have h2 : (c * ‖w‖) ^ 2 = (|c| * ‖w‖) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
    have h3 : (5 / ρ') ^ 2 = 25 / ρ' ^ 2 := by ring
    linarith
  exact mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)

omit [SigmaCompactSpace M] in
/-- Properties of a single intrinsic radial bump on `M`. -/
private theorem cm2_singleBump_properties [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (y : M) {ρ' : ℝ} (hρ' : 0 < ρ')
    (Φy : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    (hΦsrc : Φy.source = ball (0:ℂ) (4 * ρ'))
    (hΦcoe : (Φy : ℂ → M) = framedExpMap g y)
    (hΦtgt : Φy.target = {q | riemannianEDistOf g y q < ENNReal.ofReal (4 * ρ')})
    (normalY : IsNormalIntrinsicBall g y (4 * ρ')) :
    (∀ q, 0 ≤ cm2SingleBump Φy ρ' q ∧ cm2SingleBump Φy ρ' q ≤ 1) ∧
    (∀ q, riemannianEDistOf g y q < ENNReal.ofReal (9 / 4 * ρ') →
      cm2SingleBump Φy ρ' q = 1) ∧
    (∀ q, ENNReal.ofReal (11 / 4 * ρ') < riemannianEDistOf g y q →
      cm2SingleBump Φy ρ' q = 0) ∧
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) 1 (cm2SingleBump Φy ρ') := by
  have hbounds : ∀ q, 0 ≤ cm2SingleBump Φy ρ' q ∧ cm2SingleBump Φy ρ' q ≤ 1 := by
    intro q; dsimp only [cm2SingleBump]; split_ifs
    · exact cm2RadialBump_bounds ρ' _
    · norm_num
  have heq1 : ∀ q, riemannianEDistOf g y q < ENNReal.ofReal (9 / 4 * ρ') →
      cm2SingleBump Φy ρ' q = 1 := by
    intro q hq
    have ht : q ∈ Φy.target := by
      rw [hΦtgt]; exact lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal (by linarith))
    dsimp only [cm2SingleBump]; simp only [ht, ↓reduceIte]
    have hwsrc : Φy.symm q ∈ ball (0:ℂ) (4 * ρ') := hΦsrc ▸ Φy.map_target ht
    have hΦw : framedExpMap g y (Φy.symm q) = q := by
      rw [← hΦcoe]; exact Φy.toPartialEquiv.right_inv ht
    have hnorm : ‖Φy.symm q‖ < 9 / 4 * ρ' := by
      have hd := normalY.distance _ hwsrc
      rw [hΦw] at hd; rw [hd] at hq
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hq
    exact cm2RadialBump_eq_one hρ' hnorm.le
  have heq0 : ∀ q, ENNReal.ofReal (11 / 4 * ρ') < riemannianEDistOf g y q →
      cm2SingleBump Φy ρ' q = 0 := by
    intro q hq
    dsimp only [cm2SingleBump]; split_ifs with ht
    · have hwsrc : Φy.symm q ∈ ball (0:ℂ) (4 * ρ') := hΦsrc ▸ Φy.map_target ht
      have hΦw : framedExpMap g y (Φy.symm q) = q := by
        rw [← hΦcoe]; exact Φy.toPartialEquiv.right_inv ht
      have hnorm : 11 / 4 * ρ' ≤ ‖Φy.symm q‖ := by
        have hd := normalY.distance _ hwsrc
        rw [hΦw] at hd; rw [hd] at hq
        exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hq).le
      exact cm2RadialBump_eq_zero hρ' hnorm
    · rfl
  have hOpenFar : IsOpen {q | ENNReal.ofReal (11 / 4 * ρ') < riemannianEDistOf g y q} := by
    have hcompl : {q | ENNReal.ofReal (11 / 4 * ρ') < riemannianEDistOf g y q} =
        {q | riemannianEDistOf g y q ≤ ENNReal.ofReal (11 / 4 * ρ')}ᶜ := by
      ext q; simp [not_le]
    rw [hcompl]
    exact (intrinsic_surface_closed_ball_isClosed g y (by positivity)).isOpen_compl
  have hc1 : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) 1 (cm2SingleBump Φy ρ') := by
    intro q
    by_cases ht : q ∈ Φy.target
    · have hev : cm2SingleBump Φy ρ' =ᶠ[𝓝 q] fun x => cm2RadialBump ρ' (Φy.symm x) := by
        filter_upwards [Φy.open_target.mem_nhds ht] with x hx
        dsimp only [cm2SingleBump]; simp only [hx, ↓reduceIte]
      have hsymm : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) 1 (Φy.symm : M → ℂ) q :=
        (Φy.contMDiffOn_invFun.contMDiffAt (Φy.open_target.mem_nhds ht)).of_le (by simp)
      exact (((cm2RadialBump_c1 ρ').contMDiff.contMDiffAt.comp q hsymm).congr_of_eventuallyEq
        hev).contMDiffWithinAt
    · have hfar : ENNReal.ofReal (11 / 4 * ρ') < riemannianEDistOf g y q := by
        rw [hΦtgt] at ht
        have hge : ENNReal.ofReal (4 * ρ') ≤ riemannianEDistOf g y q := not_lt.mp ht
        exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)) hge
      have hev : cm2SingleBump Φy ρ' =ᶠ[𝓝 q] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (hOpenFar.mem_nhds hfar) fun x hx => heq0 x hx
      exact (contMDiffAt_const.congr_of_eventuallyEq hev).contMDiffWithinAt
  exact ⟨hbounds, heq1, heq0, hc1⟩

omit [SigmaCompactSpace M] in
/-- Smoothness, bounds, cover, and support containment of `cm2ExpBump`. -/
private theorem cm2_expBump_c1_and_tsupport [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p y : M) {r R_ext ρ' : ℝ}
    (hr : 0 < r) (hrExt : r ≤ R_ext) (hρ' : 0 < ρ') (hρ'r : 16 * ρ' ≤ r)
    (domainP : ∀ z ∈ ball (0:ℂ) (3 * R_ext), normalFrame g p z ∈ expDomain g p)
    (normalP : IsNormalIntrinsicBall g p (3 * R_ext))
    (hy : riemannianEDistOf g p y < ENNReal.ofReal r)
    (Φy : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    (hΦsrc : Φy.source = ball (0:ℂ) (4 * ρ'))
    (hΦcoe : (Φy : ℂ → M) = framedExpMap g y)
    (hΦtgt : Φy.target = {q | riemannianEDistOf g y q < ENNReal.ofReal (4 * ρ')})
    (normalY : IsNormalIntrinsicBall g y (4 * ρ')) :
    ContDiff ℝ 1 (cm2ExpBump g p Φy r ρ') ∧
    (∀ z, 0 ≤ cm2ExpBump g p Φy r ρ' z ∧ cm2ExpBump g p Φy r ρ' z ≤ 1) ∧
    (∀ z ∈ ball (0:ℂ) r, z ∈ tsupport (cm2ExpBump g p Φy r ρ') →
      riemannianEDistOf g y (framedExpMap g p z) < ENNReal.ofReal (3 * ρ')) ∧
    (∀ z ∈ ball (0:ℂ) r, riemannianEDistOf g y (framedExpMap g p z) < ENNReal.ofReal (2 * ρ') →
      cm2ExpBump g p Φy r ρ' =ᶠ[𝓝 z] fun _ => 1) := by
  obtain ⟨hφ_bounds, hφ_eq_one, hφ_eq_zero, hφ_c1⟩ :=
    cm2_singleBump_properties g y hρ' Φy hΦsrc hΦcoe hΦtgt normalY
  have hOpenFar : IsOpen {q | ENNReal.ofReal (11 / 4 * ρ') < riemannianEDistOf g y q} := by
    have hcompl : {q | ENNReal.ofReal (11 / 4 * ρ') < riemannianEDistOf g y q} =
        {q | riemannianEDistOf g y q ≤ ENNReal.ofReal (11 / 4 * ρ')}ᶜ := by
      ext q; simp [not_le]
    rw [hcompl]
    exact (intrinsic_surface_closed_ball_isClosed g y (by positivity)).isOpen_compl
  have hη_c1 : ContDiff ℝ 1 (cm2ExpBump g p Φy r ρ') := by
    rw [← contMDiff_iff_contDiff]
    intro z
    by_cases hz : z ∈ ball (0:ℂ) (r + 4 * ρ')
    · have hev : cm2ExpBump g p Φy r ρ' =ᶠ[𝓝 z] fun w =>
          cm2SingleBump Φy ρ' (framedExpMap g p w) := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        dsimp only [cm2ExpBump]; simp only [hw, ↓reduceIte]
      have hz3 : z ∈ ball (0:ℂ) (3 * R_ext) := ball_subset_ball (by linarith) hz
      have hexp : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) 1 (framedExpMap g p) z :=
        (contMDiffAt_framedExpMap g p (domainP z hz3)).of_le (by simp)
      exact (((hφ_c1 _).comp z hexp).congr_of_eventuallyEq hev).contMDiffWithinAt
    · have hgt : r + 3 * ρ' < ‖z‖ := by
        have hge : r + 4 * ρ' ≤ ‖z‖ := by simpa [mem_ball_zero_iff] using hz
        linarith
      have hopen : IsOpen {w : ℂ | r + 3 * ρ' < ‖w‖} := isOpen_lt continuous_const continuous_norm
      have hev : cm2ExpBump g p Φy r ρ' =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hgt] with w hw
        dsimp only [cm2ExpBump]
        split_ifs with hwb
        · apply hφ_eq_zero (framedExpMap g p w)
          by_contra hle
          have hle' : riemannianEDistOf g y (framedExpMap g p w) ≤
              ENNReal.ofReal (11 / 4 * ρ') := not_lt.mp hle
          have hw3 : w ∈ ball (0:ℂ) (3 * R_ext) := ball_subset_ball (by linarith) hwb
          have hdistW := normalP.distance w hw3
          have htri := riemannianEDistOf_triangle g p y (framedExpMap g p w)
          rw [hdistW] at htri
          have hsum : riemannianEDistOf g p y + riemannianEDistOf g y (framedExpMap g p w) ≤
              ENNReal.ofReal r + ENNReal.ofReal (11 / 4 * ρ') := add_le_add hy.le hle'
          rw [← ENNReal.ofReal_add hr.le (by positivity)] at hsum
          have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (htri.trans hsum)
          have hgtW : r + 3 * ρ' < ‖w‖ := hw
          linarith
        · rfl
      exact (contMDiffAt_const.congr_of_eventuallyEq hev).contMDiffWithinAt
  have hη_bounds : ∀ z, 0 ≤ cm2ExpBump g p Φy r ρ' z ∧ cm2ExpBump g p Φy r ρ' z ≤ 1 := by
    intro z; dsimp only [cm2ExpBump]; split_ifs
    · exact hφ_bounds _
    · norm_num
  have hη_tsupp : ∀ z ∈ ball (0:ℂ) r, z ∈ tsupport (cm2ExpBump g p Φy r ρ') →
      riemannianEDistOf g y (framedExpMap g p z) < ENNReal.ofReal (3 * ρ') := by
    intro z hz hzt
    by_contra hge
    have hfar : ENNReal.ofReal (11 / 4 * ρ') < riemannianEDistOf g y (framedExpMap g p z) :=
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
        (not_lt.mp hge)
    have hz3 : z ∈ ball (0:ℂ) (3 * R_ext) := ball_subset_ball (by linarith) hz
    have hcontExp : ContinuousAt (framedExpMap g p) z :=
      (contMDiffAt_framedExpMap g p (domainP z hz3)).continuousAt
    have hev : cm2ExpBump g p Φy r ρ' =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds (ball_subset_ball (by linarith : r ≤ r + 4 * ρ') hz),
        hcontExp.preimage_mem_nhds (hOpenFar.mem_nhds hfar)] with w hwb hwfar
      dsimp only [cm2ExpBump]; simp only [hwb, ↓reduceIte]; exact hφ_eq_zero _ hwfar
    exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hzt
  have hη_cov : ∀ z ∈ ball (0:ℂ) r,
      riemannianEDistOf g y (framedExpMap g p z) < ENNReal.ofReal (2 * ρ') →
      cm2ExpBump g p Φy r ρ' =ᶠ[𝓝 z] fun _ => 1 := by
    intro z hz hyz
    have hopen94 : IsOpen {q | riemannianEDistOf g y q < ENNReal.ofReal (9 / 4 * ρ')} := by
      rw [← cm2_normal_ball_image_eq g y (by positivity) (by linarith) normalY, ← hΦcoe]
      have hsub : (⟨ball (0:ℂ) (9 / 4 * ρ'), isOpen_ball⟩ : TopologicalSpace.Opens ℂ).1 ⊆
          Φy.source := by
        rw [hΦsrc]; exact ball_subset_ball (by linarith)
      exact image_opens_isOpen Φy hsub
    have hz3 : z ∈ ball (0:ℂ) (3 * R_ext) := ball_subset_ball (by linarith) hz
    have hcontExp : ContinuousAt (framedExpMap g p) z :=
      (contMDiffAt_framedExpMap g p (domainP z hz3)).continuousAt
    have hmem94 : riemannianEDistOf g y (framedExpMap g p z) < ENNReal.ofReal (9 / 4 * ρ') :=
      lt_of_lt_of_le hyz (ENNReal.ofReal_le_ofReal (by linarith))
    filter_upwards [isOpen_ball.mem_nhds (ball_subset_ball (by linarith : r ≤ r + 4 * ρ') hz),
      hcontExp.preimage_mem_nhds (hopen94.mem_nhds hmem94)] with w hwb hw94
    dsimp only [cm2ExpBump]; simp only [hwb, ↓reduceIte]; exact hφ_eq_one _ hw94
  exact ⟨hη_c1, hη_bounds, hη_tsupp, hη_cov⟩

/-- Support area `≤ 12 π ρ'²` and Dirichlet energy `≤ 300 π` for a single exponential bump. -/
private theorem cm2_expBump_area_and_energy
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p y : M) {r R_ext ρ' : ℝ}
    (hr : 0 < r) (hrExt : r ≤ R_ext) (hρ' : 0 < ρ') (hρ'r : 16 * ρ' ≤ r) (hρ'Half : 4 * ρ' ≤ 1 / 2)
    (domainP : ∀ z ∈ ball (0:ℂ) (3 * R_ext), normalFrame g p z ∈ expDomain g p)
    (nonpositive : ∀ (q : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) q),
      g.inner q (riemannOp (LeviCivita g) q v Z Z) v ≤ 0)
    (injectiveP : InjOn (framedExpMap g p) (ball (0:ℂ) (3 * R_ext)))
    (compactY : IsCompact {q | riemannianEDistOf g y q ≤ ENNReal.ofReal (4 * (4 * ρ'))})
    (domainY : ∀ w ∈ ball (0:ℂ) (4 * (4 * ρ')), normalFrame g y w ∈ expDomain g y)
    (curvY : ∀ q, riemannianEDistOf g y q < ENNReal.ofReal (4 * ρ') →
      -2 * surfaceGaussianCurvature g q ≤ 4)
    (normalY : IsNormalIntrinsicBall g y (4 * ρ'))
    (Φy : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    (hΦsrc : Φy.source = ball (0:ℂ) (4 * ρ'))
    (hΦcoe : (Φy : ℂ → M) = framedExpMap g y)
    (hΦtgt : Φy.target = {q | riemannianEDistOf g y q < ENNReal.ofReal (4 * ρ')})
    (hη_c1 : ContDiff ℝ 1 (cm2ExpBump g p Φy r ρ'))
    (hη_tsupp : ∀ z ∈ ball (0:ℂ) r, z ∈ tsupport (cm2ExpBump g p Φy r ρ') →
      riemannianEDistOf g y (framedExpMap g p z) < ENNReal.ofReal (3 * ρ')) :
    let b := radialMetricExtension (hadamardMetricCoefficients g p) R_ext
    (∫ z in ball (0:ℂ) r ∩ Function.support (cm2ExpBump g p Φy r ρ'),
      metricCartesianAreaDensity b z) ≤ 12 * Real.pi * ρ' ^ 2 ∧
    (∫ z in ball (0:ℂ) r,
      planarCovectorEnergy b z (fderiv ℝ (cm2ExpBump g p Φy r ρ') z)) ≤ 300 * Real.pi := by
  intro b
  have hRextPos : 0 < R_ext := lt_of_lt_of_le hr hrExt
  have dataP := finite_exponential_metric_data g p isOpen_ball domainP nonpositive
  have hsymmB : ∀ z u v, b z u v = b z v u := radialMetricExtension_symmetric hRextPos dataP.2.1
  have hposB : ∀ z v, v ≠ 0 → 0 < b z v v := radialMetricExtension_positive hRextPos dataP.2.2.1
  have hcontB : Continuous b := (radialMetricExtension_smooth hRextPos dataP.1).continuous
  let B3 : Set M := {q | riemannianEDistOf g y q < ENNReal.ofReal (3 * ρ')}
  have hOpenB3 : IsOpen B3 := by
    rw [show B3 = framedExpMap g y '' ball (0:ℂ) (3 * ρ') from
      (cm2_normal_ball_image_eq g y (by positivity) (by linarith) normalY).symm, ← hΦcoe]
    have hsub : (⟨ball (0:ℂ) (3 * ρ'), isOpen_ball⟩ : TopologicalSpace.Opens ℂ).1 ⊆ Φy.source := by
      rw [hΦsrc]; exact ball_subset_ball (by linarith)
    exact image_opens_isOpen Φy hsub
  let A : Set ℂ := ball (0:ℂ) r ∩ framedExpMap g p ⁻¹' B3
  have hOpenA : IsOpen A :=
    (dataP.2.2.2.2.contMDiffOn.continuousOn.mono
      (ball_subset_ball (by linarith : r ≤ 3 * R_ext))).isOpen_inter_preimage isOpen_ball hOpenB3
  have hIntArea : IntegrableOn (metricCartesianAreaDensity b) (ball (0:ℂ) r) :=
    ((metricCartesianAreaDensity_continuous hcontB).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:ℂ) r)).mono_set ball_subset_closedBall
  have hAreaA : (∫ z in A, metricCartesianAreaDensity b z) ≤ 12 * Real.pi * ρ' ^ 2 := by
    have hStep2 : (∫ z in A, metricCartesianAreaDensity b z) =
        ∫ z in A, metricCartesianAreaDensity (hadamardMetricCoefficients g p) z := by
      refine setIntegral_congr_fun hOpenA.measurableSet fun z hz => ?_
      have hzle : ‖z‖ ≤ R_ext := (mem_ball_zero_iff.mp hz.1).le.trans hrExt
      simp only [b, metricCartesianAreaDensity,
        radialMetricExtension_eq_on_inner (hadamardMetricCoefficients g p) hRextPos hzle]
    let μ := riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g
    have hStep3 : (∫ z in A, metricCartesianAreaDensity (hadamardMetricCoefficients g p) z) =
        ∫ _ in framedExpMap g p '' A, (1 : ℝ) ∂μ :=
      (cm2_exponential_set_area_eq g p hRextPos domainP nonpositive
        (injectiveP.mono (ball_subset_ball (by linarith))) hOpenA.measurableSet
        (inter_subset_left.trans (ball_subset_ball hrExt))).symm
    have hImgSub : framedExpMap g p '' A ⊆ B3 := by rintro q ⟨z, hz, rfl⟩; exact hz.2
    have hfin := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ,ℂ)) (M := M) g
    have hIntB3 : IntegrableOn (fun _ : M => (1 : ℝ)) B3 μ :=
      (continuousOn_const.integrableOn_compact compactY).mono_set
        fun q hq => le_trans hq.le (ENNReal.ofReal_le_ofReal (by linarith))
    have hStep4 : (∫ _ in framedExpMap g p '' A, (1 : ℝ) ∂μ) ≤ ∫ _ in B3, (1 : ℝ) ∂μ :=
      setIntegral_mono_set hIntB3 (Eventually.of_forall fun _ => zero_le_one) hImgSub.eventuallyLE
    have hStep5 : (∫ _ in B3, (1 : ℝ) ∂μ) ≤ 4 / 3 * Real.pi * (3 * ρ') ^ 2 :=
      (cm2_normal_ball_area_bounds g y (by positivity) (by linarith) (by linarith)
        normalY domainY nonpositive
        (fun q hq => curvY q (lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal (by linarith))))).2
    have h12 : 4 / 3 * Real.pi * (3 * ρ') ^ 2 = 12 * Real.pi * ρ' ^ 2 := by ring
    linarith
  refine ⟨?_, ?_⟩
  · have hSuppSub : ball (0:ℂ) r ∩ Function.support (cm2ExpBump g p Φy r ρ') ⊆ A := by
      rintro z ⟨hzr, hzsupp⟩
      exact ⟨hzr, hη_tsupp z hzr (subset_closure hzsupp)⟩
    have hStep1 : (∫ z in ball (0:ℂ) r ∩ Function.support (cm2ExpBump g p Φy r ρ'),
        metricCartesianAreaDensity b z) ≤ ∫ z in A, metricCartesianAreaDensity b z :=
      setIntegral_mono_set (hIntArea.mono_set inter_subset_left)
        (Eventually.of_forall fun _ => Real.sqrt_nonneg _) hSuppSub.eventuallyLE
    exact hStep1.trans hAreaA
  · have hpt : ∀ z ∈ ball (0:ℂ) r,
        planarCovectorEnergy b z (fderiv ℝ (cm2ExpBump g p Φy r ρ') z) ≤
          (25 / ρ' ^ 2) * A.indicator (metricCartesianAreaDensity b) z := by
      intro z hz
      by_cases hzA : z ∈ A
      · rw [indicator_of_mem hzA]
        have hxt : framedExpMap g p z ∈ Φy.target := by
          rw [hΦtgt]
          exact lt_of_lt_of_le hzA.2 (ENNReal.ofReal_le_ofReal (by linarith))
        have hz3 : z ∈ ball (0:ℂ) (3 * R_ext) := ball_subset_ball (by linarith) hz
        have hbz : b z = hadamardMetricCoefficients g p z :=
          radialMetricExtension_eq_on_inner _ hRextPos ((mem_ball_zero_iff.mp hz).le.trans hrExt)
        have hw4 : Φy.symm (framedExpMap g p z) ∈ ball (0:ℂ) (4 * ρ') := hΦsrc ▸ Φy.map_target hxt
        have hdomY : normalFrame g y (Φy.symm (framedExpMap g p z)) ∈ expDomain g y :=
          domainY _ (ball_subset_ball (by linarith) hw4)
        have hcontExp : ContinuousAt (framedExpMap g p) z :=
          (contMDiffAt_framedExpMap g p (domainP z hz3)).continuousAt
        have hevη : cm2ExpBump g p Φy r ρ' =ᶠ[𝓝 z]
            fun q => cm2RadialBump ρ' (Φy.symm (framedExpMap g p q)) := by
          filter_upwards [isOpen_ball.mem_nhds (ball_subset_ball (by linarith : r ≤ r + 4 * ρ') hz),
            hcontExp.preimage_mem_nhds (Φy.open_target.mem_nhds hxt)] with q hqb hqt
          have hqt' : framedExpMap g p q ∈ Φy.target := hqt
          dsimp only [cm2ExpBump, cm2SingleBump]
          simp only [hqb, hqt', ↓reduceIte]
        exact cm2_exp_bump_pointwise_energy g p y hsymmB hposB Φy hΦcoe hρ' hbz
          (domainP z hz3) hxt hdomY hevη
      · rw [indicator_of_notMem hzA, mul_zero]
        have hnotT : z ∉ tsupport (cm2ExpBump g p Φy r ρ') := fun hzt => hzA ⟨hz, hη_tsupp z hz hzt⟩
        rw [fderiv_of_notMem_tsupport ℝ hnotT, planarCovectorEnergy_zero]
    have hIntQ : IntegrableOn
        (fun z => planarCovectorEnergy b z (fderiv ℝ (cm2ExpBump g p Φy r ρ') z)) (ball (0:ℂ) r) :=
      ((planarCovectorEnergy_continuous hcontB hsymmB hposB hη_c1).continuousOn.integrableOn_compact
        (isCompact_closedBall (0:ℂ) r)).mono_set ball_subset_closedBall
    have hIntInd : IntegrableOn (A.indicator (metricCartesianAreaDensity b)) (ball (0:ℂ) r) :=
      hIntArea.indicator hOpenA.measurableSet
    have hMono := setIntegral_mono_on hIntQ (hIntInd.const_mul (25 / ρ' ^ 2))
      measurableSet_ball hpt
    rw [integral_const_mul, integral_indicator hOpenA.measurableSet,
      Measure.restrict_restrict hOpenA.measurableSet,
      inter_eq_left.mpr inter_subset_left] at hMono
    have hMul := mul_le_mul_of_nonneg_left hAreaA (by positivity : 0 ≤ 25 / ρ' ^ 2)
    have h300 : 25 / ρ' ^ 2 * (12 * Real.pi * ρ' ^ 2) = 300 * Real.pi := by field_simp; ring
    linarith

/-- Overlap multiplicity `≤ 22` from disjoint `ρ'`-balls inside `B_{4ρ'}(exp_p z)`. -/
private theorem cm2_bumps_multiplicity
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {r R_ext ρ' : ℝ}
    (hr : 0 < r) (hrExt : r ≤ R_ext) (hρ' : 0 < ρ') (hρ'Half : 4 * ρ' ≤ 1 / 2)
    (normalP : IsNormalIntrinsicBall g p (3 * R_ext))
    (nonpositive : ∀ (q : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) q),
      g.inner q (riemannOp (LeviCivita g) q v Z Z) v ≤ 0)
    (compactNear : ∀ x : M, riemannianEDistOf g p x < ENNReal.ofReal r →
      IsCompact {q | riemannianEDistOf g x q ≤ ENNReal.ofReal (4 * (4 * ρ'))})
    (domainNear : ∀ x : M, riemannianEDistOf g p x < ENNReal.ofReal r →
      ∀ w ∈ ball (0:ℂ) (4 * (4 * ρ')), normalFrame g x w ∈ expDomain g x)
    (curvNear : ∀ x : M, riemannianEDistOf g p x < ENNReal.ofReal r →
      ∀ q, riemannianEDistOf g x q < ENNReal.ofReal (4 * ρ') →
        -2 * surfaceGaussianCurvature g q ≤ 4)
    (normalSmall : ∀ x : M, riemannianEDistOf g p x < ENNReal.ofReal r →
      IsNormalIntrinsicBall g x (4 * ρ'))
    (F : Finset M)
    (hFin : ∀ y ∈ F, riemannianEDistOf g p y < ENNReal.ofReal r)
    (hFsep : ∀ y₁ ∈ F, ∀ y₂ ∈ F, y₁ ≠ y₂ →
      ENNReal.ofReal (2 * ρ') ≤ riemannianEDistOf g y₁ y₂)
    (Φof : ∀ x : M, riemannianEDistOf g p x < ENNReal.ofReal r →
      PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    (hΦsrc : ∀ x hx, (Φof x hx).source = ball (0:ℂ) (4 * ρ'))
    (hΦcoe : ∀ x hx, (Φof x hx : ℂ → M) = framedExpMap g x)
    (η : F → ℂ → ℝ)
    (hη_tsupp : ∀ i, ∀ z ∈ ball (0:ℂ) r, z ∈ tsupport (η i) →
      riemannianEDistOf g i.1 (framedExpMap g p z) < ENNReal.ofReal (3 * ρ'))
    {z : ℂ} (hz : z ∈ ball (0:ℂ) r) :
    (Finset.univ.filter (fun i => z ∈ tsupport (η i))).card ≤ 22 := by
  let x := framedExpMap g p z
  have hz3 : z ∈ ball (0:ℂ) (3 * R_ext) := ball_subset_ball (by linarith) hz
  have hx : riemannianEDistOf g p x < ENNReal.ofReal r := by
    change riemannianEDistOf g p (framedExpMap g p z) < ENNReal.ofReal r
    rw [normalP.distance z hz3]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (mem_ball_zero_iff.mp hz)
  let S : Finset F := Finset.univ.filter (fun i => z ∈ tsupport (η i))
  let B : F → Set M := fun i => {q | riemannianEDistOf g i.1 q < ENNReal.ofReal ρ'}
  let Bbig : Set M := {q | riemannianEDistOf g x q < ENNReal.ofReal (4 * ρ')}
  have hdisj : (S : Set F).PairwiseDisjoint B := by
    intro i _ j _ hij
    change Disjoint (B i) (B j)
    rw [Set.disjoint_left]
    intro q hqi hqj
    change riemannianEDistOf g i.1 q < ENNReal.ofReal ρ' at hqi
    change riemannianEDistOf g j.1 q < ENNReal.ofReal ρ' at hqj
    have hsep := hFsep i.1 i.2 j.1 j.2 (fun h => hij (Subtype.ext h))
    have htri := riemannianEDistOf_triangle g i.1 q j.1
    rw [riemannianEDistOf_comm g q j.1] at htri
    have hsum : riemannianEDistOf g i.1 q + riemannianEDistOf g j.1 q <
        ENNReal.ofReal ρ' + ENNReal.ofReal ρ' := ENNReal.add_lt_add hqi hqj
    rw [← ENNReal.ofReal_add hρ'.le hρ'.le, show ρ' + ρ' = 2 * ρ' by ring] at hsum
    exact not_lt_of_ge hsep (lt_of_le_of_lt htri hsum)
  have hsubBig : ∀ i ∈ S, B i ⊆ Bbig := by
    intro i hi q hq
    change riemannianEDistOf g i.1 q < ENNReal.ofReal ρ' at hq
    change riemannianEDistOf g x q < ENNReal.ofReal (4 * ρ')
    have hix := hη_tsupp i z hz (Finset.mem_filter.mp hi).2
    have htri := riemannianEDistOf_triangle g x i.1 q
    rw [riemannianEDistOf_comm g x i.1] at htri
    have hsum : riemannianEDistOf g i.1 x + riemannianEDistOf g i.1 q <
        ENNReal.ofReal (3 * ρ') + ENNReal.ofReal ρ' := ENNReal.add_lt_add hix hq
    rw [← ENNReal.ofReal_add (by positivity) hρ'.le, show 3 * ρ' + ρ' = 4 * ρ' by ring] at hsum
    exact lt_of_le_of_lt htri hsum
  have hOpenB : ∀ i : F, IsOpen (B i) := by
    intro i
    rw [show B i = framedExpMap g i.1 '' ball (0:ℂ) ρ' from
      (cm2_normal_ball_image_eq g i.1 hρ' (by linarith) (normalSmall i.1 (hFin i.1 i.2))).symm,
      ← hΦcoe i.1 (hFin i.1 i.2)]
    have hsub : (⟨ball (0:ℂ) ρ', isOpen_ball⟩ : TopologicalSpace.Opens ℂ).1 ⊆
        (Φof i.1 (hFin i.1 i.2)).source := by
      rw [hΦsrc i.1 (hFin i.1 i.2)]; exact ball_subset_ball (by linarith)
    exact image_opens_isOpen (Φof i.1 (hFin i.1 i.2)) hsub
  let μ := riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g
  have hfin := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ,ℂ)) (M := M) g
  have hIntBig : IntegrableOn (fun _ : M => (1 : ℝ)) Bbig μ :=
    (continuousOn_const.integrableOn_compact (compactNear x hx)).mono_set fun q hq =>
      le_trans hq.le (ENNReal.ofReal_le_ofReal (by linarith))
  have hLower : ∀ i ∈ S, Real.pi * ρ' ^ 2 ≤ ∫ _ in B i, (1 : ℝ) ∂μ := fun i _ =>
    (cm2_normal_ball_area_bounds g i.1 hρ' (by linarith) (by linarith)
      (normalSmall i.1 (hFin i.1 i.2)) (domainNear i.1 (hFin i.1 i.2)) nonpositive
      (fun q hq => curvNear i.1 (hFin i.1 i.2) q
        (lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal (by linarith))))).1
  have hUpper : (∫ _ in Bbig, (1 : ℝ) ∂μ) ≤ 4 / 3 * Real.pi * (4 * ρ') ^ 2 :=
    (cm2_normal_ball_area_bounds g x (by positivity) le_rfl hρ'Half
      (normalSmall x hx) (domainNear x hx) nonpositive (curvNear x hx)).2
  have hUnion : (∑ i ∈ S, ∫ _ in B i, (1 : ℝ) ∂μ) = ∫ _ in ⋃ i ∈ S, B i, (1 : ℝ) ∂μ :=
    (cm2_setIntegral_biUnion_finset_one μ S B hdisj
      (fun i _ => (hOpenB i).measurableSet) (fun i hi => hIntBig.mono_set (hsubBig i hi))).symm
  have hMono : (∫ _ in ⋃ i ∈ S, B i, (1 : ℝ) ∂μ) ≤ ∫ _ in Bbig, (1 : ℝ) ∂μ :=
    setIntegral_mono_set hIntBig (Eventually.of_forall fun _ => zero_le_one)
      (iUnion₂_subset hsubBig).eventuallyLE
  have hSumLow : (S.card : ℝ) * (Real.pi * ρ' ^ 2) ≤ ∑ i ∈ S, ∫ _ in B i, (1 : ℝ) ∂μ := by
    calc (S.card : ℝ) * (Real.pi * ρ' ^ 2)
        = ∑ _i ∈ S, Real.pi * ρ' ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, ∫ _ in B i, (1 : ℝ) ∂μ := Finset.sum_le_sum hLower
  have hCardReal : (S.card : ℝ) ≤ 22 := by
    have hpos : 0 < Real.pi * ρ' ^ 2 := by positivity
    have hcomb : (S.card : ℝ) * (Real.pi * ρ' ^ 2) ≤ 4 / 3 * Real.pi * (4 * ρ') ^ 2 := by linarith
    have h22 : 4 / 3 * Real.pi * (4 * ρ') ^ 2 ≤ 22 * (Real.pi * ρ' ^ 2) := by
      have : 4 / 3 * Real.pi * (4 * ρ') ^ 2 = (64 / 3) * (Real.pi * ρ' ^ 2) := by ring
      rw [this]; nlinarith [hpos]
    exact le_of_mul_le_mul_right (hcomb.trans h22) hpos
  exact_mod_cast hCardReal

/-- **Small intrinsic bumps in exponential coordinates (CM II Lemma 2.15 (B)).**
Given a finite `2ρ'`-separated set `F ⊆ B_r(p)` whose `2ρ'`-balls cover `exp_p(D_r \ U)` and
the local normal-ball hypothesis `IsNormalIntrinsicBall g x (4 * ρ')` for `x ∈ B_r(p)`, there is
a family of global `C¹` bumps `η : F → ℂ → ℝ` satisfying every bump hypothesis of
`half_stable_decomposition_of_bumps`, with overlap multiplicity `≤ 22`, support area
`≤ 12 π ρ'²`, and Dirichlet energy `≤ 300 π`. -/
theorem cm2_intrinsic_bump_family [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {r R_ext ρ' : ℝ} (hr : 0 < r) (hrExt : r ≤ R_ext)
    (hρ' : 0 < ρ') (hρ'r : 16 * ρ' ≤ r) (hρ'Half : 4 * ρ' ≤ 1 / 2)
    (compactP : IsCompact {q | riemannianEDistOf g p q ≤ ENNReal.ofReal (3 * R_ext)})
    (nonpositive : ∀ (q : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) q),
      g.inner q (riemannOp (LeviCivita g) q v Z Z) v ≤ 0)
    (injectiveP : InjOn (framedExpMap g p) (ball (0:ℂ) (3 * R_ext)))
    (curvature : ∀ q, riemannianEDistOf g p q < ENNReal.ofReal (r + 4 * ρ') →
      -2 * surfaceGaussianCurvature g q ≤ 4)
    (normalSmall : ∀ x : M, riemannianEDistOf g p x < ENNReal.ofReal r →
      IsNormalIntrinsicBall g x (4 * ρ'))
    {U : Set ℂ} (F : Finset M)
    (hFin : ∀ y ∈ F, riemannianEDistOf g p y < ENNReal.ofReal r)
    (hFsep : ∀ y₁ ∈ F, ∀ y₂ ∈ F, y₁ ≠ y₂ →
      ENNReal.ofReal (2 * ρ') ≤ riemannianEDistOf g y₁ y₂)
    (hFcov : ∀ z ∈ ball (0:ℂ) r, z ∉ U →
      ∃ y ∈ F, riemannianEDistOf g y (framedExpMap g p z) < ENNReal.ofReal (2 * ρ')) :
    let b := radialMetricExtension (hadamardMetricCoefficients g p) R_ext
    ∃ η : F → ℂ → ℝ,
      (∀ i, ContDiff ℝ 1 (η i)) ∧
      (∀ i z, 0 ≤ η i z ∧ η i z ≤ 1) ∧
      (∀ z ∈ ball (0:ℂ) r, z ∉ U → ∃ i, η i =ᶠ[𝓝 z] fun _ => 1) ∧
      (∀ z ∈ ball (0:ℂ) r, (Finset.univ.filter (fun i => z ∈ tsupport (η i))).card ≤ 22) ∧
      (∀ i, (∫ z in ball (0:ℂ) r ∩ Function.support (η i),
        metricCartesianAreaDensity b z) ≤ 12 * Real.pi * ρ' ^ 2) ∧
      (∀ i, (∫ z in ball (0:ℂ) r, planarCovectorEnergy b z (fderiv ℝ (η i) z)) ≤
        300 * Real.pi) := by
  intro b
  have domainP : ∀ z ∈ ball (0:ℂ) (3 * R_ext), normalFrame g p z ∈ expDomain g p :=
    fun z hz => framed_exp_domain_of_compact_distance_ball g p compactP hz
  have normalP : IsNormalIntrinsicBall g p (3 * R_ext) :=
    normal_intrinsic_ball_of_injOn g p compactP nonpositive le_rfl injectiveP
  have compactNear : ∀ x : M, riemannianEDistOf g p x < ENNReal.ofReal r →
      IsCompact {q | riemannianEDistOf g x q ≤ ENNReal.ofReal (4 * (4 * ρ'))} := by
    intro x hx
    have hcompSum : IsCompact {q | riemannianEDistOf g p q ≤ ENNReal.ofReal (r + 4 * (4 * ρ'))} :=
      compactP.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g p (by positivity))
        fun q hq => le_trans hq (ENNReal.ofReal_le_ofReal (by linarith))
    exact normal_intrinsic_ball_compact_of_near g hr.le (by positivity) hcompSum hx
  have domainNear : ∀ x : M, riemannianEDistOf g p x < ENNReal.ofReal r →
      ∀ w ∈ ball (0:ℂ) (4 * (4 * ρ')), normalFrame g x w ∈ expDomain g x :=
    fun x hx w hw => framed_exp_domain_of_compact_distance_ball g x (compactNear x hx) hw
  have curvNear : ∀ x : M, riemannianEDistOf g p x < ENNReal.ofReal r →
      ∀ q, riemannianEDistOf g x q < ENNReal.ofReal (4 * ρ') →
      -2 * surfaceGaussianCurvature g q ≤ 4 := by
    intro x hx q hq
    apply curvature q
    have htri := riemannianEDistOf_triangle g p x q
    have hadd : riemannianEDistOf g p x + riemannianEDistOf g x q <
        ENNReal.ofReal r + ENNReal.ofReal (4 * ρ') := ENNReal.add_lt_add hx hq
    rw [← ENNReal.ofReal_add hr.le (by positivity)] at hadd
    exact lt_of_le_of_lt htri hadd
  obtain ⟨Φof, hΦsrc, hΦcoe, hΦtgt⟩ :
      ∃ Φof : ∀ x : M, riemannianEDistOf g p x < ENNReal.ofReal r →
        PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞,
        (∀ x hx, (Φof x hx).source = ball (0:ℂ) (4 * ρ')) ∧
        (∀ x hx, (Φof x hx : ℂ → M) = framedExpMap g x) ∧
        (∀ x hx, (Φof x hx).target = {q | riemannianEDistOf g x q < ENNReal.ofReal (4 * ρ')}) := by
    let U4 : TopologicalSpace.Opens ℂ := ⟨ball (0:ℂ) (4 * ρ'), isOpen_ball⟩
    refine ⟨fun x hx => injectiveLocalPartialChart U4
        ((finite_exponential_metric_data g x isOpen_ball
          (fun w hw => domainNear x hx w (ball_subset_ball (by linarith) hw)) nonpositive).2.2.2.2)
        (normalSmall x hx).injective,
      fun _ _ => injectiveLocalPartialChart_source _ _ _,
      fun _ _ => injectiveLocalPartialChart_coe _ _ _, ?_⟩
    intro x hx
    have h1 : (injectiveLocalPartialChart U4
        ((finite_exponential_metric_data g x isOpen_ball
          (fun w hw => domainNear x hx w (ball_subset_ball (by linarith) hw)) nonpositive).2.2.2.2)
        (normalSmall x hx).injective).target =
        (injectiveLocalPartialChart U4
          ((finite_exponential_metric_data g x isOpen_ball
            (fun w hw => domainNear x hx w (ball_subset_ball (by linarith) hw)) nonpositive).2.2.2.2)
          (normalSmall x hx).injective : ℂ → M) ''
          (injectiveLocalPartialChart U4
            ((finite_exponential_metric_data g x isOpen_ball
              (fun w hw => domainNear x hx w (ball_subset_ball (by linarith) hw)) nonpositive).2.2.2.2)
            (normalSmall x hx).injective).source :=
      (PartialEquiv.image_source_eq_target _).symm
    rw [h1, injectiveLocalPartialChart_source, injectiveLocalPartialChart_coe]
    exact cm2_normal_ball_image_eq g x (by positivity) le_rfl (normalSmall x hx)
  let η : F → ℂ → ℝ := fun i => cm2ExpBump g p (Φof i.1 (hFin i.1 i.2)) r ρ'
  have hSingle : ∀ i : F,
      ContDiff ℝ 1 (η i) ∧
      (∀ z, 0 ≤ η i z ∧ η i z ≤ 1) ∧
      (∀ z ∈ ball (0:ℂ) r, z ∈ tsupport (η i) →
        riemannianEDistOf g i.1 (framedExpMap g p z) < ENNReal.ofReal (3 * ρ')) ∧
      (∀ z ∈ ball (0:ℂ) r, riemannianEDistOf g i.1 (framedExpMap g p z) < ENNReal.ofReal (2 * ρ') →
        η i =ᶠ[𝓝 z] fun _ => 1) := fun i =>
    cm2_expBump_c1_and_tsupport g p i.1 hr hrExt hρ' hρ'r domainP normalP (hFin i.1 i.2)
      (Φof i.1 (hFin i.1 i.2)) (hΦsrc i.1 (hFin i.1 i.2)) (hΦcoe i.1 (hFin i.1 i.2))
      (hΦtgt i.1 (hFin i.1 i.2)) (normalSmall i.1 (hFin i.1 i.2))
  have hAE : ∀ i : F,
      (∫ z in ball (0:ℂ) r ∩ Function.support (η i), metricCartesianAreaDensity b z) ≤
        12 * Real.pi * ρ' ^ 2 ∧
      (∫ z in ball (0:ℂ) r, planarCovectorEnergy b z (fderiv ℝ (η i) z)) ≤ 300 * Real.pi :=
    fun i => cm2_expBump_area_and_energy g p i.1 hr hrExt hρ' hρ'r hρ'Half domainP nonpositive
      injectiveP (compactNear i.1 (hFin i.1 i.2)) (domainNear i.1 (hFin i.1 i.2))
      (curvNear i.1 (hFin i.1 i.2)) (normalSmall i.1 (hFin i.1 i.2))
      (Φof i.1 (hFin i.1 i.2)) (hΦsrc i.1 (hFin i.1 i.2)) (hΦcoe i.1 (hFin i.1 i.2))
      (hΦtgt i.1 (hFin i.1 i.2)) (hSingle i).1 (hSingle i).2.2.1
  refine ⟨η, fun i => (hSingle i).1, fun i => (hSingle i).2.1, ?_, ?_,
    fun i => (hAE i).1, fun i => (hAE i).2⟩
  · intro z hz hzU
    obtain ⟨y, hyF, hyz⟩ := hFcov z hz hzU
    exact ⟨⟨y, hyF⟩, (hSingle ⟨y, hyF⟩).2.2.2 z hz hyz⟩
  · intro z hz
    exact cm2_bumps_multiplicity g p hr hrExt hρ' hρ'Half normalP nonpositive compactNear
      domainNear curvNear normalSmall F hFin hFsep Φof hΦsrc hΦcoe η
      (fun i => (hSingle i).2.2.1) hz

end CM2Lemma215Bumps
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm2_intrinsic_bump_family
