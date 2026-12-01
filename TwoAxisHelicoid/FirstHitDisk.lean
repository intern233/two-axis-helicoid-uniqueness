import TwoAxisHelicoid.FirstHitAssembly
import TwoAxisHelicoid.FirstHitSheets
import TwoAxisHelicoid.TubeNearestPoint
import TwoAxisHelicoid.FirstHitTransversality

/-!
# CM II Lemma 2.15: the first-hit function of a conformal disk on an embedded minimal surface

Let `Y : M → ℝ³` be an embedded minimal surface (regular charts), with a unit normal field `N`
and curvature-scale sheets (`UniformTangentGraph`) at the points of interest, and let
`X : D → ℝ³` be a conformal parametrization (analytic, conformal, regular) of a part of the
surface, for instance the disk of `minimal_surface_conformal_disk_cover`. Let
`n = harmonicChartNormal X` and

  `Ω' = {z ∈ D : ∃ t ∈ (0, ρ), X z + t n z ∈ Y(M)}`.

`first_hit_disk_at`: at every `z₀ ∈ Ω'` the first-hit height `u = firstHitHeight (range Y) X n ρ`
satisfies the pointwise hypotheses of CM II Lemma 2.6 (smooth, positive, `X + u n` minimal,
`|u||A| + |∇u| ≤ 1/100`), and `Ω'` is a neighbourhood of `z₀`. So `Ω'` is open
(`first_hit_disk_open`) and carries Lemma 2.6's data (`first_hit_disk_lemma_two_six_data`).

All the inputs of the abstract first-hit theorems are derived here:
* `immersed_parametrization_chart_factor`: near `z₀`, `X = (Y ∘ φ⁻¹) ∘ h` with `φ` the chart
  of `Y` at the point over `X z₀` and `h` a local diffeomorphism (by the embedding, the
  immersion property and the inverse function theorem). Consequences:
  - `immersed_parametrization_locally_onto`: points of `Y(M)` near `X z₀` are `X w` with `w`
    near `z₀` (this gives `localX`, and `localY` for the chart at the hit point);
  - `immersed_parametrization_normal`: `X` is tangent to the sheet normal plane, so
    `harmonic_normal_eq_sign`: `n z₀ = ± N`.
* `first_hit_attained`: the first hit exists and is positive (the base sheet is open in `M`
  and meets the normal line only at its base point, `normal_hit_not_on_sheet`; the hits form a
  compact set by properness).
* the tilt `d` between `n z₀` and the hit normal: `first_hit_normal_tilt`;
* transversality of both hits (`exists_transversal_equiv`, `exists_self_transversal_equiv`);
* the conformal chart identities (`harmonicChartNormal_data`).

The curvature bound `|A|² ≤ 4` enters as `jacobiPotentialDensity X ≤ 4 λ`; properness as the
compactness of `Y(M) ∩ B̄_{2ρ}(X z)`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Metric Filter Topology Complex Function
open scoped Topology ContDiff RealInnerProductSpace

private theorem firstHitDisk_inner_dot (a b : Fin 3 → ℝ) :
    ⟪coordinateToEuclidean a, coordinateToEuclidean b⟫ = a ⬝ᵥ b := by
  rw [coordinateToEuclidean_apply, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
    star_trivial, dotProduct_comm]

private theorem firstHitDisk_toEuclidean_cartesian (x : SurfaceEuclideanSpace) :
    coordinateToEuclidean (surfaceCartesianEquiv x) = x :=
  surfaceCartesianEquiv.symm_apply_apply x

/-- A unit vector of `ℝ³` has sup norm at most one. -/
theorem fin3_norm_le_one_of_dot {n : Fin 3 → ℝ} (h : n ⬝ᵥ n = 1) : ‖n‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  have hi : n i * n i ≤ n ⬝ᵥ n := by
    unfold dotProduct
    exact Finset.single_le_sum (f := fun j => n j * n j) (fun j _ => mul_self_nonneg (n j))
      (Finset.mem_univ i)
  rw [h] at hi
  rw [Real.norm_eq_abs]
  exact abs_le_one_iff_mul_self_le_one.mpr hi

/-- The derivative of a plane map is determined by its values on `1` and `I`. -/
theorem fderiv_plane_decompose {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℂ →L[ℝ] E) (v : ℂ) : L v = v.re • L 1 + v.im • L I := by
  conv_lhs => rw [← Complex.re_add_im v]
  rw [show (v.re : ℂ) + v.im * I = v.re • (1 : ℂ) + v.im • I by simp [Complex.real_smul]]
  rw [map_add, map_smul, map_smul]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}

/-- **An immersed parametrization of an embedded surface factors through a chart by a local
diffeomorphism.** -/
theorem immersed_parametrization_chart_factor (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ} {m₀ : M} (base : X z₀ = Y m₀)
    (onY : ∀ᶠ z in 𝓝 z₀, X z ∈ range Y)
    (smooth : ContDiffAt ℝ ∞ X z₀) (inj : Injective (fderiv ℝ X z₀)) :
    ∃ h : ℂ → ℂ, h z₀ = chartAt ℂ m₀ m₀ ∧
      (∀ᶠ z in 𝓝 z₀, Y ((chartAt ℂ m₀).symm (h z)) = X z) ∧
      fderiv ℝ X z₀ =
        (fderiv ℝ (Y ∘ (chartAt ℂ m₀).symm) (chartAt ℂ m₀ m₀)).comp (fderiv ℝ h z₀) ∧
      map h (𝓝 z₀) = 𝓝 (h z₀) := by
  classical
  have : Nonempty M := ⟨m₀⟩
  set e := chartAt ℂ m₀ with he
  let ψ : ℂ → M := fun z => invFun Y (X z)
  have hψ : ∀ᶠ z in 𝓝 z₀, Y (ψ z) = X z := by
    filter_upwards [onY] with z hz
    exact invFun_eq hz
  have ψ0 : ψ z₀ = m₀ := embedded.injective (by rw [hψ.self_of_nhds, base])
  have ψcont : ContinuousAt ψ z₀ := by
    rw [embedded.isInducing.continuousAt_iff]
    exact smooth.continuousAt.congr (hψ.mono fun z hz => hz.symm)
  have src : ∀ᶠ z in 𝓝 z₀, ψ z ∈ e.source := by
    have hs : e.source ∈ 𝓝 (ψ z₀) := by
      rw [ψ0]; exact e.open_source.mem_nhds (mem_chart_source ℂ m₀)
    exact ψcont.preimage_mem_nhds hs
  let h : ℂ → ℂ := fun z => e (ψ z)
  have h0 : h z₀ = e m₀ := by simp only [h, ψ0]
  have hcont : ContinuousAt h z₀ := by
    have he' : ContinuousAt e (ψ z₀) := by
      rw [ψ0]; exact e.continuousAt (mem_chart_source ℂ m₀)
    exact he'.comp ψcont
  have target0 : h z₀ ∈ e.target := by rw [h0]; exact e.map_source (mem_chart_source ℂ m₀)
  obtain ⟨Φs, Φi⟩ := regular m₀ (h z₀) target0
  have eqX : (Y ∘ e.symm) ∘ h =ᶠ[𝓝 z₀] X := by
    filter_upwards [hψ, src] with z hz hs
    show Y (e.symm (e (ψ z))) = X z
    rw [e.left_inv hs, hz]
  have hsmooth : ContDiffAt ℝ ∞ h z₀ :=
    contDiffAt_of_comp_immersion Φs Φi hcont (smooth.congr_of_eventuallyEq eqX)
  have fd : fderiv ℝ X z₀ = (fderiv ℝ (Y ∘ e.symm) (h z₀)).comp (fderiv ℝ h z₀) := by
    rw [← eqX.fderiv_eq]
    exact fderiv_comp z₀ (Φs.differentiableAt (by simp)) (hsmooth.differentiableAt (by simp))
  have hinj : Injective (fderiv ℝ h z₀) := by
    intro a b hab
    apply inj
    rw [fd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hab]
  let A : ℂ ≃ₗ[ℝ] ℂ := LinearEquiv.ofInjectiveEndo (fderiv ℝ h z₀ : ℂ →ₗ[ℝ] ℂ) hinj
  let Ac : ℂ ≃L[ℝ] ℂ := A.toContinuousLinearEquiv
  have hAc : (Ac : ℂ →L[ℝ] ℂ) = fderiv ℝ h z₀ := by
    ext v
    rfl
  have strict : HasStrictFDerivAt h (Ac : ℂ →L[ℝ] ℂ) z₀ := by
    rw [hAc]
    exact hsmooth.hasStrictFDerivAt (by simp)
  refine ⟨h, h0, ?_, by rw [fd, h0], strict.map_nhds_eq_of_equiv⟩
  filter_upwards [eqX] with z hz
  exact hz

/-- **Points of the surface near `X z₀` lie on the parametrization near `z₀`.** -/
theorem immersed_parametrization_locally_onto (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ} {m₀ : M} (base : X z₀ = Y m₀)
    (onY : ∀ᶠ z in 𝓝 z₀, X z ∈ range Y)
    (smooth : ContDiffAt ℝ ∞ X z₀) (inj : Injective (fderiv ℝ X z₀)) :
    ∀ V ∈ 𝓝 z₀, ∀ᶠ q in 𝓝 (X z₀), q ∈ range Y → ∃ w ∈ V, q = X w := by
  intro V hV
  obtain ⟨h, h0, eqX, _, mapEq⟩ :=
    immersed_parametrization_chart_factor embedded regular base onY smooth inj
  set e := chartAt ℂ m₀ with he
  have V' : V ∩ {z | Y (e.symm (h z)) = X z} ∈ 𝓝 z₀ := inter_mem hV eqX
  have img : h '' (V ∩ {z | Y (e.symm (h z)) = X z}) ∈ 𝓝 (h z₀) := by
    rw [← mapEq]
    exact image_mem_map V'
  have ht : h z₀ ∈ e.symm.source := by
    rw [e.symm_source, h0]
    exact e.map_source (mem_chart_source ℂ m₀)
  have img2 := e.symm.image_mem_nhds ht img
  rw [h0, e.left_inv (mem_chart_source ℂ m₀), embedded.isInducing.nhds_eq_comap m₀] at img2
  obtain ⟨W, hW, hWsub⟩ := mem_comap.mp img2
  rw [base]
  filter_upwards [hW] with q hqW hqY
  obtain ⟨m, rfl⟩ := hqY
  obtain ⟨_, ⟨w, ⟨hwV, hweq⟩, rfl⟩, hm⟩ := hWsub hqW
  exact ⟨w, hwV, by rw [← hm]; exact hweq⟩

/-- **The parametrization is tangent to the sheet: the sheet normal is normal to `X`.** -/
theorem immersed_parametrization_normal (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {N : M → SurfaceEuclideanSpace}
    {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ} {m₀ : M} (base : X z₀ = Y m₀)
    (onY : ∀ᶠ z in 𝓝 z₀, X z ∈ range Y)
    (smooth : ContDiffAt ℝ ∞ X z₀) (inj : Injective (fderiv ℝ X z₀))
    (perpendicular : ∀ v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ m₀).symm) ((chartAt ℂ m₀) m₀) v), N m₀⟫ = 0) :
    ∀ v, ⟪coordinateToEuclidean (fderiv ℝ X z₀ v), N m₀⟫ = 0 := by
  obtain ⟨h, _, _, fd, _⟩ :=
    immersed_parametrization_chart_factor embedded regular base onY smooth inj
  intro v
  rw [fd, ContinuousLinearMap.comp_apply]
  exact perpendicular _

/-- **The harmonic chart normal is `±` any unit normal of the tangent plane.** -/
theorem harmonic_normal_eq_sign {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ} (analytic : AnalyticAt ℝ X z₀)
    (conformal : ConformalCoordinateDerivatives X z₀) (inj : Injective (fderiv ℝ X z₀))
    {V : SurfaceEuclideanSpace} (unitV : ‖V‖ = 1)
    (orth : ∀ v, ⟪coordinateToEuclidean (fderiv ℝ X z₀ v), V⟫ = 0) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ coordinateToEuclidean (harmonicChartNormal X z₀) = ε • V := by
  obtain ⟨_, _, _, _, _, hnunit, hNA, hNB⟩ := harmonicChartNormal_data analytic conformal inj
  set n := harmonicChartNormal X z₀ with hn
  let A : ℂ →L[ℝ] SurfaceEuclideanSpace := coordinateToEuclidean.comp (fderiv ℝ X z₀)
  have Ainj : Injective A := by
    intro a b hab
    apply inj
    have := congrArg surfaceCartesianEquiv hab
    simpa [A, surfaceCartesian_toEuclidean] using this
  have nunit : ‖coordinateToEuclidean n‖ = 1 := by
    have h2 : ‖coordinateToEuclidean n‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, firstHitDisk_inner_dot, hnunit]
    have h0 := norm_nonneg (coordinateToEuclidean n)
    nlinarith [h2, h0]
  have tangent : ∀ v, ⟪coordinateToEuclidean n, A v⟫ = 0 := by
    intro v
    show ⟪coordinateToEuclidean n, coordinateToEuclidean (fderiv ℝ X z₀ v)⟫ = 0
    rw [firstHitDisk_inner_dot, fderiv_plane_decompose (fderiv ℝ X z₀) v, dotProduct_add,
      dotProduct_smul, dotProduct_smul]
    have h1 : n ⬝ᵥ fderiv ℝ X z₀ 1 = 0 := hNA
    have h2 : n ⬝ᵥ fderiv ℝ X z₀ I = 0 := hNB
    rw [h1, h2, smul_zero, smul_zero, add_zero]
  have orthA : ∀ v, ⟪V, A v⟫ = 0 := by
    intro v
    rw [real_inner_comm]
    exact orth v
  have par := tube_frame_parallel Ainj nunit tangent orthA
  set c := ⟪coordinateToEuclidean n, V⟫ with hc
  have hcabs : |c| = 1 := by
    have := congrArg norm par
    rw [norm_smul, nunit, mul_one, unitV, Real.norm_eq_abs] at this
    exact this.symm
  have hcases : c = 1 ∨ c = -1 := by
    rcases abs_eq (zero_le_one) |>.mp hcabs with h | h
    · exact Or.inl h
    · exact Or.inr h
  refine ⟨c, hcases, ?_⟩
  have hc2 : c * c = 1 := by rcases hcases with h | h <;> rw [h] <;> norm_num
  calc coordinateToEuclidean n = (c * c) • coordinateToEuclidean n := by rw [hc2, one_smul]
    _ = c • V := by rw [mul_smul, ← par]

variable {N : M → SurfaceEuclideanSpace}

/-- **The first hit exists and is positive.** -/
theorem first_hit_attained (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {p₁ : M} {B R₁ : ℝ} (G₁ : UniformTangentGraph Y N p₁ B R₁) (unit₁ : ‖N p₁‖ = 1)
    (R₁pos : 0 < R₁) {n : Fin 3 → ℝ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (normal : coordinateToEuclidean n = ε • N p₁) (nNorm : ‖n‖ ≤ 1) {ρ ρ' : ℝ}
    (compact : IsCompact (range Y ∩ closedBall (Y p₁) ρ')) (hρ' : ρ ≤ ρ')
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo 0 ρ) (hit₁ : Y p₁ + t₁ • n ∈ range Y) :
    ∃ t₀ ∈ Ioo 0 ρ, Y p₁ + t₀ • n ∈ range Y ∧ ∀ s ∈ Ioo 0 t₀, Y p₁ + s • n ∉ range Y := by
  -- no hits close to the base point
  obtain ⟨δ, δpos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioo (0 : ℝ) δ, Y p₁ + s • n ∉ range Y := by
    have openO := G₁.parameter_image_isOpen embedded regular unit₁
    have memO : p₁ ∈ G₁.parameter '' ball 0 R₁ := ⟨0, mem_ball_self R₁pos, G₁.center⟩
    have nhdsO := openO.mem_nhds memO
    rw [embedded.isInducing.nhds_eq_comap p₁] at nhdsO
    obtain ⟨W, hW, hWsub⟩ := mem_comap.mp nhdsO
    obtain ⟨δ, δpos, hδW⟩ := Metric.mem_nhds_iff.mp hW
    refine ⟨δ, δpos, ?_⟩
    rintro s ⟨hs0, hsδ⟩ ⟨m, hm⟩
    have inW : Y m ∈ W := by
      apply hδW
      rw [mem_ball, hm, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hs0.le]
      calc s * ‖n‖ ≤ s * 1 := mul_le_mul_of_nonneg_left nNorm hs0.le
        _ < δ := by rw [mul_one]; exact hsδ
    have onSheet := hWsub inW
    have hitm : coordinateToEuclidean (Y m) =
        coordinateToEuclidean (Y p₁) + (s * ε) • N p₁ := by
      rw [hm, map_add, map_smul, normal, smul_smul]
    have hsε : s * ε ≠ 0 :=
      mul_ne_zero hs0.ne' (by rcases hε with h | h <;> rw [h] <;> norm_num)
    exact normal_hit_not_on_sheet G₁ unit₁ hsε hitm onSheet
  have t₁δ : δ ≤ t₁ := by
    by_contra hlt
    exact hδ t₁ ⟨ht₁.1, lt_of_not_ge hlt⟩ hit₁
  have inBall : ∀ s, 0 ≤ s → s ≤ ρ → Y p₁ + s • n ∈ closedBall (Y p₁) ρ' := by
    intro s hs0 hsρ
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0]
    calc s * ‖n‖ ≤ s * 1 := mul_le_mul_of_nonneg_left nNorm hs0
      _ ≤ ρ' := by rw [mul_one]; linarith
  let H : Set ℝ := Icc (δ / 2) t₁ ∩
    (fun t : ℝ => Y p₁ + t • n) ⁻¹' (range Y ∩ closedBall (Y p₁) ρ')
  have Hcompact : IsCompact H :=
    isCompact_Icc.inter_right (compact.isClosed.preimage
      (continuous_const.add (continuous_id.smul continuous_const)))
  have Hne : t₁ ∈ H :=
    ⟨⟨by linarith, le_rfl⟩, hit₁, inBall t₁ ht₁.1.le ht₁.2.le⟩
  have t₀mem := Hcompact.sInf_mem ⟨t₁, Hne⟩
  obtain ⟨⟨h1, h2⟩, ⟨hY, _⟩⟩ := t₀mem
  refine ⟨sInf H, ⟨by linarith, lt_of_le_of_lt h2 ht₁.2⟩, hY, ?_⟩
  rintro s ⟨hs0, hst⟩ hsY
  by_cases hsδ : s < δ
  · exact hδ s ⟨hs0, hsδ⟩ hsY
  · have hsH : s ∈ H :=
      ⟨⟨by linarith [not_lt.mp hsδ], by linarith⟩, hsY,
        inBall s hs0.le (by linarith [ht₁.2])⟩
    have := csInf_le Hcompact.bddBelow hsH
    linarith

/-- **CM II Lemma 2.15 (G) for a conformal disk: the first-hit function satisfies Lemma 2.6's
pointwise hypotheses at each point of `Ω'`, and `Ω'` is a neighbourhood of the point.** -/
theorem first_hit_disk_at (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {X : ℂ → Fin 3 → ℝ} {D : Set ℂ} (openD : IsOpen D) (onY : ∀ z ∈ D, X z ∈ range Y)
    (analytic : ∀ z ∈ D, AnalyticAt ℝ X z)
    (conformal : ∀ z ∈ D, ConformalCoordinateDerivatives X z)
    (injective : ∀ z ∈ D, Injective (fderiv ℝ X z))
    (curvature : ∀ z ∈ D, jacobiPotentialDensity X z ≤ 4 * normalGraphChartMetric X z)
    {B R₁ r τ ρ d : ℝ}
    (sheet : ∀ q : M, (∃ z ∈ D, ‖coordinateToEuclidean (Y q) - coordinateToEuclidean (X z)‖ ≤ ρ) →
      UniformTangentGraph Y N q B R₁)
    (compact : ∀ z ∈ D, IsCompact (range Y ∩ closedBall (X z) (2 * ρ)))
    (Bp : 0 ≤ B) (hρ : 0 < ρ) (rpos : 0 < r) (hrR : r ≤ R₁) (fits : 4 * r + ρ ≤ R₁)
    (hτ : 0 < τ) (hρτ : ρ ≤ τ) (hBτ : 8 * B * τ ≤ 1) (room : 4 * τ < r)
    (hd : 2 * ((ρ + 10 * (8 * B) * τ ^ 2) / τ) ^ 2 ≤ d ^ 2) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (numeric : 4 * d + 4 * (2 * ρ) ≤ 1 / 100)
    {z₀ : ℂ} (hz₀ : z₀ ∈ D)
    (hit : ∃ t ∈ Ioo 0 ρ, X z₀ + t • harmonicChartNormal X z₀ ∈ range Y) :
    (∀ᶠ z in 𝓝 z₀, z ∈ D ∧ ∃ t ∈ Ioo 0 ρ, X z + t • harmonicChartNormal X z ∈ range Y) ∧
      ContDiffAt ℝ ∞ (firstHitHeight (range Y) X (harmonicChartNormal X) ρ) z₀ ∧
      0 < firstHitHeight (range Y) X (harmonicChartNormal X) ρ z₀ ∧
      coordinateMeanCurvature (fun w => X w +
        firstHitHeight (range Y) X (harmonicChartNormal X) ρ w • harmonicChartNormal X w) z₀ = 0 ∧
      |firstHitHeight (range Y) X (harmonicChartNormal X) ρ z₀| *
          Real.sqrt (jacobiPotentialDensity X z₀ / normalGraphChartMetric X z₀) +
        Real.sqrt (((fderiv ℝ (firstHitHeight (range Y) X (harmonicChartNormal X) ρ) z₀ 1) ^ 2 +
          (fderiv ℝ (firstHitHeight (range Y) X (harmonicChartNormal X) ρ) z₀ I) ^ 2) /
            normalGraphChartMetric X z₀) ≤ 1 / 100 := by
  obtain ⟨hNan, hp, hab, _, _, hnunit, hNA, hNB⟩ :=
    harmonicChartNormal_data (analytic z₀ hz₀) (conformal z₀ hz₀) (injective z₀ hz₀)
  set n := harmonicChartNormal X with hn_def
  have hXs : ContDiffAt ℝ ∞ X z₀ := (analytic z₀ hz₀).contDiffAt
  have hns : ContDiffAt ℝ ∞ n z₀ := hNan.contDiffAt
  obtain ⟨m₀, hm₀⟩ := onY z₀ hz₀
  have onYev : ∀ᶠ z in 𝓝 z₀, X z ∈ range Y :=
    Filter.eventually_of_mem (openD.mem_nhds hz₀) fun z hz => onY z hz
  -- the normal of `X` at `z₀` is `±` the sheet normal
  have orth := immersed_parametrization_normal embedded regular hm₀.symm onYev hXs
    (injective z₀ hz₀) (perpendicular m₀)
  obtain ⟨ε, hε, hnε⟩ := harmonic_normal_eq_sign (analytic z₀ hz₀) (conformal z₀ hz₀)
    (injective z₀ hz₀) (unit m₀) orth
  have hε2 : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have hεabs : |ε| = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  -- the base sheet and the first hit
  have baseClose : ∃ z ∈ D,
      ‖coordinateToEuclidean (Y m₀) - coordinateToEuclidean (X z)‖ ≤ ρ :=
    ⟨z₀, hz₀, by rw [hm₀, sub_self, norm_zero]; exact hρ.le⟩
  let G₁ := sheet m₀ baseClose
  have R₁pos : 0 < R₁ := lt_of_lt_of_le rpos hrR
  have nNorm : ‖n z₀‖ ≤ 1 := fin3_norm_le_one_of_dot hnunit
  obtain ⟨t₁, ht₁, hit₁⟩ := hit
  rw [← hm₀] at hit₁
  have compact₀ : IsCompact (range Y ∩ closedBall (Y m₀) (2 * ρ)) := by
    rw [hm₀]; exact compact z₀ hz₀
  obtain ⟨t₀, ht₀, hit₀, first₀⟩ := first_hit_attained embedded regular G₁ (unit m₀) R₁pos hε
    hnε nNorm compact₀ (by linarith) ht₁ hit₁
  obtain ⟨p₂, hp₂⟩ := hit₀
  -- the chart at the hit point
  set e₂ := chartAt ℂ p₂ with he₂
  set w₁ := e₂ p₂ with hw₁
  have w₁t : w₁ ∈ e₂.target := e₂.map_source (mem_chart_source ℂ p₂)
  obtain ⟨hYs, hYi⟩ := regular p₂ w₁ w₁t
  have Yw₁ : (Y ∘ e₂.symm) w₁ = Y p₂ := by
    show Y (e₂.symm (e₂ p₂)) = Y p₂
    rw [e₂.left_inv (mem_chart_source ℂ p₂)]
  have hitX : X z₀ + t₀ • n z₀ = (Y ∘ e₂.symm) w₁ := by rw [Yw₁, hp₂, hm₀]
  have firstX : ∀ s ∈ Ioo 0 t₀, X z₀ + s • n z₀ ∉ range Y := by
    rw [← hm₀]; exact first₀
  -- the tilt between the two normals
  have hitE : coordinateToEuclidean (Y p₂) = coordinateToEuclidean (Y m₀) + (t₀ * ε) • N m₀ := by
    rw [hp₂, map_add, map_smul, hnε, smul_smul]
  have abst : |t₀ * ε| = t₀ := by rw [abs_mul, hεabs, mul_one, abs_of_pos ht₀.1]
  have hitClose : ∃ z ∈ D,
      ‖coordinateToEuclidean (Y p₂) - coordinateToEuclidean (X z)‖ ≤ ρ := by
    refine ⟨z₀, hz₀, ?_⟩
    rw [hitE, ← hm₀, add_sub_cancel_left, norm_smul, unit m₀, mul_one, Real.norm_eq_abs, abst]
    exact ht₀.2.le
  let G₂ := (sheet p₂ hitClose).restrict hrR
  have htε : t₀ * ε ≠ 0 := by
    intro h0
    have := congrArg abs h0
    rw [abst, abs_zero] at this
    exact ht₀.1.ne' this
  obtain ⟨σ, hσ, tilt₀⟩ := first_hit_normal_tilt G₁ G₂ embedded regular perpendicular (unit m₀)
    (unit p₂) Bp rpos hrR htε hitE (by rw [abst]; linarith [ht₀.2]) hτ
    (by rw [abst]; linarith [ht₀.2]) hBτ room
  rw [abst] at tilt₀
  set N₁ : Fin 3 → ℝ := surfaceCartesianEquiv (N p₂) with hN₁def
  have hN₁E : coordinateToEuclidean N₁ = N p₂ := firstHitDisk_toEuclidean_cartesian (N p₂)
  have hN₁ : N₁ ⬝ᵥ N₁ = 1 := by
    rw [← firstHitDisk_inner_dot, hN₁E, real_inner_self_eq_norm_sq, unit p₂, one_pow]
  have normalY : ∀ v, fderiv ℝ (Y ∘ e₂.symm) w₁ v ⬝ᵥ N₁ = 0 := by
    intro v
    rw [← firstHitDisk_inner_dot, hN₁E]
    exact perpendicular p₂ v
  set σ' := σ * ε with hσ'def
  have hσ' : σ' ^ 2 = 1 := by
    rw [hσ'def, mul_pow]
    rcases hσ with h | h <;> rcases hε with h' | h' <;> rw [h, h'] <;> norm_num
  have keyE : coordinateToEuclidean (N₁ - σ' • n z₀) = N p₂ - σ • N m₀ := by
    rw [map_sub, map_smul, hN₁E, hnε, smul_smul, hσ'def,
      show σ * ε * ε = σ by linear_combination σ * hε2]
  have normSwap : ‖N p₂ - σ • N m₀‖ = ‖N m₀ - σ • N p₂‖ := by
    rcases hσ with h | h <;> rw [h]
    · rw [one_smul, one_smul, norm_sub_rev]
    · rw [neg_one_smul, neg_one_smul, sub_neg_eq_add, sub_neg_eq_add, add_comm]
  have tiltBound : (N₁ - σ' • n z₀) ⬝ᵥ (N₁ - σ' • n z₀) ≤ d ^ 2 := by
    rw [← firstHitDisk_inner_dot, keyE, real_inner_self_eq_norm_sq, normSwap]
    have mono : (t₀ + 10 * (8 * B) * τ ^ 2) / τ ≤ (ρ + 10 * (8 * B) * τ ^ 2) / τ :=
      div_le_div_of_nonneg_right (by linarith [ht₀.2]) hτ.le
    have nonneg : 0 ≤ (t₀ + 10 * (8 * B) * τ ^ 2) / τ := by
      apply div_nonneg _ hτ.le
      nlinarith [ht₀.1, sq_nonneg τ]
    have := pow_le_pow_left₀ nonneg mono 2
    linarith
  -- transversality at the hit and at the base
  have dim : Module.finrank ℝ (Fin 3 → ℝ) = 3 := Module.finrank_fin_fun ℝ
  let ℓ₁ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => v ⬝ᵥ N₁
      map_add' := fun a b => add_dotProduct a b N₁
      map_smul' := fun c a => by simp [smul_dotProduct] }
  have expand : (N₁ - σ' • n z₀) ⬝ᵥ (N₁ - σ' • n z₀) =
      N₁ ⬝ᵥ N₁ - 2 * σ' * (n z₀ ⬝ᵥ N₁) + σ' ^ 2 * (n z₀ ⬝ᵥ n z₀) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm N₁ (n z₀)]
    ring
  have transverse : ℓ₁ (n z₀) ≠ 0 := by
    show n z₀ ⬝ᵥ N₁ ≠ 0
    intro h0
    rw [expand, hN₁, h0, hσ', hnunit] at tiltBound
    nlinarith [tiltBound, hd1, hd0]
  obtain ⟨T₁, hT₁⟩ := exists_transversal_equiv dim (fderiv ℝ (Y ∘ e₂.symm) w₁) hYi (n z₀) ℓ₁
    normalY transverse
  let ℓ₀ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => v ⬝ᵥ n z₀
      map_add' := fun a b => add_dotProduct a b (n z₀)
      map_smul' := fun c a => by simp [smul_dotProduct] }
  have hAn : fderiv ℝ X z₀ 1 ⬝ᵥ n z₀ = 0 := by rw [dotProduct_comm]; exact hNA
  have hBn : fderiv ℝ X z₀ I ⬝ᵥ n z₀ = 0 := by rw [dotProduct_comm]; exact hNB
  have tangent₀ : ∀ v, ℓ₀ (fderiv ℝ X z₀ v) = 0 := by
    intro v
    show fderiv ℝ X z₀ v ⬝ᵥ n z₀ = 0
    rw [fderiv_plane_decompose (fderiv ℝ X z₀) v, add_dotProduct, smul_dotProduct,
      smul_dotProduct, hAn, hBn, smul_zero, smul_zero, add_zero]
  obtain ⟨T₀, hT₀⟩ := exists_self_transversal_equiv dim (fderiv ℝ X z₀) (injective z₀ hz₀)
    (n z₀) ℓ₀ tangent₀ hnunit
  -- local structure
  have surfaceY : ∀ᶠ w in 𝓝 w₁, (Y ∘ e₂.symm) w ∈ range Y :=
    Filter.Eventually.of_forall fun w => ⟨_, rfl⟩
  have localY := immersed_parametrization_locally_onto embedded regular Yw₁ surfaceY hYs hYi
  have localX := immersed_parametrization_locally_onto embedded regular hm₀.symm onYev hXs
    (injective z₀ hz₀)
  have hr₀ : t₀ * ‖n z₀‖ < 2 * ρ := by
    calc t₀ * ‖n z₀‖ ≤ t₀ * 1 := mul_le_mul_of_nonneg_left nNorm ht₀.1.le
      _ < 2 * ρ := by linarith [ht₀.2]
  -- the chart identities
  have hlam : 0 < normalGraphChartMetric X z₀ := hp
  have hB : fderiv ℝ X z₀ I ⬝ᵥ fderiv ℝ X z₀ I = normalGraphChartMetric X z₀ := hab.symm
  obtain ⟨tsol, ht0, htsmooth, hev⟩ := first_hit_eq_transverse_solution hXs hns hYs ht₀.1 hitX
    firstX T₁ hT₁ T₀ hT₀ surfaceY localY localX (compact z₀ hz₀) hr₀
  have pointwise := first_hit_lemma_two_six_at embedded regular minimal hXs hns hYs ht₀.1 ht₀.2
    hitX firstX T₁ hT₁ T₀ hT₀ surfaceY localY localX (compact z₀ hz₀) hr₀ hlam hB hAn hBn
    hnunit (curvature z₀ hz₀) hN₁ normalY hσ' tiltBound hd0 hd1 numeric
  refine ⟨?_, pointwise⟩
  have tNear : ∀ᶠ z in 𝓝 z₀, tsol z < ρ :=
    htsmooth.continuousAt.eventually (gt_mem_nhds (by rw [ht0]; exact ht₀.2))
  filter_upwards [hev, tNear, openD.mem_nhds hz₀] with z hz hlt hzD
  obtain ⟨tpos, hS, _⟩ := hz
  exact ⟨hzD, tsol z, ⟨tpos, hlt⟩, hS⟩

/-- **The domain `Ω'` of the first-hit function is open.** -/
theorem first_hit_disk_open (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {X : ℂ → Fin 3 → ℝ} {D : Set ℂ} (openD : IsOpen D) (onY : ∀ z ∈ D, X z ∈ range Y)
    (analytic : ∀ z ∈ D, AnalyticAt ℝ X z)
    (conformal : ∀ z ∈ D, ConformalCoordinateDerivatives X z)
    (injective : ∀ z ∈ D, Injective (fderiv ℝ X z))
    (curvature : ∀ z ∈ D, jacobiPotentialDensity X z ≤ 4 * normalGraphChartMetric X z)
    {B R₁ r τ ρ d : ℝ}
    (sheet : ∀ q : M, (∃ z ∈ D, ‖coordinateToEuclidean (Y q) - coordinateToEuclidean (X z)‖ ≤ ρ) →
      UniformTangentGraph Y N q B R₁)
    (compact : ∀ z ∈ D, IsCompact (range Y ∩ closedBall (X z) (2 * ρ)))
    (Bp : 0 ≤ B) (hρ : 0 < ρ) (rpos : 0 < r) (hrR : r ≤ R₁) (fits : 4 * r + ρ ≤ R₁)
    (hτ : 0 < τ) (hρτ : ρ ≤ τ) (hBτ : 8 * B * τ ≤ 1) (room : 4 * τ < r)
    (hd : 2 * ((ρ + 10 * (8 * B) * τ ^ 2) / τ) ^ 2 ≤ d ^ 2) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (numeric : 4 * d + 4 * (2 * ρ) ≤ 1 / 100) :
    IsOpen {z | z ∈ D ∧ ∃ t ∈ Ioo 0 ρ, X z + t • harmonicChartNormal X z ∈ range Y} := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨hzD, hz⟩
  exact (first_hit_disk_at embedded regular minimal unit perpendicular openD onY analytic
    conformal injective curvature sheet compact Bp hρ rpos hrR fits hτ hρτ hBτ room hd hd0 hd1
    numeric hzD hz).1

/-- **Lemma 2.6's data for the first-hit function on `Ω'`.** -/
theorem first_hit_disk_lemma_two_six_data (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {X : ℂ → Fin 3 → ℝ} {D : Set ℂ} (openD : IsOpen D) (onY : ∀ z ∈ D, X z ∈ range Y)
    (analytic : ∀ z ∈ D, AnalyticAt ℝ X z)
    (conformal : ∀ z ∈ D, ConformalCoordinateDerivatives X z)
    (injective : ∀ z ∈ D, Injective (fderiv ℝ X z))
    (curvature : ∀ z ∈ D, jacobiPotentialDensity X z ≤ 4 * normalGraphChartMetric X z)
    {B R₁ r τ ρ d : ℝ}
    (sheet : ∀ q : M, (∃ z ∈ D, ‖coordinateToEuclidean (Y q) - coordinateToEuclidean (X z)‖ ≤ ρ) →
      UniformTangentGraph Y N q B R₁)
    (compact : ∀ z ∈ D, IsCompact (range Y ∩ closedBall (X z) (2 * ρ)))
    (Bp : 0 ≤ B) (hρ : 0 < ρ) (rpos : 0 < r) (hrR : r ≤ R₁) (fits : 4 * r + ρ ≤ R₁)
    (hτ : 0 < τ) (hρτ : ρ ≤ τ) (hBτ : 8 * B * τ ≤ 1) (room : 4 * τ < r)
    (hd : 2 * ((ρ + 10 * (8 * B) * τ ^ 2) / τ) ^ 2 ≤ d ^ 2) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (numeric : 4 * d + 4 * (2 * ρ) ≤ 1 / 100) :
    IsOpen {z | z ∈ D ∧ ∃ t ∈ Ioo 0 ρ, X z + t • harmonicChartNormal X z ∈ range Y} ∧
    ∀ z ∈ {z | z ∈ D ∧ ∃ t ∈ Ioo 0 ρ, X z + t • harmonicChartNormal X z ∈ range Y},
      ContDiffAt ℝ ∞ (firstHitHeight (range Y) X (harmonicChartNormal X) ρ) z ∧
      0 < firstHitHeight (range Y) X (harmonicChartNormal X) ρ z ∧
      coordinateMeanCurvature (fun w => X w +
        firstHitHeight (range Y) X (harmonicChartNormal X) ρ w • harmonicChartNormal X w) z = 0 ∧
      |firstHitHeight (range Y) X (harmonicChartNormal X) ρ z| *
          Real.sqrt (jacobiPotentialDensity X z / normalGraphChartMetric X z) +
        Real.sqrt (((fderiv ℝ (firstHitHeight (range Y) X (harmonicChartNormal X) ρ) z 1) ^ 2 +
          (fderiv ℝ (firstHitHeight (range Y) X (harmonicChartNormal X) ρ) z I) ^ 2) /
            normalGraphChartMetric X z) ≤ 1 / 100 :=
  ⟨first_hit_disk_open embedded regular minimal unit perpendicular openD onY analytic conformal
      injective curvature sheet compact Bp hρ rpos hrR fits hτ hρτ hBτ room hd hd0 hd1 numeric,
    fun _ hz => (first_hit_disk_at embedded regular minimal unit perpendicular openD onY analytic
      conformal injective curvature sheet compact Bp hρ rpos hrR fits hτ hρτ hBτ room hd hd0 hd1
      numeric hz.1 hz.2).2⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.immersed_parametrization_locally_onto
#print axioms TwoAxisHelicoid.harmonic_normal_eq_sign
#print axioms TwoAxisHelicoid.first_hit_attained
#print axioms TwoAxisHelicoid.first_hit_disk_at
#print axioms TwoAxisHelicoid.first_hit_disk_lemma_two_six_data
