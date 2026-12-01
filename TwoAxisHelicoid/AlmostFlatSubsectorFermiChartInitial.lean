import TwoAxisHelicoid.AlmostFlatSubsectorFermiChartMetric
import TwoAxisHelicoid.AlmostFlatSubsectorChartFermi

/-!
# CM I §II.1, Package A11: initial data of the Fermi density

For a smooth isometric immersion `Y` and the Fermi map `Φ` along `γ = proj ∘ ν`,
the square `G = g(∂_sΦ, ∂_sΦ)` of the Fermi density satisfies, on the base curve,

  `∂_t G (0 + s i) = 2 k_g(s)`,  `k_g = -⟨(Y ∘ γ)'', dY ν⟩`.

This is Euclidean calculus for `X = Y ∘ Φ`: `G = |X_s|²`, so
`∂_t G = 2 ⟨X_st, X_s⟩ = 2 ⟨∂_s X_t, X_s⟩`, and on the base curve
`X_t = dY ν`, `X_s = (Y ∘ γ)'` with `⟨dY ν, (Y ∘ γ)'⟩ = g(ν, γ') = 0`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric Matrix
open scoped Manifold ContDiff Topology ENNReal NNReal TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem almost_flat_fermi_chart_inner_dot (a b : Fin 3 → ℝ) :
    inner ℝ (coordinateToEuclidean a) (coordinateToEuclidean b) = a ⬝ᵥ b := by
  rw [coordinateToEuclidean_apply, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
    star_trivial, dotProduct_comm]

theorem almost_flat_fermi_chart_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : ℂ → F} {G' : ℂ →L[ℝ] F} {z : ℂ} (hG : HasFDerivAt G G' z) (v : ℂ) :
    HasDerivAt (fun t : ℝ => G (z + t • v)) (G' v) 0 := by
  have hl : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa only [Pi.add_apply, zero_add, one_smul] using!
      (hasDerivAt_const (0 : ℝ) z).add ((hasDerivAt_id 0).smul_const v)
  exact hG.comp_hasDerivAt_of_eq 0 hl (by simp)

theorem almost_flat_fermi_chart_line_mem {W : Set ℂ} (openW : IsOpen W) {z : ℂ} (hz : z ∈ W)
    (v : ℂ) : ∀ᶠ t in 𝓝 (0 : ℝ), z + t • v ∈ W := by
  have hline : Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) := by
    have hh : Continuous (fun t : ℝ => z + t • v) := by fun_prop
    simpa only [ContinuousAt, zero_smul, add_zero] using hh.continuousAt (x := 0)
  exact hline.eventually (openW.mem_nhds hz)

/-- `∂_a (X_b) = D²X(a, b)`. -/
theorem almost_flat_fermi_chart_partial {X : ℂ → Fin 3 → ℝ} {w : ℂ} (hX : ContDiffAt ℝ 3 X w)
    (a b : ℂ) : fderiv ℝ (fun w' => fderiv ℝ X w' b) w a = fderiv ℝ (fderiv ℝ X) w a b := by
  have hY : ContDiffAt ℝ 2 (fun w' => fderiv ℝ X w' b) w :=
    (hX.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have l2 := almost_flat_fermi_chart_line ((hY.differentiableAt two_ne_zero).hasFDerivAt) a
  have l1 := coordinate_tangent_line_hasDerivAt (hX.of_le (by norm_num)) b a
  exact l2.unique l1

theorem almost_flat_fermi_chart_vertical_hasDerivAt (t σ : ℝ) :
    HasDerivAt (fun s : ℝ => polarParameterCLM (t, s)) I σ := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x := σ)).mul_const I).const_add (t : ℂ)
  rw [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] at h
  convert h using 1
  funext s
  rw [polarParameterCLM_apply, Complex.ofRealCLM_apply]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]

omit [IsManifold 𝓘(ℝ,ℂ) ∞ M] in
/-- The Euclidean chain rule `X_v = dY(dΦ v)` for `X = Y ∘ Φ`. -/
theorem almost_flat_fermi_chart_euclidean_chain {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y) {Φ : ℂ → M} {z : ℂ}
    (smoothΦ : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ Φ z) (v : ℂ) :
    coordinateToEuclidean (fderiv ℝ (Y ∘ Φ) z v) =
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (Φ z)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z v) := by
  have smoothX : ContDiffAt ℝ ∞ (Y ∘ Φ) z := (smooth.contMDiffAt.comp z smoothΦ).contDiffAt
  have physical := coordinateToEuclidean.contMDiff.comp smooth
  have chain := mfderiv_comp z (physical.mdifferentiable (by simp) _)
    (smoothΦ.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at chain
  have derivative := (coordinateToEuclidean.hasFDerivAt.comp z
    (smoothX.differentiableAt (by simp)).hasFDerivAt).fderiv
  change fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ Φ)) z = _ at chain
  rw [derivative] at chain
  have first := congrArg (fun K : ℂ →L[ℝ] SurfaceEuclideanSpace => K v) chain
  simp only [ContinuousLinearMap.comp_apply] at first
  exact first

omit [IsManifold 𝓘(ℝ,ℂ) ∞ M] in
theorem almost_flat_fermi_chart_mfderiv_congr (F : M → SurfaceEuclideanSpace) {x y : M}
    {a b : ℂ} (same : x = y) (vector : a = b) :
    (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) F x a : SurfaceEuclideanSpace) =
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) F y b := by
  subst same vector
  rfl

variable [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

/-- **Initial slope of the Fermi density.** `∂_t G (0 + s i) = 2 k_g(s)`. -/
theorem almost_flat_fermi_chart_initial_slope (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {Y : M → Fin 3 → ℝ} (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w) =
          g.inner p v w)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (curve : AlmostFlatNormalCurve g ν) (s₀ : ℝ) :
    radialPartial (almostFlatFermiChartLateralSquare g ν) (polarParameterCLM (0, s₀)) =
      2 * almostFlatGeodesicCurvature Y ν s₀ := by
  have openD := almost_flat_fermi_chart_domain_open g curve.smooth
  have domain0 (σ : ℝ) : polarParameterCLM (0, σ) ∈ almostFlatFermiChartDomain g ν := by
    rw [almost_flat_fermi_chart_mem_domain_iff, zero_smul]
    exact Exponential.zero_mem_expDomain g (ν σ).proj
  have smoothΦ (z : ℂ) (hz : z ∈ almostFlatFermiChartDomain g ν) :=
    almost_flat_fermi_chart_mdifferentiableAt g curve.smooth hz
  have smoothX (z : ℂ) (hz : z ∈ almostFlatFermiChartDomain g ν) :
      ContDiffAt ℝ ∞ (Y ∘ almostFlatFermiMap g ν) z :=
    (smooth.contMDiffAt.comp z (smoothΦ z hz)).contDiffAt
  have Gdot (z : ℂ) (hz : z ∈ almostFlatFermiChartDomain g ν) :
      almostFlatFermiChartLateralSquare g ν z =
        fderiv ℝ (Y ∘ almostFlatFermiMap g ν) z I ⬝ᵥ fderiv ℝ (Y ∘ almostFlatFermiMap g ν) z I := by
    have h := almost_flat_chart_immersion_metric g smooth isometric (smoothΦ z hz) I I
    rw [almost_flat_fermi_chart_inner_dot] at h
    exact h.symm
  have hz₀ := domain0 s₀
  have hX₀ := smoothX _ hz₀
  -- the radial derivative of `G` at the base point
  have hGdiff : DifferentiableAt ℝ (almostFlatFermiChartLateralSquare g ν)
      (polarParameterCLM (0, s₀)) :=
    ((almost_flat_fermi_chart_lateral_square_smooth g curve.smooth).contDiffAt
      (openD.mem_nhds hz₀)).differentiableAt (by simp)
  have lineG := almost_flat_fermi_chart_line hGdiff.hasFDerivAt (1 : ℂ)
  have lineDot : HasDerivAt (fun t : ℝ =>
      fderiv ℝ (Y ∘ almostFlatFermiMap g ν) (polarParameterCLM (0, s₀) + t • (1 : ℂ)) I ⬝ᵥ
        fderiv ℝ (Y ∘ almostFlatFermiMap g ν) (polarParameterCLM (0, s₀) + t • (1 : ℂ)) I)
      (fderiv ℝ (fderiv ℝ (Y ∘ almostFlatFermiMap g ν)) (polarParameterCLM (0, s₀)) 1 I ⬝ᵥ
          fderiv ℝ (Y ∘ almostFlatFermiMap g ν) (polarParameterCLM (0, s₀)) I +
        fderiv ℝ (Y ∘ almostFlatFermiMap g ν) (polarParameterCLM (0, s₀)) I ⬝ᵥ
          fderiv ℝ (fderiv ℝ (Y ∘ almostFlatFermiMap g ν)) (polarParameterCLM (0, s₀)) 1 I) 0 := by
    have d := coordinate_tangent_line_hasDerivAt (hX₀.of_le (by norm_num)) I 1
    have h := real_vector_dot_hasDerivAt d d
    simp only [zero_smul, add_zero] at h
    exact h
  have evLine : (fun t : ℝ => almostFlatFermiChartLateralSquare g ν
      (polarParameterCLM (0, s₀) + t • (1 : ℂ))) =ᶠ[𝓝 0] (fun t : ℝ =>
      fderiv ℝ (Y ∘ almostFlatFermiMap g ν) (polarParameterCLM (0, s₀) + t • (1 : ℂ)) I ⬝ᵥ
        fderiv ℝ (Y ∘ almostFlatFermiMap g ν) (polarParameterCLM (0, s₀) + t • (1 : ℂ)) I) := by
    filter_upwards [almost_flat_fermi_chart_line_mem openD hz₀ 1] with t ht
    exact Gdot _ ht
  have slope1 := lineG.unique (lineDot.congr_of_eventuallyEq evLine)
  have symm := (hX₀.isSymmSndFDerivAt (by simp)).eq 1 I
  -- the normal and tangent fields along the base curve
  have he : HasDerivAt (fun σ : ℝ => fderiv ℝ (Y ∘ almostFlatFermiMap g ν)
      (polarParameterCLM (0, σ)) 1)
      (fderiv ℝ (fderiv ℝ (Y ∘ almostFlatFermiMap g ν)) (polarParameterCLM (0, s₀)) I 1) s₀ := by
    have hdiff : DifferentiableAt ℝ (fun w => fderiv ℝ (Y ∘ almostFlatFermiMap g ν) w 1)
        (polarParameterCLM (0, s₀)) :=
      ((hX₀.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const).differentiableAt
        (by simp)
    have h := hdiff.hasFDerivAt.comp_hasDerivAt s₀
      (almost_flat_fermi_chart_vertical_hasDerivAt 0 s₀)
    rw [almost_flat_fermi_chart_partial (hX₀.of_le (by norm_num)) I 1] at h
    exact h
  have hc₁ : DifferentiableAt ℝ (fun σ : ℝ => fderiv ℝ (Y ∘ almostFlatFermiMap g ν)
      (polarParameterCLM (0, σ)) I) s₀ := by
    have hdiff : DifferentiableAt ℝ (fun w => fderiv ℝ (Y ∘ almostFlatFermiMap g ν) w I)
        (polarParameterCLM (0, s₀)) :=
      ((hX₀.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const).differentiableAt
        (by simp)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt s₀
      (almost_flat_fermi_chart_vertical_hasDerivAt 0 s₀)).differentiableAt
  have orth (σ : ℝ) : fderiv ℝ (Y ∘ almostFlatFermiMap g ν) (polarParameterCLM (0, σ)) 1 ⬝ᵥ
      fderiv ℝ (Y ∘ almostFlatFermiMap g ν) (polarParameterCLM (0, σ)) I = 0 := by
    have h := almost_flat_chart_immersion_metric g smooth isometric (smoothΦ _ (domain0 σ)) 1 I
    rw [almost_flat_fermi_chart_inner_dot, almost_flat_fermi_chart_pullback g curve (domain0 σ)]
      at h
    simpa using h
  have horth := real_vector_dot_hasDerivAt he hc₁.hasDerivAt
  have hzero : HasDerivAt (fun σ : ℝ =>
      fderiv ℝ (Y ∘ almostFlatFermiMap g ν) (polarParameterCLM (0, σ)) 1 ⬝ᵥ
        fderiv ℝ (Y ∘ almostFlatFermiMap g ν) (polarParameterCLM (0, σ)) I) 0 s₀ := by
    have e : (fun σ : ℝ =>
        fderiv ℝ (Y ∘ almostFlatFermiMap g ν) (polarParameterCLM (0, σ)) 1 ⬝ᵥ
          fderiv ℝ (Y ∘ almostFlatFermiMap g ν) (polarParameterCLM (0, σ)) I) = fun _ => 0 :=
      funext orth
    rw [e]
    exact hasDerivAt_const s₀ (0 : ℝ)
  have tangentSum := horth.unique hzero
  -- the base curve and its second derivative
  have curveEq : (fun σ : ℝ => Y (ν σ).proj) =
      fun σ => (Y ∘ almostFlatFermiMap g ν) (polarParameterCLM (0, σ)) := by
    funext σ
    simp only [Function.comp_apply, almost_flat_fermi_chart_base]
  have firstDeriv : deriv (fun σ : ℝ => Y (ν σ).proj) =
      fun σ => fderiv ℝ (Y ∘ almostFlatFermiMap g ν) (polarParameterCLM (0, σ)) I := by
    funext σ
    rw [curveEq]
    exact (((smoothX _ (domain0 σ)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt σ
      (almost_flat_fermi_chart_vertical_hasDerivAt 0 σ)).deriv
  have normalVector : (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y)
      (ν s₀).proj (ν s₀).snd : SurfaceEuclideanSpace) =
      coordinateToEuclidean (fderiv ℝ (Y ∘ almostFlatFermiMap g ν) (polarParameterCLM (0, s₀)) 1) :=
    ((almost_flat_fermi_chart_euclidean_chain smooth (smoothΦ _ hz₀) (1 : ℂ)).trans
      (almost_flat_fermi_chart_mfderiv_congr (coordinateToEuclidean ∘ Y)
        (almost_flat_fermi_chart_base g ν s₀)
        (almost_flat_fermi_chart_radial_base g curve.smooth s₀))).symm
  have kg : almostFlatGeodesicCurvature Y ν s₀ =
      -(deriv (fun σ : ℝ => fderiv ℝ (Y ∘ almostFlatFermiMap g ν) (polarParameterCLM (0, σ)) I)
          s₀ ⬝ᵥ fderiv ℝ (Y ∘ almostFlatFermiMap g ν) (polarParameterCLM (0, s₀)) 1) := by
    unfold almostFlatGeodesicCurvature
    rw [normalVector, firstDeriv, almost_flat_fermi_chart_inner_dot]
  have slope : radialPartial (almostFlatFermiChartLateralSquare g ν) (polarParameterCLM (0, s₀)) =
      fderiv ℝ (almostFlatFermiChartLateralSquare g ν) (polarParameterCLM (0, s₀)) 1 := rfl
  rw [slope, slope1, kg, symm]
  rw [dotProduct_comm (fderiv ℝ (Y ∘ almostFlatFermiMap g ν) (polarParameterCLM (0, s₀)) I),
    dotProduct_comm (deriv (fun σ : ℝ => fderiv ℝ (Y ∘ almostFlatFermiMap g ν)
      (polarParameterCLM (0, σ)) I) s₀)]
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_euclidean_chain
#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_initial_slope
