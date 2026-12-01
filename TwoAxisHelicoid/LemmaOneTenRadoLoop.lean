import TwoAxisHelicoid.TubeLoopTrace
import TwoAxisHelicoid.RegularGraphCoordinates
import TwoAxisHelicoid.ImmersedTangentProjection
import TwoAxisHelicoid.LemmaOneTenRadoMaximum

/-!
# The one-valued level circle as a smooth embedded loop (CM II Lemma 1.10)

In the proof of CM II Lemma 1.10 the component `Γ₀` of `Π⁻¹(∂D_{2s})` is a graph over the circle
`∂D_{2s}`. Here, for a chart `X : ℂ → ℝ³` with horizontal projection
`q = spatialGraphProjection 0 1 ∘ X`, a compact set `Γ` on which `q` is injective with image the
circle of radius `r`, and on which `q` is a local diffeomorphism, the curve `X ∘ (q|_Γ)⁻¹` over the
circle is a smooth embedded loop `γ` in `ℝ³` lying over the standard circle
(`lemma110_rado_level_loop`): `Π(γ θ) = r e^{2πiθ}`, and every point of `X(Γ)` is on `γ`.

Smoothness comes from the inverse function theorem (`lemma110_rado_section_contDiffAt`), and
continuity of `(q|_Γ)⁻¹` from compactness (`lemma110_rado_continuousWithinAt_of_injOn`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Metric Topology Complex Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

theorem lemma110_rado_proj_re (x : Fin 3 → ℝ) : (spatialGraphProjection 0 1 x).re = x 0 := rfl

theorem lemma110_rado_proj_im (x : Fin 3 → ℝ) : (spatialGraphProjection 0 1 x).im = x 1 := rfl

/-- Every point of the circle of radius `r` is `r` times a point of the loop circle. -/
theorem lemma110_rado_sphere_parameter {r : ℝ} {w : ℂ} (hw : ‖w‖ = r) :
    ∃ θ : loopCircle, (r : ℂ) * (AddCircle.toCircle θ : ℂ) = w := by
  refine ⟨((Complex.arg w / (2*Real.pi) : ℝ) : loopCircle), ?_⟩
  have scale : 2*Real.pi*(Complex.arg w/(2*Real.pi)) = Complex.arg w := by
    field_simp
  rw [← circle_map_add_circle_parameter, scale, circleMap_zero, ← hw]
  simp only [Complex.ofReal_one, one_mul]
  exact Complex.norm_mul_exp_arg_mul_I w

theorem lemma110_rado_norm_circle {r : ℝ} (hr : 0 ≤ r) (θ : loopCircle) :
    ‖(r : ℂ) * (AddCircle.toCircle θ : ℂ)‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, Circle.norm_coe, mul_one]

/-- **Smoothness of a section through a local diffeomorphism.** If `q` is smooth with invertible
derivative at `z₀ = σ t₀`, `σ` is continuous at `t₀` and `q ∘ σ` is a smooth curve `c` near `t₀`,
then `X ∘ σ` is smooth at `t₀` for every `X` smooth at `z₀`. -/
theorem lemma110_rado_section_contDiffAt {q : ℂ → ℂ} {X : ℂ → Fin 3 → ℝ} {σ c : ℝ → ℂ}
    {t₀ : ℝ} {z₀ : ℂ} (point : σ t₀ = z₀) (qsmooth : ContDiffAt ℝ ∞ q z₀)
    (inj : Function.Injective (fderiv ℝ q z₀)) (Xsmooth : ContDiffAt ℝ ∞ X z₀)
    (csmooth : ContDiffAt ℝ ∞ c t₀) (σcont : Tendsto σ (𝓝 t₀) (𝓝 z₀))
    (onCurve : ∀ᶠ t in 𝓝 t₀, q (σ t) = c t) :
    ContDiffAt ℝ ∞ (fun t => X (σ t)) t₀ := by
  let D' : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (fderiv ℝ q z₀).toLinearMap
    ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
  have hD' : HasFDerivAt q (D' : ℂ →L[ℝ] ℂ) z₀ := (qsmooth.differentiableAt (by simp)).hasFDerivAt
  let L := qsmooth.toOpenPartialHomeomorph q hD' (by simp)
  have source : z₀ ∈ L.source := qsmooth.mem_toOpenPartialHomeomorph_source hD' (by simp)
  have inverse : ContDiffAt ℝ ∞ L.symm (q z₀) := qsmooth.to_localInverse hD' (by simp)
  have value : q z₀ = c t₀ := by
    rw [← point]
    exact onCurve.self_of_nhds
  have back : L.symm (c t₀) = z₀ := by
    rw [← value]
    exact L.left_inv source
  have germ : (fun t => X (σ t)) =ᶠ[𝓝 t₀] fun t => X (L.symm (c t)) := by
    filter_upwards [σcont.eventually (L.open_source.mem_nhds source), onCurve] with t ht hs
    have e1 : L.symm (c t) = σ t := by
      rw [← hs]
      exact L.left_inv ht
    rw [e1]
  have target : ContDiffAt ℝ ∞ (fun t => X (L.symm (c t))) t₀ := by
    have hX : ContDiffAt ℝ ∞ X (L.symm (c t₀)) := by
      rw [back]
      exact Xsmooth
    have hS : ContDiffAt ℝ ∞ L.symm (c t₀) := by
      rw [← value]
      exact inverse
    exact hX.comp t₀ (hS.comp t₀ csmooth)
  exact target.congr_of_eventuallyEq germ

/-- **The one-valued level circle is a smooth embedded loop over the standard circle.** -/
theorem lemma110_rado_level_loop {X : ℂ → Fin 3 → ℝ} {Γ : Set ℂ} {r : ℝ} (hr : 0 < r)
    (compact : IsCompact Γ) (smooth : ∀ z ∈ Γ, ContDiffAt ℝ ∞ X z)
    (level : ∀ z ∈ Γ, ‖spatialGraphProjection 0 1 (X z)‖ = r)
    (oneValued : InjOn (fun z => spatialGraphProjection 0 1 (X z)) Γ)
    (onto : ∀ w : ℂ, ‖w‖ = r → ∃ z ∈ Γ, spatialGraphProjection 0 1 (X z) = w)
    (regular : ∀ z ∈ Γ,
      Function.Injective (fderiv ℝ (fun z => spatialGraphProjection 0 1 (X z)) z)) :
    ∃ γ : freeLoop 𝔼, IsSmoothEmbeddedLoop (E := 𝔼) γ ∧
      (∀ θ, spatialGraphProjection 0 1 (surfaceCartesianEquiv (γ θ)) =
        (r : ℂ) * (AddCircle.toCircle θ : ℂ)) ∧
      ∀ z ∈ Γ, ∃ θ, surfaceCartesianEquiv (γ θ) = X z := by
  classical
  let q : ℂ → ℂ := fun z => spatialGraphProjection 0 1 (X z)
  let φ : ℂ → ℂ := Function.invFunOn q Γ
  have φmem : ∀ w : ℂ, ‖w‖ = r → φ w ∈ Γ := fun w hw => Function.invFunOn_mem (onto w hw)
  have φright : ∀ w : ℂ, ‖w‖ = r → q (φ w) = w := fun w hw => Function.invFunOn_eq (onto w hw)
  have φleft : ∀ z ∈ Γ, φ (q z) = z := fun z hz => oneValued.leftInvOn_invFunOn hz
  have qcont : ∀ z ∈ Γ, ContinuousAt q z := fun z hz =>
    (spatialGraphProjection 0 1).continuous.continuousAt.comp (smooth z hz).continuousAt
  have sphereNorm : ∀ w ∈ sphere (0:ℂ) r, ‖w‖ = r := fun w hw => mem_sphere_zero_iff_norm.mp hw
  have φcont : ContinuousOn φ (sphere (0:ℂ) r) := by
    intro w hw
    apply lemma110_rado_continuousWithinAt_of_injOn compact qcont oneValued hw
      (fun z hz => φmem z (sphereNorm z hz))
    exact continuousWithinAt_id.congr (fun z hz => φright z (sphereNorm z hz))
      (φright w (sphereNorm w hw))
  -- the standard parametrization of the circle of radius `r`
  let c : ℝ → ℂ := fun t => (r : ℂ) * circleMap 0 1 (2*Real.pi*t)
  have cnorm : ∀ t, ‖c t‖ = r := fun t => by
    simp only [c, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      norm_circleMap_zero, abs_one, mul_one]
  have csmooth : ContDiff ℝ ∞ c :=
    contDiff_const.mul ((contDiff_circleMap 0 1).comp (contDiff_const.mul contDiff_id))
  have φccont : Continuous (fun t => φ (c t)) :=
    φcont.comp_continuous csmooth.continuous (fun t => mem_sphere_zero_iff_norm.mpr (cnorm t))
  have localSmooth : ∀ t₀ : ℝ, ContDiffAt ℝ ∞ (fun t => X (φ (c t))) t₀ := by
    intro t₀
    have hz₀ : φ (c t₀) ∈ Γ := φmem _ (cnorm t₀)
    exact lemma110_rado_section_contDiffAt (q := q) (σ := fun t => φ (c t)) rfl
      ((spatialGraphProjection 0 1).contDiff.contDiffAt.comp _ (smooth _ hz₀)) (regular _ hz₀)
      (smooth _ hz₀) csmooth.contDiffAt φccont.continuousAt
      (Eventually.of_forall fun t => φright _ (cnorm t))
  have smoothReal : ContDiff ℝ ∞ (fun t => coordinateToEuclidean (X (φ (c t)))) :=
    contDiff_iff_contDiffAt.mpr fun t =>
      coordinateToEuclidean.contDiff.contDiffAt.comp t (localSmooth t)
  -- the loop
  have onSphere : ∀ θ : loopCircle, (r : ℂ) * (AddCircle.toCircle θ : ℂ) ∈ sphere (0:ℂ) r :=
    fun θ => mem_sphere_zero_iff_norm.mpr (lemma110_rado_norm_circle hr.le θ)
  have Xφcont : ContinuousOn (fun w => X (φ w)) (sphere (0:ℂ) r) := fun w hw =>
    ContinuousAt.comp_continuousWithinAt (g := X) (f := φ) (x := w)
      (smooth _ (φmem w (sphereNorm w hw))).continuousAt (φcont w hw)
  let γfun : loopCircle → 𝔼 := fun θ =>
    coordinateToEuclidean (X (φ ((r : ℂ) * (AddCircle.toCircle θ : ℂ))))
  have γcont : Continuous γfun :=
    coordinateToEuclidean.continuous.comp (Xφcont.comp_continuous
      (continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle)) onSphere)
  let γ : freeLoop 𝔼 := ⟨γfun, γcont⟩
  have γvalue : ∀ θ, γ θ =
      coordinateToEuclidean (X (φ ((r : ℂ) * (AddCircle.toCircle θ : ℂ)))) := fun θ => rfl
  have circle : ∀ θ, spatialGraphProjection 0 1 (surfaceCartesianEquiv (γ θ)) =
      (r : ℂ) * (AddCircle.toCircle θ : ℂ) := by
    intro θ
    rw [γvalue, surfaceCartesian_toEuclidean]
    exact φright _ (lemma110_rado_norm_circle hr.le θ)
  have γreal : (fun t : ℝ => γ (t : loopCircle)) = fun t => coordinateToEuclidean (X (φ (c t))) := by
    funext t
    rw [γvalue, ← circle_map_add_circle_parameter]
  refine ⟨γ, ⟨?_, ?_, ?_⟩, circle, ?_⟩
  · rw [γreal]
    exact smoothReal.contMDiff
  · apply (Continuous.isClosedEmbedding γ.continuous ?_).isEmbedding
    intro θ₁ θ₂ h
    have h' := congrArg (fun x => spatialGraphProjection 0 1 (surfaceCartesianEquiv x)) h
    simp only [circle] at h'
    have e := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') h'
    exact AddCircle.injective_toCircle one_ne_zero (Circle.coe_injective e)
  · intro t ht
    have e2 : fderiv ℝ (fun s : ℝ => γ (s : loopCircle)) t 1 =
        mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,𝔼) (fun s : ℝ => γ (s : loopCircle)) t 1 := by
      rw [mfderiv_eq_fderiv]
      rfl
    have h1 : fderiv ℝ (fun s : ℝ => γ (s : loopCircle)) t 1 = 0 := by
      rw [e2]
      exact ht
    rw [γreal] at h1
    let P : 𝔼 →L[ℝ] ℂ :=
      (spatialGraphProjection 0 1).comp surfaceCartesianEquiv.toContinuousLinearMap
    have comp : (fun s => P (coordinateToEuclidean (X (φ (c s))))) = c := by
      funext s
      show spatialGraphProjection 0 1
        (surfaceCartesianEquiv (coordinateToEuclidean (X (φ (c s))))) = c s
      rw [surfaceCartesian_toEuclidean]
      exact φright _ (cnorm s)
    have diff : DifferentiableAt ℝ (fun s => coordinateToEuclidean (X (φ (c s)))) t :=
      smoothReal.differentiable (by simp) t
    have chain : fderiv ℝ (fun s => P (coordinateToEuclidean (X (φ (c s))))) t =
        P.comp (fderiv ℝ (fun s => coordinateToEuclidean (X (φ (c s)))) t) :=
      (P.hasFDerivAt.comp t diff.hasFDerivAt).fderiv
    have zero : fderiv ℝ c t 1 = 0 := by
      rw [← comp, chain, ContinuousLinearMap.comp_apply, h1, map_zero]
    have hc : HasDerivAt c ((r : ℂ) * ((2*Real.pi*1) • (circleMap 0 1 (2*Real.pi*t) * I))) t :=
      (HasDerivAt.scomp t (hasDerivAt_circleMap 0 1 (2*Real.pi*t))
        ((hasDerivAt_id t).const_mul (2*Real.pi))).const_mul (r : ℂ)
    rw [fderiv_apply_one_eq_deriv, hc.deriv] at zero
    have nz : (r : ℂ) * ((2*Real.pi*1) • (circleMap 0 1 (2*Real.pi*t) * I)) ≠ 0 := by
      apply mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')
      apply smul_ne_zero (by positivity)
      exact mul_ne_zero (circleMap_ne_center one_ne_zero) I_ne_zero
    exact nz zero
  · intro z hz
    obtain ⟨θ, hθ⟩ := lemma110_rado_sphere_parameter (level z hz)
    refine ⟨θ, ?_⟩
    rw [γvalue, surfaceCartesian_toEuclidean, hθ]
    exact congrArg X (φleft z hz)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.lemma110_rado_sphere_parameter
#print axioms TwoAxisHelicoid.lemma110_rado_section_contDiffAt
#print axioms TwoAxisHelicoid.lemma110_rado_level_loop
