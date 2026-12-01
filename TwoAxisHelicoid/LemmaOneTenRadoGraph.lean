import TwoAxisHelicoid.EuclideanMorreyCircleGraph
import TwoAxisHelicoid.EuclideanMorreyCoordinateData
import TwoAxisHelicoid.HarmonicCircleFullRank
import TwoAxisHelicoid.ConformalMinimalGraphContact
import TwoAxisHelicoid.LemmaOneTenRadoMaximum

/-!
# The Morrey disk spanning a loop over a circle is a minimal graph up to the boundary

CM II Lemma 1.10 uses Radó's theorem: a minimal disk spanning a loop that is a graph over a
circle is a graph over the disk. For the actual Euclidean Morrey disk this is
`euclidean_morrey_circle_projection_graph`. Here the same Morrey disk is turned into the graph
data needed for the comparison argument (`lemma110_rado_morrey_graph`): for a smooth embedded loop
`γ` with `Π(γ θ) = r e^{2πiθ}` there is `G : ℂ → ℝ³`, continuous on the closed disk `D̄_r`, with
`Π (G w) = w`, `G (r e^{2πiθ}) = γ θ` on the boundary circle, and whose height `w ↦ G w 2` is
real analytic on the open disk `D_r` and solves the minimal surface equation there.

The full rank of the projected harmonic map (`harmonic_monotone_circle_full_rank`) gives an
analytic local inverse, the boundary trace (`morrey_trace_real_phase`) identifies the boundary
values, and continuity up to the boundary follows from compactness and the injectivity of `Π`
on the Morrey disk (`lemma110_rado_continuousWithinAt_of_injOn`). The minimal surface equation
is `harmonic_immersion_graph_operator_zero`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Complex Metric Function Topology Filter InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open scoped Topology ContDiff

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- If the horizontal projection of `D` is injective, its horizontal minor does not vanish. -/
theorem lemma110_rado_minor_ne_zero (D : ℂ →L[ℝ] (Fin 3 → ℝ))
    (hi : Function.Injective ((spatialGraphProjection 0 1).comp D)) :
    horizontalMinor (D 1) (D I) ≠ 0 := by
  intro h
  unfold horizontalMinor at h
  have formula (v : ℂ) : (spatialGraphProjection 0 1).comp D v =
      ⟨v.re * D 1 0 + v.im * D I 0, v.re * D 1 1 + v.im * D I 1⟩ := by
    rw [ContinuousLinearMap.comp_apply, real_linear_complex_expansion D v]
    apply Complex.ext
    · show (v.re • D 1 + v.im • D I) 0 = v.re * D 1 0 + v.im * D I 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · show (v.re • D 1 + v.im • D I) 1 = v.re * D 1 1 + v.im * D I 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have kill (v : ℂ) (hv : (spatialGraphProjection 0 1).comp D v = 0) : v = 0 :=
    hi (hv.trans (map_zero _).symm)
  have v1 : (⟨D I 0, -D 1 0⟩ : ℂ) = 0 := kill _ (by
    rw [formula]
    apply Complex.ext
    · show D I 0 * D 1 0 + -D 1 0 * D I 0 = 0
      ring
    · show D I 0 * D 1 1 + -D 1 0 * D I 1 = 0
      linear_combination -h)
  have v2 : (⟨D I 1, -D 1 1⟩ : ℂ) = 0 := kill _ (by
    rw [formula]
    apply Complex.ext
    · show D I 1 * D 1 0 + -D 1 1 * D I 0 = 0
      linear_combination h
    · show D I 1 * D 1 1 + -D 1 1 * D I 1 = 0
      ring)
  have a : D I 0 = 0 := congrArg Complex.re v1
  have b : -D 1 0 = 0 := congrArg Complex.im v1
  have c : D I 1 = 0 := congrArg Complex.re v2
  have d : -D 1 1 = 0 := congrArg Complex.im v2
  have one : (1 : ℂ) = 0 := kill 1 (by
    rw [formula]
    apply Complex.ext
    · show (1:ℂ).re * D 1 0 + (1:ℂ).im * D I 0 = 0
      simp only [Complex.one_re, Complex.one_im, a]
      linarith
    · show (1:ℂ).re * D 1 1 + (1:ℂ).im * D I 1 = 0
      simp only [Complex.one_re, Complex.one_im, c]
      linarith)
  exact one_ne_zero one

/-- **Radó's graph for the Morrey disk, up to the boundary.** -/
theorem lemma110_rado_morrey_graph (γ : freeLoop 𝔼)
    (smoothEmbedded : IsSmoothEmbeddedLoop (E := 𝔼) γ) {r : ℝ} (hr : 0 < r)
    (circle : ∀ θ : loopCircle, spatialGraphProjection 0 1 (surfaceCartesianEquiv (γ θ)) =
      (r : ℂ) * (AddCircle.toCircle θ : ℂ)) :
    ∃ G : ℂ → Fin 3 → ℝ, ContinuousOn G (closedBall 0 r) ∧
      (∀ w ∈ closedBall (0:ℂ) r, spatialGraphProjection 0 1 (G w) = w) ∧
      (∀ θ : loopCircle, G ((r : ℂ) * (AddCircle.toCircle θ : ℂ)) = surfaceCartesianEquiv (γ θ)) ∧
      ∀ w ∈ ball (0:ℂ) r, AnalyticAt ℝ (fun x => G x 2) w ∧
        cartesianMinimalGraphOperator (fun x => G x 2) w = 0 := by
  classical
  have rne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let P : 𝔼 →L[ℝ] ℂ :=
    (r⁻¹ : ℝ) • (spatialGraphProjection 0 1).comp surfaceCartesianEquiv.toContinuousLinearMap
  have Pvalue (x : 𝔼) : P x = (r⁻¹ : ℝ) • spatialGraphProjection 0 1 (surfaceCartesianEquiv x) :=
    rfl
  have circleP : ∀ θ : loopCircle, P (γ θ) = (AddCircle.toCircle θ : ℂ) := by
    intro θ
    rw [Pvalue, circle θ, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hr.ne', Complex.ofReal_one, one_mul]
  obtain ⟨u, U, hu, extension⟩ := euclidean_morrey_smooth_disk_exists γ smoothEmbedded
  obtain ⟨ψ₀, continuousψ₀, sign, boundaryValue⟩ := morrey_trace_real_phase hu extension
  let Fp : ℂ → ℂ := P ∘ U
  let ψ : ℝ → ℝ := fun θ => 2*Real.pi*ψ₀ (θ/(2*Real.pi))
  have positive : (0:ℝ) < 2*Real.pi := Real.two_pi_pos
  have continuousF : ContinuousOn Fp (closedBall 0 1) :=
    P.continuous.comp_continuousOn (morrey_extension_continuous_closedDisk extension)
  have harmonicF : HarmonicOnNhd Fp (ball 0 1) := fun z hz =>
    (euclidean_morrey_extension_harmonic hu extension hz).comp_CLM P
  have continuousψ : Continuous ψ :=
    continuous_const.mul (continuousψ₀.comp (continuous_id.div_const _))
  have boundary : ∀ θ, Fp (circleMap 0 1 θ) = circleMap 0 1 (ψ θ) := by
    intro θ
    have scale : 2*Real.pi*(θ/(2*Real.pi)) = θ := by field_simp
    have value := boundaryValue (θ/(2*Real.pi))
    rw [scale] at value
    change P (U (circleMap 0 1 θ)) = circleMap 0 1 (2*Real.pi*ψ₀ (θ/(2*Real.pi)))
    rw [value, circleP]
    exact (circle_map_add_circle_parameter (ψ₀ (θ/(2*Real.pi)))).symm
  have shift (θ : ℝ) : (θ+2*Real.pi)/(2*Real.pi) = θ/(2*Real.pi)+1 := by field_simp
  have orientation : (Monotone ψ ∧ ∀ θ, ψ (θ+2*Real.pi) = ψ θ+2*Real.pi) ∨
      (Antitone ψ ∧ ∀ θ, ψ (θ+2*Real.pi) = ψ θ-2*Real.pi) := by
    rcases sign with ⟨mono, period⟩ | ⟨anti, period⟩
    · left
      refine ⟨fun a b ordered => ?_, fun θ => ?_⟩
      · exact mul_le_mul_of_nonneg_left
          (mono (div_le_div_of_nonneg_right ordered positive.le)) positive.le
      · change 2*Real.pi*ψ₀ ((θ+2*Real.pi)/(2*Real.pi)) =
          2*Real.pi*ψ₀ (θ/(2*Real.pi))+2*Real.pi
        rw [shift, period]
        ring
    · right
      refine ⟨fun a b ordered => ?_, fun θ => ?_⟩
      · exact mul_le_mul_of_nonneg_left
          (anti (div_le_div_of_nonneg_right ordered positive.le)) positive.le
      · change 2*Real.pi*ψ₀ ((θ+2*Real.pi)/(2*Real.pi)) =
          2*Real.pi*ψ₀ (θ/(2*Real.pi))-2*Real.pi
        rw [shift, period]
        ring
  obtain ⟨e, he⟩ :=
    harmonic_monotone_circle_homeomorph continuousF harmonicF continuousψ orientation boundary
  have fullRank : ∀ ζ ∈ ball (0:ℂ) 1, Function.Injective (fderiv ℝ Fp ζ) := fun ζ hζ =>
    harmonic_monotone_circle_full_rank continuousF harmonicF continuousψ orientation boundary hζ
  -- Cartesian coordinates of the Morrey disk
  let W : ℂ → Fin 3 → ℝ := fun ζ => surfaceCartesianEquiv (U ζ)
  have projW (ζ : ℂ) : spatialGraphProjection 0 1 (W ζ) = (r : ℝ) • Fp ζ := by
    change spatialGraphProjection 0 1 (surfaceCartesianEquiv (U ζ)) =
      (r : ℝ) • ((r⁻¹ : ℝ) • spatialGraphProjection 0 1 (surfaceCartesianEquiv (U ζ)))
    rw [smul_inv_smul₀ hr.ne']
  have Wcont : ContinuousOn W (closedBall 0 1) :=
    surfaceCartesianEquiv.continuous.comp_continuousOn
      (morrey_extension_continuous_closedDisk extension)
  have interior (ζ : ℂ) (hζ : ζ ∈ ball (0:ℂ) 1) : ‖spatialGraphProjection 0 1 (W ζ)‖ < r := by
    have hmem : Fp ζ ∈ ball (0:ℂ) 1 := by
      have := (e ⟨ζ, hζ⟩).2
      rwa [he] at this
    rw [projW, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have : ‖Fp ζ‖ < 1 := mem_ball_zero_iff.mp hmem
    nlinarith
  have sphereParam (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
      circleMap 0 1 (2*Real.pi*(Complex.arg ζ/(2*Real.pi))) = ζ := by
    have scale : 2*Real.pi*(Complex.arg ζ/(2*Real.pi)) = Complex.arg ζ := by field_simp
    rw [scale, circleMap_zero]
    have := Complex.norm_mul_exp_arg_mul_I ζ
    rw [hζ] at this
    exact this
  have boundaryLoop (ζ : ℂ) (hζ : ‖ζ‖ = 1) : ∃ θ : loopCircle, U ζ = γ θ := by
    refine ⟨((ψ₀ (Complex.arg ζ/(2*Real.pi)) : ℝ) : loopCircle), ?_⟩
    have := boundaryValue (Complex.arg ζ/(2*Real.pi))
    rwa [sphereParam ζ hζ] at this
  have boundaryNorm (ζ : ℂ) (hζ : ‖ζ‖ = 1) : ‖spatialGraphProjection 0 1 (W ζ)‖ = r := by
    obtain ⟨θ, hθ⟩ := boundaryLoop ζ hζ
    show ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv (U ζ))‖ = r
    rw [hθ, circle θ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      Circle.norm_coe, mul_one]
  have normCases (ζ : ℂ) (hζ : ζ ∈ closedBall (0:ℂ) 1) : ζ ∈ ball (0:ℂ) 1 ∨ ‖ζ‖ = 1 := by
    rcases (mem_closedBall_zero_iff.mp hζ).lt_or_eq with h | h
    · exact Or.inl (mem_ball_zero_iff.mpr h)
    · exact Or.inr h
  -- the projection is injective on the closed Morrey disk
  have fiber (ζ₁ : ℂ) (h₁ : ζ₁ ∈ closedBall (0:ℂ) 1) (ζ₂ : ℂ) (h₂ : ζ₂ ∈ closedBall (0:ℂ) 1)
      (eq : spatialGraphProjection 0 1 (W ζ₁) = spatialGraphProjection 0 1 (W ζ₂)) :
      W ζ₁ = W ζ₂ := by
    rcases normCases ζ₁ h₁ with b₁ | s₁ <;> rcases normCases ζ₂ h₂ with b₂ | s₂
    · have hF : Fp ζ₁ = Fp ζ₂ := by
        rw [projW, projW] at eq
        exact smul_right_injective ℂ hr.ne' eq
      have he' : e ⟨ζ₁, b₁⟩ = e ⟨ζ₂, b₂⟩ := Subtype.ext (by rw [he, he]; exact hF)
      have hz := congrArg Subtype.val (e.injective he')
      simp only at hz
      rw [hz]
    · exfalso
      have a := interior ζ₁ b₁
      rw [eq, boundaryNorm ζ₂ s₂] at a
      exact lt_irrefl _ a
    · exfalso
      have a := interior ζ₂ b₂
      rw [← eq, boundaryNorm ζ₁ s₁] at a
      exact lt_irrefl _ a
    · obtain ⟨θ₁, hθ₁⟩ := boundaryLoop ζ₁ s₁
      obtain ⟨θ₂, hθ₂⟩ := boundaryLoop ζ₂ s₂
      have e1 : spatialGraphProjection 0 1 (W ζ₁) = (r : ℂ) * (AddCircle.toCircle θ₁ : ℂ) := by
        show spatialGraphProjection 0 1 (surfaceCartesianEquiv (U ζ₁)) = _
        rw [hθ₁, circle]
      have e2 : spatialGraphProjection 0 1 (W ζ₂) = (r : ℂ) * (AddCircle.toCircle θ₂ : ℂ) := by
        show spatialGraphProjection 0 1 (surfaceCartesianEquiv (U ζ₂)) = _
        rw [hθ₂, circle]
      rw [e1, e2] at eq
      have hθ : θ₁ = θ₂ := AddCircle.injective_toCircle one_ne_zero
        (Circle.coe_injective (mul_left_cancel₀ rne eq))
      show surfaceCartesianEquiv (U ζ₁) = surfaceCartesianEquiv (U ζ₂)
      rw [hθ₁, hθ₂, hθ]
  -- the projection of the closed Morrey disk is the closed disk
  have imageBall : ball (0:ℂ) r ⊆ (fun ζ => spatialGraphProjection 0 1 (W ζ)) '' closedBall 0 1 := by
    intro w hw
    have hw' : (r⁻¹ : ℝ) • w ∈ ball (0:ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      have := mem_ball_zero_iff.mp hw
      rw [inv_mul_lt_iff₀ hr]
      linarith
    refine ⟨(e.symm ⟨(r⁻¹ : ℝ) • w, hw'⟩ : ℂ),
      ball_subset_closedBall (e.symm ⟨(r⁻¹ : ℝ) • w, hw'⟩).2, ?_⟩
    show spatialGraphProjection 0 1 (W (e.symm ⟨(r⁻¹ : ℝ) • w, hw'⟩ : ℂ)) = w
    rw [projW, ← he, e.apply_symm_apply]
    show (r : ℝ) • ((r⁻¹ : ℝ) • w) = w
    rw [smul_inv_smul₀ hr.ne']
  have compactImage : IsCompact
      ((fun ζ => spatialGraphProjection 0 1 (W ζ)) '' closedBall (0:ℂ) 1) :=
    (isCompact_closedBall 0 1).image_of_continuousOn
      ((spatialGraphProjection 0 1).continuous.comp_continuousOn Wcont)
  have imageClosed : closedBall (0:ℂ) r ⊆
      (fun ζ => spatialGraphProjection 0 1 (W ζ)) '' closedBall 0 1 := by
    rw [← closure_ball (0:ℂ) hr.ne']
    exact closure_minimal imageBall compactImage.isClosed
  have chooser : ∀ w : ℂ, ∃ ζ : ℂ, w ∈ closedBall (0:ℂ) r →
      ζ ∈ closedBall (0:ℂ) 1 ∧ spatialGraphProjection 0 1 (W ζ) = w := by
    intro w
    by_cases hw : w ∈ closedBall (0:ℂ) r
    · obtain ⟨ζ, hζ, h⟩ := imageClosed hw
      exact ⟨ζ, fun _ => ⟨hζ, h⟩⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose σ hσ using chooser
  let G : ℂ → Fin 3 → ℝ := fun w => W (σ w)
  have Gproj : ∀ w ∈ closedBall (0:ℂ) r, spatialGraphProjection 0 1 (G w) = w :=
    fun w hw => (hσ w hw).2
  -- continuity up to the boundary
  have compactW : IsCompact (W '' closedBall (0:ℂ) 1) :=
    (isCompact_closedBall 0 1).image_of_continuousOn Wcont
  have injW : InjOn (spatialGraphProjection 0 1) (W '' closedBall (0:ℂ) 1) := by
    rintro _ ⟨ζ₁, h₁, rfl⟩ _ ⟨ζ₂, h₂, rfl⟩ eq
    exact fiber ζ₁ h₁ ζ₂ h₂ eq
  have Gcont : ContinuousOn G (closedBall (0:ℂ) r) := by
    intro w hw
    apply lemma110_rado_continuousWithinAt_of_injOn compactW
      (fun x _ => (spatialGraphProjection 0 1).continuous.continuousAt) injW hw
      (fun x hx => ⟨σ x, (hσ x hx).1, rfl⟩)
    exact continuousWithinAt_id.congr (fun x hx => Gproj x hx) (Gproj w hw)
  -- boundary values
  have Gloop : ∀ θ : loopCircle,
      G ((r : ℂ) * (AddCircle.toCircle θ : ℂ)) = surfaceCartesianEquiv (γ θ) := by
    intro θ
    have hwr : ‖(r : ℂ) * (AddCircle.toCircle θ : ℂ)‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Circle.norm_coe, mul_one]
    have hwc : (r : ℂ) * (AddCircle.toCircle θ : ℂ) ∈ closedBall (0:ℂ) r :=
      mem_closedBall_zero_iff.mpr hwr.le
    obtain ⟨hσ1, hσ2⟩ := hσ _ hwc
    rcases normCases _ hσ1 with inside | onSphere
    · exfalso
      have a := interior _ inside
      rw [hσ2, hwr] at a
      exact lt_irrefl _ a
    · obtain ⟨θ', hθ'⟩ := boundaryLoop _ onSphere
      have e1 : spatialGraphProjection 0 1 (W (σ ((r : ℂ) * (AddCircle.toCircle θ : ℂ)))) =
          (r : ℂ) * (AddCircle.toCircle θ' : ℂ) := by
        show spatialGraphProjection 0 1 (surfaceCartesianEquiv (U _)) = _
        rw [hθ', circle]
      rw [hσ2] at e1
      have hθ : θ' = θ := (AddCircle.injective_toCircle one_ne_zero
        (Circle.coe_injective (mul_left_cancel₀ rne e1))).symm
      show surfaceCartesianEquiv (U (σ _)) = _
      rw [hθ', hθ]
  -- analyticity and the minimal surface equation on the open disk
  have Wanalytic : ∀ ζ ∈ ball (0:ℂ) 1, AnalyticAt ℝ W ζ := fun ζ hζ =>
    analyticAt_pi_iff.mpr fun j =>
      _root_.HarmonicAt.analyticAt ((euclidean_morrey_extension_coordinate_data hu extension hζ).1 j)
  have analyticMinimal : ∀ w ∈ ball (0:ℂ) r, AnalyticAt ℝ (fun x => G x 2) w ∧
      cartesianMinimalGraphOperator (fun x => G x 2) w = 0 := by
    intro w hw
    obtain ⟨ζ, hζ1, hζw'⟩ := imageClosed (ball_subset_closedBall hw)
    have hζw : spatialGraphProjection 0 1 (W ζ) = w := hζw'
    have hζ : ζ ∈ ball (0:ℂ) 1 := by
      rcases normCases ζ hζ1 with h | h
      · exact h
      · exfalso
        have a := boundaryNorm ζ h
        rw [hζw] at a
        have b := mem_ball_zero_iff.mp hw
        linarith
    let Q : ℂ → ℂ := fun x => spatialGraphProjection 0 1 (W x)
    have Qanalytic : AnalyticAt ℝ Q ζ :=
      ((spatialGraphProjection 0 1).analyticAt _).comp (Wanalytic ζ hζ)
    have Fpdiff : DifferentiableAt ℝ Fp ζ := (harmonicF ζ hζ).1.differentiableAt two_ne_zero
    have Qeq : Q = fun x => (r : ℝ) • Fp x := funext projW
    have Qrank : Function.Injective (fderiv ℝ Q ζ) := by
      rw [Qeq, fderiv_fun_const_smul Fpdiff]
      intro a b hab
      exact fullRank ζ hζ (smul_right_injective ℂ hr.ne' hab)
    let D' : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (fderiv ℝ Q ζ).toLinearMap
      ⟨Qrank, LinearMap.injective_iff_surjective.mp Qrank⟩).toContinuousLinearEquiv
    have Qω : ContDiffAt ℝ ω Q ζ := Qanalytic.contDiffAt
    have hD' : HasFDerivAt Q (D' : ℂ →L[ℝ] ℂ) ζ := Qanalytic.differentiableAt.hasFDerivAt
    let L := Qω.toOpenPartialHomeomorph Q hD' (by simp)
    have source : ζ ∈ L.source := Qω.mem_toOpenPartialHomeomorph_source hD' (by simp)
    have Linverse : AnalyticAt ℝ L.symm (Q ζ) := (Qω.to_localInverse hD' (by simp)).analyticAt
    have Qζ : Q ζ = w := hζw
    have target : w ∈ L.target := by
      rw [← Qζ]
      exact Qω.image_mem_toOpenPartialHomeomorph_target hD' (by simp)
    have back : L.symm w = ζ := by
      rw [← Qζ]
      exact L.left_inv source
    have symmCont : ContinuousAt L.symm w := L.continuousAt_symm target
    have germ : (fun x => G x) =ᶠ[𝓝 w] fun x => W (L.symm x) := by
      have inBall : ∀ᶠ x in 𝓝 w, L.symm x ∈ ball (0:ℂ) 1 :=
        symmCont.eventually (isOpen_ball.mem_nhds (by rw [back]; exact hζ))
      filter_upwards [L.open_target.mem_nhds target, inBall, isOpen_ball.mem_nhds hw]
        with x hxt hxb hxr
      have e1 : spatialGraphProjection 0 1 (W (L.symm x)) = x := L.right_inv hxt
      exact fiber (σ x) (hσ x (ball_subset_closedBall hxr)).1 (L.symm x)
        (ball_subset_closedBall hxb) ((hσ x (ball_subset_closedBall hxr)).2.trans e1.symm)
    have Gw : AnalyticAt ℝ (fun x => G x 2) w := by
      have h1 : AnalyticAt ℝ (fun x => W (L.symm x)) w := by
        have hW : AnalyticAt ℝ W (L.symm w) := by
          rw [back]
          exact Wanalytic ζ hζ
        have hL : AnalyticAt ℝ L.symm w := by
          rw [← Qζ]
          exact Linverse
        exact hW.comp hL
      have h2 : AnalyticAt ℝ (fun x => W (L.symm x) 2) w :=
        ((ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).analyticAt _).comp h1
      exact h2.congr (germ.mono fun x (hx : G x = W (L.symm x)) => (congrFun hx 2).symm)
    have minimal : cartesianMinimalGraphOperator (fun x => G x 2) w = 0 := by
      have coord := euclidean_morrey_extension_coordinate_data hu extension hζ
      have Wdiff : DifferentiableAt ℝ W ζ := (Wanalytic ζ hζ).differentiableAt
      have chain : fderiv ℝ Q ζ = (spatialGraphProjection 0 1).comp (fderiv ℝ W ζ) :=
        ((spatialGraphProjection 0 1).hasFDerivAt.comp ζ Wdiff.hasFDerivAt).fderiv
      have minor : horizontalMinor (planePartial 1 W ζ) (planePartial I W ζ) ≠ 0 :=
        lemma110_rado_minor_ne_zero (fderiv ℝ W ζ) (by rw [← chain]; exact Qrank)
      have onGraph : ∀ᶠ x in 𝓝 ζ,
          W x 2 = (fun y => G y 2) (spatialGraphProjection 0 1 (W x)) := by
        filter_upwards [isOpen_ball.mem_nhds hζ] with x hx
        have hxr : spatialGraphProjection 0 1 (W x) ∈ closedBall (0:ℂ) r :=
          mem_closedBall_zero_iff.mpr (interior x hx).le
        have hfib := fiber x (ball_subset_closedBall hx) (σ (spatialGraphProjection 0 1 (W x)))
          (hσ _ hxr).1 (hσ _ hxr).2.symm
        show W x 2 = W (σ (spatialGraphProjection 0 1 (W x))) 2
        exact congrFun hfib 2
      have result := harmonic_immersion_graph_operator_zero (X := W) (g := fun y => G y 2)
        (z := ζ) coord.1 coord.2 (by rw [hζw]; exact Gw) minor onGraph
      rwa [hζw] at result
    exact ⟨Gw, minimal⟩
  exact ⟨G, Gcont, Gproj, Gloop, analyticMinimal⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.lemma110_rado_minor_ne_zero
#print axioms TwoAxisHelicoid.lemma110_rado_morrey_graph
