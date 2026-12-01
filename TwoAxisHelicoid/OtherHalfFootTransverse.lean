import TwoAxisHelicoid.OtherHalfLemmaA
import TwoAxisHelicoid.TubeNormalCoordinates
import TwoAxisHelicoid.TubePushOffDistance
import TwoAxisHelicoid.StableUniversalCurvatureEstimate
import TwoAxisHelicoid.TubeChartTilt

/-!
# Node D6 (Part 1): 2-valued graph specification and exact vertical foot transversality (X22)

Defines `otherHalfCs`, `otherHalfEpsS`, `OtherHalfTwoValuedGraph`, `otherHalfTwoValuedImage`,
`otherHalfInnerE0`, `otherHalfHorizProj`, and proves `otherHalf_foot_transversality_vertical`
(exact parabolic vertical perturbation producing an interior transverse foot `φ z₀ ∈ E₀`,
vertical first-hit segment `e = t₁ • verticalUnit`, and push-off side matching at `z = 0`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Topology Function Metric InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace Manifold

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)
/-! ### 1. Constants and 2-valued graph specification -/

/-- Universal outer-radius factor `C_s > 2` for CM IV Lemma II.1.1. -/
def otherHalfCs : ℝ := 5 * 10 ^ 13 * universalStableCurvatureConstant

/-- Universal small-gradient parameter `ε_s > 0` for CM IV Lemma II.1.1. -/
def otherHalfEpsS : ℝ := 1 / 100000

theorem otherHalfCs_gt_two : 2 < otherHalfCs := by
  unfold otherHalfCs
  have hC : 1 ≤ universalStableCurvatureConstant := universalStableCurvatureConstant_ge_one
  linarith

theorem otherHalfEpsS_pos : 0 < otherHalfEpsS := by
  unfold otherHalfEpsS; norm_num

/-- A 2-valued graph `Sd` over the annulus `[r₀, 3 r₀] × [θ₀, θ₀ + 4π]` with negative separation
`w < 0`, cone bound `|u(ρ, φ)| ≤ ρ`, and oscillation bound `≤ 40 * otherHalfEpsS * r₀`. -/
structure OtherHalfTwoValuedGraph (r₀ θ₀ : ℝ) (u : ℝ × ℝ → ℝ) : Prop where
  r₀_pos : 0 < r₀
  continuousU : ContinuousOn u (Icc r₀ (3 * r₀) ×ˢ Icc θ₀ (θ₀ + 4 * Real.pi))
  strictSep : ∀ ρ ∈ Icc r₀ (3 * r₀), ∀ φ ∈ Icc θ₀ (θ₀ + 2 * Real.pi),
    u (ρ, φ + 2 * Real.pi) < u (ρ, φ)
  coneBound : ∀ ρ ∈ Icc r₀ (3 * r₀), ∀ φ ∈ Icc θ₀ (θ₀ + 4 * Real.pi), |u (ρ, φ)| ≤ ρ
  oscBound : ∀ ρ₁ ∈ Icc r₀ (3 * r₀), ∀ φ₁ ∈ Icc θ₀ (θ₀ + 4 * Real.pi),
    ∀ ρ₂ ∈ Icc r₀ (3 * r₀), ∀ φ₂ ∈ Icc θ₀ (θ₀ + 4 * Real.pi),
      |u (ρ₁, φ₁) - u (ρ₂, φ₂)| ≤ 40 * otherHalfEpsS * r₀

/-- Convenience constructor deriving `oscBound` from a polar Lipschitz / gradient bound `≤ ε_s`. -/
theorem OtherHalfTwoValuedGraph.of_lipPolar {r₀ θ₀ : ℝ} {u : ℝ × ℝ → ℝ}
    (hr₀ : 0 < r₀)
    (hcont : ContinuousOn u (Icc r₀ (3 * r₀) ×ˢ Icc θ₀ (θ₀ + 4 * Real.pi)))
    (hsep : ∀ ρ ∈ Icc r₀ (3 * r₀), ∀ φ ∈ Icc θ₀ (θ₀ + 2 * Real.pi),
      u (ρ, φ + 2 * Real.pi) < u (ρ, φ))
    (hcone : ∀ ρ ∈ Icc r₀ (3 * r₀), ∀ φ ∈ Icc θ₀ (θ₀ + 4 * Real.pi), |u (ρ, φ)| ≤ ρ)
    (hlip : ∀ ρ₁ ∈ Icc r₀ (3 * r₀), ∀ φ₁ ∈ Icc θ₀ (θ₀ + 4 * Real.pi),
      ∀ ρ₂ ∈ Icc r₀ (3 * r₀), ∀ φ₂ ∈ Icc θ₀ (θ₀ + 4 * Real.pi),
        |u (ρ₁, φ₁) - u (ρ₂, φ₂)| ≤ otherHalfEpsS * (|ρ₁ - ρ₂| + 3 * r₀ * |φ₁ - φ₂|)) :
    OtherHalfTwoValuedGraph r₀ θ₀ u where
  r₀_pos := hr₀
  continuousU := hcont
  strictSep := hsep
  coneBound := hcone
  oscBound := fun ρ₁ hρ₁ φ₁ hφ₁ ρ₂ hρ₂ φ₂ hφ₂ => by
    have h1 := hlip ρ₁ hρ₁ φ₁ hφ₁ ρ₂ hρ₂ φ₂ hφ₂
    have hρdiff : |ρ₁ - ρ₂| ≤ 2 * r₀ := abs_le.mpr ⟨by linarith [hρ₁.1, hρ₂.2], by linarith [hρ₁.2, hρ₂.1]⟩
    have hφdiff : |φ₁ - φ₂| ≤ 4 * Real.pi :=
      abs_le.mpr ⟨by linarith [hφ₁.1, hφ₂.2], by linarith [hφ₁.2, hφ₂.1]⟩
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hε : 0 < otherHalfEpsS := otherHalfEpsS_pos
    have hsum : |ρ₁ - ρ₂| + 3 * r₀ * |φ₁ - φ₂| ≤ 40 * r₀ := by nlinarith
    nlinarith

/-- Spatial image of the 2-valued graph `Sd` in `𝔼`. -/
def otherHalfTwoValuedImage (r₀ θ₀ : ℝ) (u : ℝ × ℝ → ℝ) : Set 𝔼 :=
  (fun x : ℝ × ℝ => coordinateToEuclidean (otherHalfBandMap (x.1, x.2, u x))) ''
    (Icc r₀ (3 * r₀) ×ˢ Icc θ₀ (θ₀ + 4 * Real.pi))

/-- The open inner region `E₀` trapped between the two sheets of `Sd` over `(r₀, 2 r₀) × (θ₀, θ₀ + 2π)`. -/
def otherHalfInnerE0 (r₀ θ₀ : ℝ) (u : ℝ × ℝ → ℝ) : Set 𝔼 :=
  coordinateToEuclidean '' otherHalfBandSpace r₀ (2 * r₀) θ₀ (θ₀ + 2 * Real.pi) u

theorem otherHalfTwoValued_norm_lt {r₀ θ₀ : ℝ} {u : ℝ × ℝ → ℝ}
    (hG : OtherHalfTwoValuedGraph r₀ θ₀ u) {x : ℝ × ℝ}
    (hx : x ∈ Icc r₀ (3 * r₀) ×ˢ Icc θ₀ (θ₀ + 4 * Real.pi)) :
    ‖coordinateToEuclidean (otherHalfBandMap (x.1, x.2, u x))‖ < 5 * r₀ := by
  have hsq : ‖coordinateToEuclidean (otherHalfBandMap (x.1, x.2, u x))‖ ^ 2 =
      x.1 ^ 2 + (u x) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change (x.1 * Real.cos x.2) ^ 2 + (x.1 * Real.sin x.2) ^ 2 + (u x) ^ 2 = _
    have hcs : Real.cos x.2 ^ 2 + Real.sin x.2 ^ 2 = 1 := Real.cos_sq_add_sin_sq x.2
    nlinarith
  have hcone : (u x) ^ 2 ≤ x.1 ^ 2 := by
    have h1 := abs_le.mp (hG.coneBound x.1 hx.1 x.2 hx.2)
    nlinarith [hG.r₀_pos, hx.1.1]
  have hlt : ‖coordinateToEuclidean (otherHalfBandMap (x.1, x.2, u x))‖ ^ 2 < (5 * r₀) ^ 2 := by
    nlinarith [hG.r₀_pos, hx.1.1, hx.1.2]
  nlinarith [norm_nonneg (coordinateToEuclidean (otherHalfBandMap (x.1, x.2, u x))), hG.r₀_pos]

theorem otherHalfInnerE0_norm_lt {r₀ θ₀ : ℝ} {u : ℝ × ℝ → ℝ}
    (hG : OtherHalfTwoValuedGraph r₀ θ₀ u) {P : 𝔼} (hP : P ∈ otherHalfInnerE0 r₀ θ₀ u) :
    ‖P‖ < 3 * r₀ := by
  rcases hP with ⟨Q, ⟨p, ⟨hρ, hφ, hlo, hhi⟩, rfl⟩, rfl⟩
  have hsq : ‖coordinateToEuclidean (otherHalfBandMap p)‖ ^ 2 = p.1 ^ 2 + p.2.2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change (p.1 * Real.cos p.2.1) ^ 2 + (p.1 * Real.sin p.2.1) ^ 2 + p.2.2 ^ 2 = _
    have hcs := Real.cos_sq_add_sin_sq p.2.1
    nlinarith
  have hc1 := abs_le.mp (hG.coneBound p.1 ⟨hρ.1.le, by linarith [hρ.2, hG.r₀_pos]⟩
    p.2.1 ⟨hφ.1.le, by linarith [hφ.2, Real.pi_pos]⟩)
  have hc2 := abs_le.mp (hG.coneBound p.1 ⟨hρ.1.le, by linarith [hρ.2, hG.r₀_pos]⟩
    (p.2.1 + 2 * Real.pi) ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2]⟩)
  have hlt : ‖coordinateToEuclidean (otherHalfBandMap p)‖ ^ 2 < (3 * r₀) ^ 2 := by
    nlinarith [hG.r₀_pos, hρ.1, hρ.2, hc1.1, hc1.2, hc2.1, hc2.2, hlo, hhi]
  nlinarith [norm_nonneg (coordinateToEuclidean (otherHalfBandMap p)), hG.r₀_pos]

/-- Horizontal projection `𝔼 →L[ℝ] ℂ` taking `(x₀, x₁, x₂)` to `x₀ + i x₁`. -/
def otherHalfHorizProj : 𝔼 →L[ℝ] ℂ :=
  (spatialGraphProjection 0 1).comp surfaceCartesianEquiv.toContinuousLinearMap

theorem otherHalfHorizProj_apply (x : 𝔼) :
    otherHalfHorizProj x = spatialGraphProjection 0 1 (surfaceCartesianEquiv x) := rfl

theorem otherHalfHorizProj_norm_le (x : 𝔼) : ‖otherHalfHorizProj x‖ ≤ ‖x‖ := by
  have hsq : ‖otherHalfHorizProj x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Complex.sq_norm, Complex.normSq_apply]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change (x 0) * (x 0) + (x 1) * (x 1) ≤ (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2
    nlinarith
  nlinarith [norm_nonneg (otherHalfHorizProj x), norm_nonneg x]

theorem otherHalf_verticalUnit_norm : ‖verticalUnit‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [verticalUnit, Fin.sum_univ_three]

theorem otherHalfHorizProj_verticalUnit : otherHalfHorizProj verticalUnit = 0 := by
  apply Complex.ext <;> simp [otherHalfHorizProj, spatialGraphProjection, verticalUnit,
    surfaceCartesianEquiv]

theorem otherHalfHorizProj_bandMap (p : ℝ × ℝ × ℝ) :
    otherHalfHorizProj (coordinateToEuclidean (otherHalfBandMap p)) =
      (p.1 : ℂ) * Complex.exp ((p.2.1 : ℂ) * I) := by
  rw [otherHalfHorizProj_apply, surfaceCartesian_toEuclidean]
  exact spatialGraphProjection_otherHalfBandMap p

theorem otherHalf_innerE0_mem_of_local {r₀ θ₀ : ℝ} {u : ℝ × ℝ → ℝ}
    {P : 𝔼} {ρ φ : ℝ} (hρ : ρ ∈ Ioo r₀ (2 * r₀)) (hφ : φ ∈ Ioo θ₀ (θ₀ + 2 * Real.pi))
    (hproj : otherHalfHorizProj P = (ρ : ℂ) * Complex.exp ((φ : ℂ) * I))
    (hlo : u (ρ, φ + 2 * Real.pi) < P 2) (hhi : P 2 < u (ρ, φ)) :
    P ∈ otherHalfInnerE0 r₀ θ₀ u := by
  refine ⟨otherHalfBandMap (ρ, φ, P 2), ⟨(ρ, φ, P 2), ⟨hρ, hφ, hlo, hhi⟩, rfl⟩, ?_⟩
  ext i
  fin_cases i
  · have hre := congrArg Complex.re hproj
    simp only [otherHalfHorizProj, ContinuousLinearMap.comp_apply, spatialGraphProjection,
      surfaceCartesianEquiv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero] at hre
    exact hre.symm
  · have him := congrArg Complex.im hproj
    simp only [otherHalfHorizProj, ContinuousLinearMap.comp_apply, spatialGraphProjection,
      surfaceCartesianEquiv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero] at him
    exact him.symm
  · rfl

theorem otherHalf_eq_bandMap_of_proj {P : 𝔼} {ρ φ : ℝ}
    (hproj : otherHalfHorizProj P = (ρ : ℂ) * Complex.exp ((φ : ℂ) * I)) :
    P = coordinateToEuclidean (otherHalfBandMap (ρ, φ, P 2)) := by
  ext i
  fin_cases i
  · have hre := congrArg Complex.re hproj
    simp only [otherHalfHorizProj, ContinuousLinearMap.comp_apply, spatialGraphProjection,
      surfaceCartesianEquiv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero] at hre
    exact hre
  · have him := congrArg Complex.im hproj
    simp only [otherHalfHorizProj, ContinuousLinearMap.comp_apply, spatialGraphProjection,
      surfaceCartesianEquiv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero] at him
    exact him
  · rfl

/-! ### 2. Exact vertical foot transversality (fixing X22) -/

set_option maxHeartbeats 800000 in
/-- **Parabolic vertical foot-transversality perturbation (X22).**
On a compact closed disk `Sb ⊆ V ∩ X⁻¹(ball 0 R_b)` disjoint from `Sd` and meeting `E₀`,
maximizes `Φ(q) = (X q) 2 - C_p * ‖Π(X q) - z_a‖²` over the compact cylinder `K_y ⊆ Sb` to find
an interior point `φ z₀ ∈ E₀` where the upward vertical ray is transverse to `Sb` (`⟪n' z₀, e⟫ > 0`),
hits `range X` at a first positive time `t₁ > 0` with the entire open segment lying inside `E₀`,
meets `φ(closedBall 0 1)` only at `(z₀, 0)`, and matches the push-off side `Ω` at `z = 0`. -/
theorem otherHalf_foot_transversality_vertical
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {r₀ θ₀ : ℝ} {u : ℝ × ℝ → ℝ} (hG : OtherHalfTwoValuedGraph r₀ θ₀ u)
    {R_b R_Ω : ℝ} (hRb : 5 * r₀ < R_b) (hRbΩ : R_b < R_Ω)
    {Sb : Set M} (hSb_open : IsOpen Sb) (hSb_comp : IsCompact (closure Sb))
    (hSb_ball : ∀ q ∈ Sb, dist (coordinateToEuclidean (Y q)) 0 < R_b)
    (hSb_front : ∀ q ∈ frontier Sb, dist (coordinateToEuclidean (Y q)) 0 = R_b)
    (hSd_in_range : otherHalfTwoValuedImage r₀ θ₀ u ⊆ range (coordinateToEuclidean ∘ Y))
    (hSb_disj : Disjoint ((coordinateToEuclidean ∘ Y) '' Sb) (otherHalfTwoValuedImage r₀ θ₀ u))
    {y : M} (hy_mem : y ∈ Sb)
    (hy_E0 : coordinateToEuclidean (Y y) ∈ otherHalfInnerE0 r₀ θ₀ u)
    {φ n : ℂ → 𝔼} (smoothφ : ContDiff ℝ ∞ φ) (smoothn : ContDiff ℝ ∞ n)
    (surface : ∀ z ∈ closedBall (0:ℂ) 1, ∃ m ∈ Sb,
      φ z = coordinateToEuclidean (Y m) ∧ TubeUnitNormalAt Y m (n z))
    (inj_cl : InjOn φ (closedBall (0:ℂ) 1))
    (imm_cl : ∀ z ∈ closedBall (0:ℂ) 1, Injective (fderiv ℝ φ z))
    (unit_ort : ∀ z ∈ closedBall (0:ℂ) 1, ‖n z‖ = 1 ∧ ∀ v : ℂ, ⟪n z, fderiv ℝ φ z v⟫ = 0)
    (cover_K : ∀ q ∈ Sb, dist (coordinateToEuclidean (Y q)) 0 ≤ 3 * r₀ →
      ∃ z ∈ ball (0:ℂ) 1, φ z = coordinateToEuclidean (Y q)) :
    ∃ (z₀ : ℂ) (σ : ℝ) (t₁ : ℝ) (q_hit : M),
      z₀ ∈ ball (0:ℂ) 1 ∧ (σ = 1 ∨ σ = -1) ∧ 0 < t₁ ∧
      let n' : ℂ → 𝔼 := fun z => σ • n z
      let e : 𝔼 := t₁ • verticalUnit
      let Ω : Set 𝔼 := connectedComponentIn
        (ball (0:𝔼) R_Ω \ range (coordinateToEuclidean ∘ Y)) (φ z₀ + (1 / 2 : ℝ) • e)
      φ z₀ + e = coordinateToEuclidean (Y q_hit) ∧
      0 < ⟪n' z₀, e⟫ ∧
      (∀ z ∈ closedBall (0:ℂ) 1, ∀ t ∈ Icc (0:ℝ) 1, φ z = φ z₀ + t • e → z = z₀ ∧ t = 0) ∧
      (∀ x ∈ openSegment ℝ (φ z₀) (φ z₀ + e), x ∈ otherHalfInnerE0 r₀ θ₀ u) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, φ z₀ + t • e ∈ ball (0:𝔼) R_Ω \ range (coordinateToEuclidean ∘ Y)) ∧
      (∀ᶠ s in 𝓝[>] (0:ℝ), φ 0 + s • n' 0 ∈ Ω) := by
  let X : M → 𝔼 := coordinateToEuclidean ∘ Y
  have hXemb : IsClosedEmbedding X :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph.isClosedEmbedding.comp embedded
  have hXcont : Continuous X := hXemb.continuous
  have hXclosed : IsClosed (range X) := hXemb.isClosed_range
  -- Unpack `y ∈ E₀`.
  rcases hy_E0 with ⟨Qy, ⟨py, ⟨hρy, hφy, hlo_y, hhi_y⟩, hQy_eq⟩, hXy_eq⟩
  have hXy_map : X y = coordinateToEuclidean (otherHalfBandMap py) := by
    change coordinateToEuclidean (Y y) = coordinateToEuclidean (otherHalfBandMap py)
    rw [← hXy_eq, ← hQy_eq]
  let ρ_a : ℝ := py.1
  let φ_a : ℝ := py.2.1
  let z_a : ℂ := otherHalfHorizProj (X y)
  have hz_a_eq : z_a = (ρ_a : ℂ) * Complex.exp ((φ_a : ℂ) * I) := by
    dsimp [z_a]; rw [hXy_map]; exact otherHalfHorizProj_bandMap py
  have hρa_pos : 0 < ρ_a := hG.r₀_pos.trans hρy.1
  have hz_a_norm : ‖z_a‖ = ρ_a := by
    rw [hz_a_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρa_pos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  -- Local polar angle `φloc z = φ_a + arg (z * exp (-φ_a I))` near `z_a`.
  let φloc : ℂ → ℝ := fun z => φ_a + Complex.arg (z * Complex.exp (-(φ_a : ℂ) * I))
  have hrot_a : z_a * Complex.exp (-(φ_a : ℂ) * I) = (ρ_a : ℂ) := by
    rw [hz_a_eq, mul_assoc, ← Complex.exp_add]
    have h0 : (φ_a : ℂ) * I + -(φ_a : ℂ) * I = 0 := by ring
    rw [h0, Complex.exp_zero, mul_one]
  have hslit_a : z_a * Complex.exp (-(φ_a : ℂ) * I) ∈ Complex.slitPlane := by
    rw [hrot_a, Complex.mem_slitPlane_iff]; left; simp [hρa_pos]
  have hφloc_cont : ContinuousAt φloc z_a := by
    have hrot : Continuous (fun z : ℂ => z * Complex.exp (-(φ_a : ℂ) * I)) :=
      continuous_id.mul continuous_const
    exact continuousAt_const.add
      (ContinuousAt.comp (g := Complex.arg) (f := fun z : ℂ => z * Complex.exp (-(φ_a : ℂ) * I))
        (Complex.continuousAt_arg hslit_a) hrot.continuousAt)
  have hφloc_a : φloc z_a = φ_a := by
    dsimp [φloc]; rw [hrot_a, Complex.arg_ofReal_of_nonneg hρa_pos.le, add_zero]
  -- Choose `δ₀ > 0` so `closedBall z_a δ₀` stays strictly inside `r₀ < ‖z‖ < 2 r₀` and `θ₀ < φloc z < θ₀ + 2π`.
  have hgood_nhds : {z : ℂ | ‖z‖ ∈ Ioo r₀ (2 * r₀) ∧ φloc z ∈ Ioo θ₀ (θ₀ + 2 * Real.pi) ∧
      z * Complex.exp (-(φ_a : ℂ) * I) ∈ Complex.slitPlane} ∈ 𝓝 z_a := by
    have h1 : {z : ℂ | ‖z‖ ∈ Ioo r₀ (2 * r₀)} ∈ 𝓝 z_a :=
      (isOpen_Ioo.preimage continuous_norm).mem_nhds (show ‖z_a‖ ∈ Ioo r₀ (2 * r₀) by rwa [hz_a_norm])
    have h2 : {z : ℂ | φloc z ∈ Ioo θ₀ (θ₀ + 2 * Real.pi)} ∈ 𝓝 z_a :=
      hφloc_cont.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by rwa [hφloc_a]))
    have h3 : {z : ℂ | z * Complex.exp (-(φ_a : ℂ) * I) ∈ Complex.slitPlane} ∈ 𝓝 z_a :=
      (Complex.isOpen_slitPlane.preimage (continuous_id.mul continuous_const)).mem_nhds hslit_a
    exact Filter.inter_mem h1 (Filter.inter_mem h2 h3)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp hgood_nhds
  let δ₀ : ℝ := δ₁ / 2
  have hδ₀_pos : 0 < δ₀ := half_pos hδ₁_pos
  have hdisk_good : ∀ z ∈ closedBall z_a δ₀,
      ‖z‖ ∈ Ioo r₀ (2 * r₀) ∧ φloc z ∈ Ioo θ₀ (θ₀ + 2 * Real.pi) ∧
      z * Complex.exp (-(φ_a : ℂ) * I) ∈ Complex.slitPlane := fun z hz =>
    hδ₁_sub (closedBall_subset_ball (show δ₀ < δ₁ by dsimp [δ₀]; linarith) hz)
  have hφloc_contOn : ContinuousOn φloc (closedBall z_a δ₀) := by
    intro z hz
    have hrot : Continuous (fun w : ℂ => w * Complex.exp (-(φ_a : ℂ) * I)) :=
      continuous_id.mul continuous_const
    exact (continuousAt_const.add
      (ContinuousAt.comp (g := Complex.arg) (f := fun w : ℂ => w * Complex.exp (-(φ_a : ℂ) * I))
        (Complex.continuousAt_arg (hdisk_good z hz).2.2) hrot.continuousAt)).continuousWithinAt
  have hz_polar : ∀ z ∈ closedBall z_a δ₀, z = (‖z‖ : ℂ) * Complex.exp ((φloc z : ℂ) * I) := by
    intro z hz
    set w := z * Complex.exp (-(φ_a : ℂ) * I)
    have hneg : -(φ_a : ℂ) * I = ((-φ_a : ℝ) : ℂ) * I := by push_cast; ring
    have hw_norm : ‖w‖ = ‖z‖ := by
      simp only [w, hneg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hmul : ((φ_a + Complex.arg w : ℝ) : ℂ) * I = (φ_a : ℂ) * I + (Complex.arg w : ℂ) * I := by
      push_cast; ring
    change z = (‖z‖ : ℂ) * Complex.exp (((φ_a + Complex.arg w : ℝ) : ℂ) * I)
    rw [hmul, Complex.exp_add, mul_left_comm, ← hw_norm, Complex.norm_mul_exp_arg_mul_I]
    simp only [w]
    rw [mul_left_comm, ← Complex.exp_add]
    have h0 : (φ_a : ℂ) * I + -(φ_a : ℂ) * I = 0 := by ring
    rw [h0, Complex.exp_zero, mul_one]
  -- Continuous upper/lower sheet heights on `closedBall z_a δ₀`.
  let u_top : ℂ → ℝ := fun z => u (‖z‖, φloc z)
  let u_bot : ℂ → ℝ := fun z => u (‖z‖, φloc z + 2 * Real.pi)
  have hu_top_cont : ContinuousOn u_top (closedBall z_a δ₀) := by
    refine hG.continuousU.comp (continuous_norm.continuousOn.prodMk hφloc_contOn) ?_
    intro z hz
    have hg := hdisk_good z hz
    exact ⟨⟨hg.1.1.le, by linarith [hg.1.2, hG.r₀_pos]⟩, ⟨hg.2.1.1.le, by linarith [hg.2.1.2, Real.pi_pos]⟩⟩
  have hu_bot_cont : ContinuousOn u_bot (closedBall z_a δ₀) := by
    refine hG.continuousU.comp (continuous_norm.continuousOn.prodMk (hφloc_contOn.add continuousOn_const)) ?_
    intro z hz
    have hg := hdisk_good z hz
    exact ⟨⟨hg.1.1.le, by linarith [hg.1.2, hG.r₀_pos]⟩, ⟨by linarith [hg.2.1.1, Real.pi_pos], by linarith [hg.2.1.2]⟩⟩
  have hu_top_in_Sd : ∀ z ∈ closedBall z_a δ₀,
      coordinateToEuclidean (otherHalfBandMap (‖z‖, φloc z, u_top z)) ∈
        otherHalfTwoValuedImage r₀ θ₀ u := by
    intro z hz
    have hg := hdisk_good z hz
    exact ⟨(‖z‖, φloc z),
      ⟨⟨hg.1.1.le, by linarith [hg.1.2, hG.r₀_pos]⟩, ⟨hg.2.1.1.le, by linarith [hg.2.1.2, Real.pi_pos]⟩⟩, rfl⟩
  have hu_bot_in_Sd : ∀ z ∈ closedBall z_a δ₀,
      coordinateToEuclidean (otherHalfBandMap (‖z‖, φloc z + 2 * Real.pi, u_bot z)) ∈
        otherHalfTwoValuedImage r₀ θ₀ u := by
    intro z hz
    have hg := hdisk_good z hz
    exact ⟨(‖z‖, φloc z + 2 * Real.pi),
      ⟨⟨hg.1.1.le, by linarith [hg.1.2, hG.r₀_pos]⟩, ⟨by linarith [hg.2.1.1, Real.pi_pos], by linarith [hg.2.1.2]⟩⟩, rfl⟩
  -- Compact cylinder `K_y := {q ∈ closure Sb | Π(X q) ∈ closedBall z_a δ₀ ∧ u_bot ≤ (X q) 2 ≤ u_top}`.
  let K_y : Set M := {q ∈ closure Sb | otherHalfHorizProj (X q) ∈ closedBall z_a δ₀ ∧
    u_bot (otherHalfHorizProj (X q)) ≤ X q 2 ∧ X q 2 ≤ u_top (otherHalfHorizProj (X q))}
  have hKy_norm : ∀ q ∈ K_y, ‖X q‖ < 3 * r₀ := by
    intro q ⟨_, hz, hlo, hhi⟩
    have hg := hdisk_good _ hz
    have hsq : ‖X q‖ ^ 2 = ‖otherHalfHorizProj (X q)‖ ^ 2 + (X q 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Complex.sq_norm, Complex.normSq_apply]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      change (X q 0) ^ 2 + (X q 1) ^ 2 + (X q 2) ^ 2 = X q 0 * X q 0 + X q 1 * X q 1 + (X q 2) ^ 2
      ring
    have hc1 := abs_le.mp (hG.coneBound ‖otherHalfHorizProj (X q)‖
      ⟨hg.1.1.le, by linarith [hg.1.2, hG.r₀_pos]⟩
      (φloc (otherHalfHorizProj (X q)))
      ⟨hg.2.1.1.le, by linarith [hg.2.1.2, Real.pi_pos]⟩)
    have hc2 := abs_le.mp (hG.coneBound ‖otherHalfHorizProj (X q)‖
      ⟨hg.1.1.le, by linarith [hg.1.2, hG.r₀_pos]⟩
      (φloc (otherHalfHorizProj (X q)) + 2 * Real.pi)
      ⟨by linarith [hg.2.1.1, Real.pi_pos], by linarith [hg.2.1.2]⟩)
    have hlo' : u (‖otherHalfHorizProj (X q)‖, φloc (otherHalfHorizProj (X q)) + 2 * Real.pi) ≤ X q 2 := hlo
    have hhi' : X q 2 ≤ u (‖otherHalfHorizProj (X q)‖, φloc (otherHalfHorizProj (X q))) := hhi
    have hlt : ‖X q‖ ^ 2 < (3 * r₀) ^ 2 := by
      nlinarith [hG.r₀_pos, hg.1.1, hg.1.2, hc1.1, hc1.2, hc2.1, hc2.2, hlo', hhi']
    nlinarith [norm_nonneg (X q), hG.r₀_pos]
  have hKy_sub_Sb : K_y ⊆ Sb := by
    intro q hq
    by_contra hnot
    have hfr : q ∈ frontier Sb := ⟨hq.1, by rwa [hSb_open.interior_eq]⟩
    have hd : ‖X q‖ = R_b := by simpa [X, dist_zero_right] using hSb_front q hfr
    linarith [hKy_norm q hq, hG.r₀_pos, hRb]
  have hKy_comp : IsCompact K_y := by
    have hcl : IsClosed K_y := by
      let S₀ : Set M := closure Sb ∩ (otherHalfHorizProj ∘ X) ⁻¹' closedBall z_a δ₀
      have hS₀_cl : IsClosed S₀ :=
        isClosed_closure.inter (isClosed_closedBall.preimage (otherHalfHorizProj.continuous.comp hXcont))
      have hcont_bot : Continuous (fun q : S₀ => u_bot (otherHalfHorizProj (X q.1))) :=
        continuousOn_iff_continuous_domRestrict.mp
          (hu_bot_cont.comp (otherHalfHorizProj.continuous.comp hXcont).continuousOn (fun _ h => h.2))
      have hcont_top : Continuous (fun q : S₀ => u_top (otherHalfHorizProj (X q.1))) :=
        continuousOn_iff_continuous_domRestrict.mp
          (hu_top_cont.comp (otherHalfHorizProj.continuous.comp hXcont).continuousOn (fun _ h => h.2))
      have hcont_h : Continuous (fun q : S₀ => X q.1 2) :=
        ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp (hXcont.comp continuous_subtype_val))
      have hsubS : IsClosed {q : S₀ | u_bot (otherHalfHorizProj (X q.1)) ≤ X q.1 2 ∧
          X q.1 2 ≤ u_top (otherHalfHorizProj (X q.1))} :=
        (isClosed_le hcont_bot hcont_h).inter (isClosed_le hcont_h hcont_top)
      have hEq : K_y = (Subtype.val : S₀ → M) '' {q : S₀ | u_bot (otherHalfHorizProj (X q.1)) ≤ X q.1 2 ∧
          X q.1 2 ≤ u_top (otherHalfHorizProj (X q.1))} := by
        ext q
        constructor
        · intro hq
          exact ⟨⟨q, hq.1, hq.2.1⟩, ⟨hq.2.2.1, hq.2.2.2⟩, rfl⟩
        · rintro ⟨⟨q, hq1, hq2⟩, ⟨hlo, hhi⟩, rfl⟩
          exact ⟨hq1, hq2, hlo, hhi⟩
      rw [hEq]
      exact hS₀_cl.isClosedEmbedding_subtypeVal.isClosedMap _ hsubS
    exact hSb_comp.of_isClosed_subset hcl (fun _ h => h.1)
  have hy_Ky : y ∈ K_y := by
    refine ⟨subset_closure hy_mem, mem_closedBall_self hδ₀_pos.le, ?_, ?_⟩
    · change u (‖z_a‖, φloc z_a + 2 * Real.pi) ≤ X y 2
      rw [hz_a_norm, hφloc_a, hXy_map]
      exact hlo_y.le
    · change X y 2 ≤ u (‖z_a‖, φloc z_a)
      rw [hz_a_norm, hφloc_a, hXy_map]
      exact hhi_y.le
  -- Parabolic penalty constant `C_p > 0` forcing the maximizer strictly inside `ball z_a δ₀`.
  obtain ⟨M_top, hM_top⟩ := (isCompact_closedBall z_a δ₀).bddAbove_image hu_top_cont
  let C_p : ℝ := (max M_top (X y 2) - X y 2 + 1) / δ₀ ^ 2
  have hCp_pos : 0 < C_p := div_pos (by linarith [le_max_right M_top (X y 2)]) (sq_pos_of_pos hδ₀_pos)
  let Φ : M → ℝ := fun q => X q 2 - C_p * ‖otherHalfHorizProj (X q) - z_a‖ ^ 2
  have hΦ_cont : Continuous Φ :=
    ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp hXcont).sub
      (continuous_const.mul (((otherHalfHorizProj.continuous.comp hXcont).sub continuous_const).norm.pow 2))
  obtain ⟨q_max, hq_Ky, hq_max⟩ := hKy_comp.exists_isMaxOn ⟨y, hy_Ky⟩ hΦ_cont.continuousOn
  have hq_Sb : q_max ∈ Sb := hKy_sub_Sb hq_Ky
  let z_max : ℂ := otherHalfHorizProj (X q_max)
  have hz_max_cl : z_max ∈ closedBall z_a δ₀ := hq_Ky.2.1
  -- Strict interior in horizontal disk: `‖z_max - z_a‖ < δ₀`.
  have hz_max_ball : z_max ∈ ball z_a δ₀ := by
    rw [mem_ball, dist_eq_norm]
    by_contra hnot
    push Not at hnot
    have hle : δ₀ ^ 2 ≤ ‖z_max - z_a‖ ^ 2 := by nlinarith [hδ₀_pos]
    have htop_le : X q_max 2 ≤ M_top := hq_Ky.2.2.2.trans (hM_top ⟨z_max, hz_max_cl, rfl⟩)
    have hΦy : Φ y = X y 2 := by dsimp [Φ, z_a]; simp
    have hΦq : Φ q_max ≤ X y 2 - 1 := by
      dsimp [Φ, z_max] at *
      have hmul : C_p * δ₀ ^ 2 ≤ C_p * ‖z_max - z_a‖ ^ 2 := mul_le_mul_of_nonneg_left hle hCp_pos.le
      have hval : C_p * δ₀ ^ 2 = max M_top (X y 2) - X y 2 + 1 :=
        div_mul_cancel₀ _ (sq_pos_of_pos hδ₀_pos).ne'
      linarith [le_max_left M_top (X y 2)]
    have hmax : Φ y ≤ Φ q_max := hq_max hy_Ky
    linarith
  -- Strict interior in height: `u_bot z_max < X q_max 2 < u_top z_max`.
  have hq_strict_lo : u_bot z_max < X q_max 2 := by
    refine lt_of_le_of_ne hq_Ky.2.2.1 fun hEq => ?_
    have hP : X q_max = coordinateToEuclidean (otherHalfBandMap (‖z_max‖, φloc z_max + 2 * Real.pi, u_bot z_max)) := by
      have h1 := otherHalf_eq_bandMap_of_proj (P := X q_max) (ρ := ‖z_max‖) (φ := φloc z_max) (hz_polar z_max hz_max_cl)
      rw [h1, hEq]
      congr 1
      ext i
      fin_cases i
      · change ‖z_max‖ * Real.cos (φloc z_max) = ‖z_max‖ * Real.cos (φloc z_max + 2 * Real.pi)
        rw [Real.cos_add_two_pi]
      · change ‖z_max‖ * Real.sin (φloc z_max) = ‖z_max‖ * Real.sin (φloc z_max + 2 * Real.pi)
        rw [Real.sin_add_two_pi]
      · rfl
    exact Set.disjoint_left.mp hSb_disj ⟨q_max, hq_Sb, rfl⟩
      (by change X q_max ∈ _; rw [hP]; exact hu_bot_in_Sd z_max hz_max_cl)
  have hq_strict_hi : X q_max 2 < u_top z_max := by
    refine lt_of_le_of_ne hq_Ky.2.2.2 fun hEq => ?_
    have hP : X q_max = coordinateToEuclidean (otherHalfBandMap (‖z_max‖, φloc z_max, u_top z_max)) := by
      have h1 := otherHalf_eq_bandMap_of_proj (P := X q_max) (ρ := ‖z_max‖) (φ := φloc z_max) (hz_polar z_max hz_max_cl)
      rwa [hEq] at h1
    exact Set.disjoint_left.mp hSb_disj ⟨q_max, hq_Sb, rfl⟩
      (by change X q_max ∈ _; rw [hP]; exact hu_top_in_Sd z_max hz_max_cl)
  -- `q_max = φ z₀` for `z₀ ∈ ball 0 1`.
  obtain ⟨z₀, hz₀_ball, hφz₀_raw⟩ := cover_K q_max hq_Sb (by rw [dist_zero_right]; exact (hKy_norm q_max hq_Ky).le)
  have hφz₀ : φ z₀ = X q_max := hφz₀_raw
  -- `z₀` is a local maximum of `Φ_disk z := (φ z) 2 - C_p * ‖Π(φ z) - z_a‖²`, so `d(Φ_disk)_{z₀} = 0`.
  let Φ_disk : ℂ → ℝ := fun z => φ z 2 - C_p * ‖otherHalfHorizProj (φ z) - z_a‖ ^ 2
  have hΦ_localMax : IsLocalMax Φ_disk z₀ := by
    have h1 : {z : ℂ | z ∈ ball (0:ℂ) 1} ∈ 𝓝 z₀ := isOpen_ball.mem_nhds hz₀_ball
    have h2 : {z : ℂ | otherHalfHorizProj (φ z) ∈ ball z_a δ₀} ∈ 𝓝 z₀ :=
      (isOpen_ball.preimage (otherHalfHorizProj.continuous.comp smoothφ.continuous)).mem_nhds
        (show otherHalfHorizProj (φ z₀) ∈ ball z_a δ₀ by rw [hφz₀]; exact hz_max_ball)
    have hcl_nhds : closedBall z_a δ₀ ∈ 𝓝 (otherHalfHorizProj (φ z₀)) := by
      rw [hφz₀]; exact closedBall_mem_nhds_of_mem hz_max_ball
    have hbot_at : ContinuousAt (fun z => u_bot (otherHalfHorizProj (φ z))) z₀ :=
      ContinuousAt.comp (g := u_bot) (f := fun z => otherHalfHorizProj (φ z))
        (hu_bot_cont.continuousAt hcl_nhds)
        (otherHalfHorizProj.continuous.comp smoothφ.continuous).continuousAt
    have htop_at : ContinuousAt (fun z => u_top (otherHalfHorizProj (φ z))) z₀ :=
      ContinuousAt.comp (g := u_top) (f := fun z => otherHalfHorizProj (φ z))
        (hu_top_cont.continuousAt hcl_nhds)
        (otherHalfHorizProj.continuous.comp smoothφ.continuous).continuousAt
    have hht_at : ContinuousAt (fun z => φ z 2) z₀ :=
      ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp smoothφ.continuous).continuousAt
    have hlo0 : u_bot (otherHalfHorizProj (φ z₀)) < φ z₀ 2 := by rw [hφz₀]; exact hq_strict_lo
    have hhi0 : φ z₀ 2 < u_top (otherHalfHorizProj (φ z₀)) := by rw [hφz₀]; exact hq_strict_hi
    filter_upwards [h1, h2, hbot_at.eventually_lt hht_at hlo0, hht_at.eventually_lt htop_at hhi0] with
      z hz1 hz2 hlo hhi
    obtain ⟨m, hmSb, hφm_raw, -⟩ := surface z (ball_subset_closedBall hz1)
    have hφm : φ z = X m := hφm_raw
    have hmKy : m ∈ K_y := by
      refine ⟨subset_closure hmSb, ?_, ?_, ?_⟩
      · rw [← hφm]; exact ball_subset_closedBall hz2
      · rw [← hφm]; exact hlo.le
      · rw [← hφm]; exact hhi.le
    have hmax : Φ m ≤ Φ q_max := hq_max hmKy
    dsimp only [Φ_disk, Φ] at hmax ⊢
    rwa [hφm, hφz₀]
  have hΦ_fderiv : fderiv ℝ Φ_disk z₀ = 0 := hΦ_localMax.fderiv_eq_zero
  -- Hence `verticalUnit ∉ range (fderiv ℝ φ z₀)`, which forces `⟪n z₀, verticalUnit⟫ ≠ 0`.
  have hnot_vert : ∀ v : ℂ, fderiv ℝ φ z₀ v ≠ verticalUnit := by
    intro v hv
    have hφd : DifferentiableAt ℝ φ z₀ := smoothφ.contDiffAt.differentiableAt (by simp)
    have hht : HasFDerivAt (fun z => φ z 2)
        ((EuclideanSpace.proj (2 : Fin 3)).comp (fderiv ℝ φ z₀)) z₀ := by
      change HasFDerivAt ((EuclideanSpace.proj (2 : Fin 3)) ∘ φ) _ z₀
      exact (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp z₀ hφd.hasFDerivAt
    have hpr : HasFDerivAt (fun z => otherHalfHorizProj (φ z) - z_a)
        (otherHalfHorizProj.comp (fderiv ℝ φ z₀)) z₀ :=
      (otherHalfHorizProj.hasFDerivAt.comp z₀ hφd.hasFDerivAt).sub_const z_a
    have hsq : HasFDerivAt (fun z => ‖otherHalfHorizProj (φ z) - z_a‖ ^ 2)
        ((2 : ℕ) • ((innerSL ℝ (otherHalfHorizProj (φ z₀) - z_a)).comp
          (otherHalfHorizProj.comp (fderiv ℝ φ z₀)))) z₀ :=
      hpr.norm_sq
    have hΦd : HasFDerivAt Φ_disk
        (((EuclideanSpace.proj (2 : Fin 3)).comp (fderiv ℝ φ z₀)) -
          C_p • ((2 : ℕ) • ((innerSL ℝ (otherHalfHorizProj (φ z₀) - z_a)).comp
            (otherHalfHorizProj.comp (fderiv ℝ φ z₀))))) z₀ :=
      hht.sub (hsq.const_smul C_p)
    have h0 := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (hΦd.fderiv.symm.trans hΦ_fderiv)
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      smul_apply, zero_apply,
      innerSL_apply_apply, hv, otherHalfHorizProj_verticalUnit,
      inner_zero_right, smul_zero, sub_zero] at h0
    change verticalUnit 2 = 0 at h0
    have h1 : verticalUnit 2 = 1 := by simp [verticalUnit]
    linarith
  have hn_vert_ne : ⟪n z₀, verticalUnit⟫ ≠ 0 := by
    intro h0
    -- `n z₀` is a unit vector orthogonal to both `range (fderiv ℝ φ z₀)` (dim 2) and `verticalUnit`,
    -- so `verticalUnit` must lie in `range (fderiv ℝ φ z₀)`!
    let L : ℂ →ₗ[ℝ] 𝔼 := (fderiv ℝ φ z₀).toLinearMap
    let R : Submodule ℝ 𝔼 := LinearMap.range L
    have hR_rank : Module.finrank ℝ R = 2 := by
      rw [LinearMap.finrank_range_of_inj (imm_cl z₀ (ball_subset_closedBall hz₀_ball)),
        Complex.finrank_real_complex]
    let Nsub : Submodule ℝ 𝔼 := (Submodule.span ℝ {n z₀})ᗮ
    have hR_le : R ≤ Nsub := by
      rintro _ ⟨v, rfl⟩
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact (unit_ort z₀ (ball_subset_closedBall hz₀_ball)).2 v
    have hN_rank : Module.finrank ℝ Nsub = 2 := by
      have h1 : Module.finrank ℝ (Submodule.span ℝ {n z₀}) + Module.finrank ℝ Nsub =
          Module.finrank ℝ 𝔼 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {n z₀})
      have hn_ne : n z₀ ≠ 0 := by
        intro hz
        have := (unit_ort z₀ (ball_subset_closedBall hz₀_ball)).1
        rw [hz, norm_zero] at this; norm_num at this
      have hsp : Module.finrank ℝ (Submodule.span ℝ {n z₀}) = 1 := finrank_span_singleton hn_ne
      have hE : Module.finrank ℝ 𝔼 = 3 := finrank_euclideanSpace_fin
      omega
    have hR_eq : R = Nsub := Submodule.eq_of_le_of_finrank_eq hR_le (by omega)
    have hv_mem : verticalUnit ∈ R := by
      rw [hR_eq, Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact h0
    obtain ⟨v, hv⟩ := hv_mem
    exact hnot_vert v hv
  -- Orient `σ ∈ {1, -1}` so `⟪σ • n z₀, verticalUnit⟫ > 0`.
  let σ : ℝ := if 0 < ⟪n z₀, verticalUnit⟫ then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by
    by_cases hp : 0 < ⟪n z₀, verticalUnit⟫
    · left; dsimp only [σ]; exact ite_eq_left_of_eq_true _ _ (eq_true hp)
    · right; dsimp only [σ]; exact ite_eq_right_of_eq_false _ _ (eq_false hp)
  let n' : ℂ → 𝔼 := fun z => σ • n z
  have hn'_vert_pos : 0 < ⟪n' z₀, verticalUnit⟫ := by
    by_cases hp : 0 < ⟪n z₀, verticalUnit⟫
    · have h1 : σ = 1 := by dsimp only [σ]; exact ite_eq_left_of_eq_true _ _ (eq_true hp)
      change 0 < ⟪σ • n z₀, verticalUnit⟫
      rw [h1, one_smul]; exact hp
    · have h1 : σ = -1 := by dsimp only [σ]; exact ite_eq_right_of_eq_false _ _ (eq_false hp)
      change 0 < ⟪σ • n z₀, verticalUnit⟫
      rw [h1, real_inner_smul_left]
      have hlt : ⟪n z₀, verticalUnit⟫ < 0 := lt_of_le_of_ne (not_lt.mp hp) hn_vert_ne
      linarith
  -- Find first hit time `t₁ > 0` along the upward vertical ray from `φ z₀` to `(z_max, u_top z_max) ∈ Sd ⊆ range X`.
  let T_set : Set ℝ := {t : ℝ | 0 < t ∧ φ z₀ + t • verticalUnit ∈ range X}
  let t_top : ℝ := u_top z_max - φ z₀ 2
  have ht_top_pos : 0 < t_top := by dsimp [t_top]; rw [hφz₀]; linarith
  have ht_top_mem : t_top ∈ T_set := by
    refine ⟨ht_top_pos, hSd_in_range ?_⟩
    have hEq2 : φ z₀ + t_top • verticalUnit =
        coordinateToEuclidean (otherHalfBandMap (‖z_max‖, φloc z_max, u_top z_max)) := by
      have h1 := otherHalf_eq_bandMap_of_proj (P := φ z₀ + t_top • verticalUnit)
        (ρ := ‖z_max‖) (φ := φloc z_max) (by
          rw [map_add, map_smul, otherHalfHorizProj_verticalUnit, smul_zero, add_zero, hφz₀]
          exact hz_polar z_max hz_max_cl)
      rw [h1]
      congr 1
      have hh : (φ z₀ + t_top • verticalUnit) 2 = u_top z_max := by
        simp [t_top, verticalUnit]
      rw [hh]
    rw [hEq2]
    exact hu_top_in_Sd z_max hz_max_cl
  -- No point of `Sb` lies on the vertical segment `0 < t ≤ t_top` above `φ z₀`.
  have hno_Sb_above : ∀ t ∈ Ioc (0:ℝ) t_top, φ z₀ + t • verticalUnit ∉ X '' Sb := by
    rintro t ⟨ht0, htle⟩ ⟨m, hmSb, hmEq⟩
    have hproj_m : otherHalfHorizProj (X m) = z_max := by
      rw [hmEq, map_add, map_smul, otherHalfHorizProj_verticalUnit, smul_zero, add_zero, hφz₀]
    have hht_m : X m 2 = X q_max 2 + t := by
      rw [hmEq]; simp [hφz₀, verticalUnit]
    have hmKy : m ∈ K_y := by
      refine ⟨subset_closure hmSb, hproj_m ▸ hz_max_cl, ?_, ?_⟩
      · rw [hproj_m, hht_m]; linarith [hq_strict_lo]
      · rw [hproj_m, hht_m]; dsimp [t_top] at htle; rw [hφz₀] at htle; linarith
    have hmax := hq_max hmKy
    change Φ m ≤ Φ q_max at hmax
    dsimp only [Φ] at hmax
    rw [hproj_m, hht_m] at hmax
    dsimp only [z_max] at hmax
    linarith
  -- `range X \ X '' Sb` is closed and misses `φ z₀`, giving a positive gap `δ_gap > 0`.
  have hrest_cl : IsClosed (X '' Sbᶜ) := hXemb.isClosedMap _ hSb_open.isClosed_compl
  have hnot_rest : φ z₀ ∉ X '' Sbᶜ := by
    rintro ⟨m, hmnot, hmEq⟩
    have hmq : m = q_max := hXemb.injective (hmEq.trans hφz₀)
    exact hmnot (hmq ▸ hq_Sb)
  obtain ⟨δ_gap, hδ_gap_pos, hδ_gap_ball⟩ := Metric.isOpen_iff.mp hrest_cl.isOpen_compl _ hnot_rest
  have hgap_pos : ∀ t ∈ Ioo (0:ℝ) (min δ_gap t_top), φ z₀ + t • verticalUnit ∉ range X := by
    rintro t ⟨ht0, htlt⟩ ⟨m, hmEq⟩
    by_cases hmSb : m ∈ Sb
    · exact hno_Sb_above t ⟨ht0, (htlt.trans_le (min_le_right _ _)).le⟩ ⟨m, hmSb, hmEq⟩
    · have hdist : dist (φ z₀ + t • verticalUnit) (φ z₀) < δ_gap := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le,
          otherHalf_verticalUnit_norm, mul_one]
        exact htlt.trans_le (min_le_left _ _)
      exact hδ_gap_ball hdist ⟨m, hmSb, hmEq⟩
  let t₁ : ℝ := sInf T_set
  have hT_bdd : BddBelow T_set := ⟨0, fun _ ht => ht.1.le⟩
  have ht₁_ge : min δ_gap t_top ≤ t₁ := by
    apply le_csInf ⟨t_top, ht_top_mem⟩
    intro t ht
    by_contra hlt
    push Not at hlt
    exact hgap_pos t ⟨ht.1, hlt⟩ ht.2
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (lt_min hδ_gap_pos ht_top_pos) ht₁_ge
  have ht₁_le : t₁ ≤ t_top := csInf_le hT_bdd ht_top_mem
  obtain ⟨q_hit, hq_hit⟩ : ∃ q_hit : M, φ z₀ + t₁ • verticalUnit = X q_hit := by
    have hcl : IsClosed {t : ℝ | φ z₀ + t • verticalUnit ∈ range X} :=
      hXclosed.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have ht₁_cl : t₁ ∈ closure T_set := csInf_mem_closure ⟨t_top, ht_top_mem⟩ hT_bdd
    have hmem : t₁ ∈ {t : ℝ | φ z₀ + t • verticalUnit ∈ range X} :=
      (closure_minimal (fun _ ht => ht.2) hcl) ht₁_cl
    obtain ⟨q, hq⟩ := hmem
    exact ⟨q, hq.symm⟩
  -- Open segment stays in `E₀` and in `ball 0 R_Ω \ range X`.
  let e : 𝔼 := t₁ • verticalUnit
  have hseg_E0 : ∀ x ∈ openSegment ℝ (φ z₀) (φ z₀ + e), x ∈ otherHalfInnerE0 r₀ θ₀ u := by
    intro x hx
    rw [openSegment_eq_image', add_sub_cancel_left] at hx
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
    have hproj : otherHalfHorizProj (φ z₀ + t • e) = (‖z_max‖ : ℂ) * Complex.exp ((φloc z_max : ℂ) * I) := by
      have he_eq : t • e = (t * t₁) • verticalUnit := by dsimp [e]; rw [smul_smul]
      rw [he_eq, map_add, map_smul, otherHalfHorizProj_verticalUnit, smul_zero, add_zero, hφz₀]
      exact hz_polar z_max hz_max_cl
    have hht : (φ z₀ + t • e) 2 = X q_max 2 + t * t₁ := by
      have he_eq : t • e = (t * t₁) • verticalUnit := by dsimp [e]; rw [smul_smul]
      rw [he_eq, hφz₀]; simp [verticalUnit]
    have hg := hdisk_good z_max hz_max_cl
    refine otherHalf_innerE0_mem_of_local hg.1 hg.2.1 hproj ?_ ?_
    · rw [hht]; have : 0 < t * t₁ := mul_pos ht0 ht₁_pos; linarith [hq_strict_lo]
    · rw [hht]
      have hmul : t * t₁ < t₁ := by nlinarith
      dsimp [t_top] at ht₁_le; rw [hφz₀] at ht₁_le
      linarith
  have hseg_open : ∀ t ∈ Ioo (0:ℝ) 1, φ z₀ + t • e ∈ ball (0:𝔼) R_Ω \ range X := by
    intro t ⟨ht0, ht1⟩
    have hE0 : φ z₀ + t • e ∈ otherHalfInnerE0 r₀ θ₀ u :=
      hseg_E0 _ (by rw [openSegment_eq_image', add_sub_cancel_left]; exact ⟨t, ⟨ht0, ht1⟩, rfl⟩)
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      linarith [otherHalfInnerE0_norm_lt hG hE0, hG.r₀_pos]
    · intro hmem
      have hts : t * t₁ ∈ T_set := ⟨mul_pos ht0 ht₁_pos, by simpa [e, smul_smul] using hmem⟩
      have hle := csInf_le hT_bdd hts
      nlinarith
  -- `only`: `φ(closedBall 0 1)` meets `[φ z₀, φ z₀ + e]` only at `(z₀, 0)`.
  have honly : ∀ z ∈ closedBall (0:ℂ) 1, ∀ t ∈ Icc (0:ℝ) 1, φ z = φ z₀ + t • e → z = z₀ ∧ t = 0 := by
    intro z hz t ⟨ht0, ht1⟩ hEq
    by_cases htz : t = 0
    · subst htz
      simp only [zero_smul, add_zero] at hEq
      exact ⟨inj_cl hz (ball_subset_closedBall hz₀_ball) hEq, rfl⟩
    · exfalso
      have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htz)
      obtain ⟨m, hmSb, hφm_raw, -⟩ := surface z hz
      have hφm : φ z = X m := hφm_raw
      have hmem : φ z₀ + (t * t₁) • verticalUnit ∈ X '' Sb :=
        ⟨m, hmSb, by rw [← hφm, hEq]; simp [e, smul_smul]⟩
      exact hno_Sb_above (t * t₁) ⟨mul_pos ht_pos ht₁_pos, by nlinarith⟩ hmem
  -- Side matching at `z₀` (via `normal_coordinate_data`) and transport to `0` (via `tube_pushoff_compact`).
  let Ω : Set 𝔼 := connectedComponentIn (ball (0:𝔼) R_Ω \ range X) (φ z₀ + (1 / 2 : ℝ) • e)
  have hmid_mem : φ z₀ + (1 / 2 : ℝ) • e ∈ ball (0:𝔼) R_Ω \ range X :=
    hseg_open (1 / 2) ⟨by norm_num, by norm_num⟩
  have hseg_sub_Ω : ∀ t ∈ Ioo (0:ℝ) 1, φ z₀ + t • e ∈ Ω := by
    have hconn : IsPreconnected ((fun t : ℝ => φ z₀ + t • e) '' Ioo (0:ℝ) 1) :=
      isPreconnected_Ioo.image _ (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    have hsub := hconn.subset_connectedComponentIn ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
      (by rintro _ ⟨t, ht, rfl⟩; exact hseg_open t ht)
    intro t ht
    exact hsub ⟨t, ht, rfl⟩
  -- Uniform push-off distance `r_push > 0` on compact `closure Sb`.
  obtain ⟨r_push, hr_push_pos, hr_push⟩ := tube_pushoff_compact embedded regular hSb_comp
  let δ_push : ℝ := min r_push (R_Ω - R_b)
  have hδ_push_pos : 0 < δ_push := lt_min hr_push_pos (by linarith)
  have hpush_avoid : ∀ z ∈ closedBall (0:ℂ) 1, ∀ s ∈ Ioo (0:ℝ) δ_push,
      φ z + s • n' z ∈ ball (0:𝔼) R_Ω \ range X := by
    intro z hz s ⟨hs0, hslt⟩
    obtain ⟨m, hmSb, hφm, hNm⟩ := surface z hz
    have hNm' : TubeUnitNormalAt Y m (n' z) := by
      rcases hσ with h1 | h1
      · simpa [n', h1] using hNm
      · obtain ⟨hN1, d, hd, hmd, hort⟩ := hNm
        refine ⟨by simp [n', h1, hN1], d, hd, hmd, fun v => ?_⟩
        simp [n', h1, inner_neg_left, hort v]
    have hdist_s := (hr_push m (subset_closure hmSb) (n' z) hNm' s
      (by rw [abs_of_pos hs0]; exact hslt.trans_le (min_le_left _ _))).1
    rw [abs_of_pos hs0, ← hφm] at hdist_s
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      have h1 : ‖φ z‖ < R_b := by rw [hφm]; simpa [dist_zero_right] using hSb_ball m hmSb
      have h2 : ‖n' z‖ = 1 := hNm'.1
      have h3 := norm_add_le (φ z) (s • n' z)
      rw [norm_smul, Real.norm_of_nonneg hs0.le, h2, mul_one] at h3
      have h4 : s < R_Ω - R_b := hslt.trans_le (min_le_right _ _)
      linarith
    · intro hmem
      have h0 : infDist (φ z + s • n' z) (range X) = 0 := infDist_zero_of_mem hmem
      linarith
  -- Normal coordinates `(ζ, τ)` of `(φ, n')` at `(z₀, 0)` connect `φ z₀ + t • e` (tiny `t > 0`) to `S_push`.
  have hunit_near : ∀ᶠ z in 𝓝 z₀, ‖n' z‖ = 1 := by
    filter_upwards [isOpen_ball.mem_nhds hz₀_ball] with z hz
    have h1 := (unit_ort z (ball_subset_closedBall hz)).1
    rcases hσ with h | h <;> simp [n', h, h1]
  have htang_near : ∀ᶠ z in 𝓝 z₀, ∀ v, ⟪n' z, fderiv ℝ φ z v⟫ = 0 := by
    filter_upwards [isOpen_ball.mem_nhds hz₀_ball] with z hz v
    have h1 := (unit_ort z (ball_subset_closedBall hz)).2 v
    rcases hσ with h | h <;> simp [n', h, h1]
  obtain ⟨nc⟩ := normal_coordinate_data (P := φ) (N := n') (z₀ := z₀) (t₀ := 0) (n := (2 : WithTop ℕ∞))
    le_rfl
    (Eventually.of_forall fun _ => smoothφ.contDiffAt.of_le (by simp))
    (Eventually.of_forall fun _ => (smoothn.const_smul σ).contDiffAt.of_le (by simp))
    hunit_near htang_near (by simpa using imm_cl z₀ (ball_subset_closedBall hz₀_ball))
  -- Derivative of `t ↦ nc.τ (φ z₀ + t • e)` at `t = 0` is `⟪n' z₀, e⟫ > 0`.
  have hτ_deriv : HasDerivAt (fun t : ℝ => nc.τ (φ z₀ + t • e)) ⟪n' z₀, e⟫ 0 := by
    have hcent : φ z₀ + (0 : ℝ) • n' z₀ = φ z₀ := by simp
    have hsm := nc.smooth_τ.self_of_nhds
    have hgr := nc.gradient.self_of_nhds
    rw [hcent] at hsm hgr
    have hτd : HasFDerivAt nc.τ (innerSL ℝ (n' z₀)) (φ z₀ + (0 : ℝ) • e) := by
      simp only [zero_smul, add_zero]
      have h1 := (hsm.differentiableAt (by norm_num)).hasFDerivAt
      have hζ0 : nc.ζ (φ z₀) = z₀ := by simpa using nc.center_ζ
      rw [hgr, hζ0] at h1
      exact h1
    have hray : HasDerivAt (fun t : ℝ => φ z₀ + t • e) e 0 := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add (φ z₀)
    have hcomp : HasDerivAt (nc.τ ∘ fun t : ℝ => φ z₀ + t • e) ((innerSL ℝ (n' z₀)) e) (0 : ℝ) :=
      hτd.comp_hasDerivAt (0 : ℝ) hray
    simpa [Function.comp_def, innerSL_apply_apply] using hcomp
  have hτ0 : nc.τ (φ z₀) = 0 := by simpa using nc.center_τ
  have hζ0 : nc.ζ (φ z₀) = z₀ := by simpa using nc.center_ζ
  have he_pos : 0 < ⟪n' z₀, e⟫ := by
    dsimp [e]; rw [real_inner_smul_right]; exact mul_pos ht₁_pos hn'_vert_pos
  -- Hence for tiny `t > 0`, `φ z₀ + t • e = φ (nc.ζ ...) + nc.τ (...) • n' (nc.ζ ...)` lies in `S_push ∩ Ω`!
  have hsmall_t : ∀ᶠ t in 𝓝[>] (0:ℝ),
      t ∈ Ioo (0:ℝ) 1 ∧
      nc.ζ (φ z₀ + t • e) ∈ ball (0:ℂ) 1 ∧
      nc.τ (φ z₀ + t • e) ∈ Ioo (0:ℝ) δ_push ∧
      normalMap φ n' (nc.ζ (φ z₀ + t • e), nc.τ (φ z₀ + t • e)) = φ z₀ + t • e := by
    have hray_t : Tendsto (fun t : ℝ => φ z₀ + t • e) (𝓝[>] (0:ℝ)) (𝓝 (φ z₀)) := by
      have hc : Continuous (fun t : ℝ => φ z₀ + t • e) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have h := (hc.continuousAt (x := (0:ℝ))).tendsto
      simp only [zero_smul, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hζ_cont : ContinuousAt nc.ζ (φ z₀) := by
      have h := nc.smooth_ζ.self_of_nhds
      simp only [zero_smul, add_zero] at h
      exact h.continuousAt
    have hτ_cont : ContinuousAt nc.τ (φ z₀) := by
      have h := nc.smooth_τ.self_of_nhds
      simp only [zero_smul, add_zero] at h
      exact h.continuousAt
    have h1 : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo (0:ℝ) 1 :=
      Ioo_mem_nhdsGT zero_lt_one
    have h2 : ∀ᶠ t in 𝓝[>] (0:ℝ), nc.ζ (φ z₀ + t • e) ∈ ball (0:ℂ) 1 :=
      hray_t.eventually (hζ_cont.preimage_mem_nhds (by rw [hζ0]; exact isOpen_ball.mem_nhds hz₀_ball))
    have h3 : ∀ᶠ t in 𝓝[>] (0:ℝ), nc.τ (φ z₀ + t • e) < δ_push :=
      hray_t.eventually (hτ_cont.preimage_mem_nhds (by rw [hτ0]; exact isOpen_Iio.mem_nhds hδ_push_pos))
    have h4 : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < nc.τ (φ z₀ + t • e) := by
      have hslope := hτ_deriv.tendsto_slope_zero_right
      have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ),
          0 < t⁻¹ • (nc.τ (φ z₀ + (0 + t) • e) - nc.τ (φ z₀ + (0:ℝ) • e)) :=
        hslope.eventually (Ioi_mem_nhds he_pos)
      filter_upwards [hpos, self_mem_nhdsWithin] with t ht ht0
      simp only [zero_add, zero_smul, add_zero, hτ0, sub_zero, smul_eq_mul] at ht
      have ht_pos : 0 < t := ht0
      have := mul_pos ht_pos ht
      rwa [mul_inv_cancel_left₀ ht_pos.ne'] at this
    have h5 : ∀ᶠ t in 𝓝[>] (0:ℝ),
        normalMap φ n' (nc.ζ (φ z₀ + t • e), nc.τ (φ z₀ + t • e)) = φ z₀ + t • e := by
      have hr := nc.right
      simp only [zero_smul, add_zero] at hr
      exact hray_t.eventually hr
    filter_upwards [h1, h2, h3, h4, h5] with t ht1 ht2 ht3 ht4 ht5
    exact ⟨ht1, ht2, ⟨ht4, ht3⟩, ht5⟩
  obtain ⟨t_s, ht_s1, ht_s2, ht_s3, ht_s4⟩ := hsmall_t.exists
  -- Connected push-off shell `S_push` meets `Ω` at `φ z₀ + t_s • e`, so `S_push ⊆ Ω`!
  let S_push : Set 𝔼 :=
    (fun p : ℂ × ℝ => φ p.1 + p.2 • n' p.1) '' (closedBall (0:ℂ) 1 ×ˢ Ioo (0:ℝ) δ_push)
  have hSpush_conn : IsPreconnected S_push :=
    ((convex_closedBall (0:ℂ) 1).isPreconnected.prod isPreconnected_Ioo).image _
      ((smoothφ.continuous.comp continuous_fst).add
        (continuous_snd.smul ((smoothn.const_smul σ).continuous.comp continuous_fst))).continuousOn
  have hSpush_sub : S_push ⊆ ball (0:𝔼) R_Ω \ range X := by
    rintro _ ⟨⟨z, s⟩, ⟨hz, hs⟩, rfl⟩
    exact hpush_avoid z hz s hs
  have hSpush_meet : φ z₀ + t_s • e ∈ S_push :=
    ⟨(nc.ζ (φ z₀ + t_s • e), nc.τ (φ z₀ + t_s • e)), ⟨ball_subset_closedBall ht_s2, ht_s3⟩, ht_s4⟩
  have hSpush_Ω : S_push ⊆ Ω := by
    have hsub := hSpush_conn.subset_connectedComponentIn hSpush_meet hSpush_sub
    have hEq : connectedComponentIn (ball (0:𝔼) R_Ω \ range X) (φ z₀ + t_s • e) = Ω :=
      (connectedComponentIn_eq (hseg_sub_Ω t_s ht_s1)).symm
    rwa [hEq] at hsub
  have hside : ∀ᶠ s in 𝓝[>] (0:ℝ), φ 0 + s • n' 0 ∈ Ω := by
    filter_upwards [Ioo_mem_nhdsGT hδ_push_pos] with s hs
    exact hSpush_Ω ⟨(0, s), ⟨mem_closedBall_self zero_le_one, hs⟩, rfl⟩
  exact ⟨z₀, σ, t₁, q_hit, hz₀_ball, hσ, ht₁_pos, hq_hit, he_pos, honly, hseg_E0, hseg_open, hside⟩


end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.OtherHalfTwoValuedGraph.of_lipPolar
#print axioms TwoAxisHelicoid.otherHalfTwoValued_norm_lt
#print axioms TwoAxisHelicoid.otherHalfInnerE0_norm_lt
#print axioms TwoAxisHelicoid.otherHalf_foot_transversality_vertical
