import TwoAxisHelicoid.PaperModelStatements
import TwoAxisHelicoid.PaperClassTheorem
import TwoAxisHelicoid.AxisSpatialNormalization
import TwoAxisHelicoid.GlobalPeriodUniqueness
import TwoAxisHelicoid.HarmonicAxisIntersectionPoint
import TwoAxisHelicoid.ManuscriptCompactGraphRestriction
import TwoAxisHelicoid.ManuscriptTheoremOneOne
import TwoAxisHelicoid.MeanCurvatureNumerator
import TwoAxisHelicoid.OriginalPeriodBridge
import TwoAxisHelicoid.OrthogonalMeanCurvature
import TwoAxisHelicoid.RhombicGlobalPrimitiveRegularity
import TwoAxisHelicoid.SigmaAllIdentities
import TwoAxisHelicoid.SigmaAllPositive
import TwoAxisHelicoid.ThetaAllWeierstrass
import TwoAxisHelicoid.VerticalBranchContinuity
import TwoAxisHelicoid.ZetaHalfPeriod

/-!
# Theorem 1.5 (`thm:class`)(1),(3) of the final paper

Lemma `lem:class-invariance` (similarity invariance of `𝓒`), membership of the model surface in
`𝓒`, the characterization of `X₀`, and the parameters `t₀`, `a₀`.
-/

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology Bornology Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

theorem meanCurvatureNumerator_smul (c : ℝ) (A B C D E : Fin 3 → ℝ) :
    meanCurvatureNumerator (c • A) (c • B) (c • C) (c • D) (c • E) =
      c ^ 5 * meanCurvatureNumerator A B C D E := by
  have hx : (c • A) ⨯₃ (c • B) = (c * c) • (A ⨯₃ B) := by
    ext i; fin_cases i <;> simp [cross_apply] <;> ring
  unfold meanCurvatureNumerator
  rw [hx]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- Zero mean curvature is preserved by a homothety. -/
theorem coordinate_minimal_smul {X : ℂ → Fin 3 → ℝ} {z : ℂ} (c : ℝ) (hc : c ≠ 0)
    (minimal : coordinateMeanCurvature X z = 0) :
    coordinateMeanCurvature (fun w => c • X w) z = 0 := by
  let L : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    (LinearEquiv.smulOfNeZero ℝ (Fin 3 → ℝ) c hc).toContinuousLinearEquiv
  have hL (v : Fin 3 → ℝ) : L v = c • v := rfl
  let Y := fun w => c • X w
  have first : fderiv ℝ Y = fun w => L.toContinuousLinearMap.comp (fderiv ℝ X w) := by
    funext w
    exact L.comp_fderiv
  have second (u v : ℂ) : fderiv ℝ (fderiv ℝ Y) z u v = L (fderiv ℝ (fderiv ℝ X) z u v) := by
    rw [first, fderiv_continuousLinearEquiv_comp]
    rfl
  have firstAt (u : ℂ) : fderiv ℝ Y z u = L (fderiv ℝ X z u) := by rw [first]; rfl
  change coordinateMeanCurvature Y z = 0
  rw [coordinateMeanCurvature_zero_iff_numerator] at minimal ⊢
  simp only [second, firstAt, hL]
  rw [meanCurvatureNumerator_smul, minimal, mul_zero]

/-- The image of a surface under the homothety `x ↦ c x`, `c > 0`. -/
def PaperSurface.scale (s : PaperSurface) (c : ℝ) (hc : 0 < c) : PaperSurface := by
  let L : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    (LinearEquiv.smulOfNeZero ℝ (Fin 3 → ℝ) c hc.ne').toContinuousLinearEquiv
  have sm : ContMDiff 𝓘(ℝ,Fin 3 → ℝ) 𝓘(ℝ,Fin 3 → ℝ) ∞ L := L.toContinuousLinearMap.contMDiff
  exact
    { carrier := s.carrier
      modelTorus := s.modelTorus
      topologicalType := s.topologicalType
      position := L ∘ s.position
      closedEmbedding := L.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
      smooth := sm.comp s.smooth
      immersion := fun x => by
        rw [mfderiv_comp x (sm.mdifferentiable (by simp) _) (s.smooth.mdifferentiable (by simp) _),
          mfderiv_eq_fderiv, L.fderiv]
        exact L.injective.comp (s.immersion x)
      minimal := fun x => coordinate_minimal_smul c hc.ne' (s.minimal x) }

theorem PaperSurface.scale_image (s : PaperSurface) (c : ℝ) (hc : 0 < c) :
    (s.scale c hc).image = (fun x => c • x) '' s.image := by
  change range (coordinateToEuclidean ∘ (fun v => c • v) ∘ s.position) =
    (fun x => c • x) '' range (coordinateToEuclidean ∘ s.position)
  rw [← range_comp]
  congr 1

theorem helicoidMap_smul (c p : ℝ) (b : ℝ × ℝ) :
    c • helicoidMap p b = helicoidMap (c * p) (c * b.1, b.2) := by
  unfold helicoidMap
  rw [← map_smul]
  congr 1
  funext j
  fin_cases j <;> simp <;> ring

theorem helicoidNormal_smul (c p : ℝ) (hc : 0 < c) (b : ℝ × ℝ) :
    helicoidNormal (c * p) (c * b.1, b.2) = helicoidNormal p b := by
  unfold helicoidNormal
  have hs : Real.sqrt ((c * b.1) ^ 2 + (c * p) ^ 2) = c * Real.sqrt (b.1 ^ 2 + p ^ 2) := by
    rw [show (c * b.1) ^ 2 + (c * p) ^ 2 = c ^ 2 * (b.1 ^ 2 + p ^ 2) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hc.le]
  have hv : coordinateToEuclidean ![c * p * Real.sin b.2, -(c * p * Real.cos b.2), c * b.1] =
      c • coordinateToEuclidean ![p * Real.sin b.2, -(p * Real.cos b.2), b.1] := by
    rw [← map_smul]
    congr 1
    funext j
    fin_cases j <;> simp <;> ring
  simp only
  rw [hs, hv, smul_smul]
  congr 1
  rw [mul_inv, mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]

theorem helicoidSurface_smul (c p : ℝ) (hc : 0 < c) :
    (fun x => c • x) '' helicoidSurface p = helicoidSurface (c * p) := by
  ext x
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨(c * b.1, b.2), (helicoidMap_smul c p b).symm⟩
  · rintro ⟨b, rfl⟩
    refine ⟨helicoidMap p (b.1 / c, b.2), ⟨_, rfl⟩, ?_⟩
    show c • helicoidMap p (b.1 / c, b.2) = _
    rw [helicoidMap_smul]
    simp only [mul_div_cancel₀ b.1 hc.ne']

/-- Equation `eq:graph-end-homothety` (proof of Lemma `lem:graph-end-invariance`(2)). -/
theorem graphEnd_smul {N : Set E3} {p c : ℝ} (hc : 0 < c) (h : HasC1GraphEndOverStandard N p) :
    HasC1GraphEndOverStandard ((fun x => c • x) '' N) (c * p) := by
  obtain ⟨K, W, u, hK, hKN, hWo, hWc, hu, ⟨e, he⟩, hdec⟩ := h
  let Linv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (c⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hLinv (b : ℝ × ℝ) : Linv b = (b.1 / c, b.2) := by
    simp [Linv, div_eq_inv_mul]
  let ι : ℝ × ℝ → ℝ × ℝ := fun b => (c * b.1, b.2)
  have ιL (b : ℝ × ℝ) : ι (Linv b) = b := by
    rw [hLinv]; simp only [ι, mul_div_cancel₀ b.1 hc.ne']
  have Lι (b : ℝ × ℝ) : Linv (ι b) = b := by
    rw [hLinv]; simp only [ι, mul_div_cancel_left₀ b.1 hc.ne']
  let W' := Linv ⁻¹' W
  let u' : ℝ × ℝ → ℝ := fun b => c * u (Linv b)
  let σ : E3 → E3 := fun x => c • x
  have hWo' : IsOpen W' := hWo.preimage Linv.continuous
  obtain ⟨R, hR⟩ := hWc.isBounded.subset_closedBall (0 : ℝ × ℝ)
  have hWc' : IsCompact W'ᶜ := by
    apply Metric.isCompact_of_isClosed_isBounded hWo'.isClosed_compl
    refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := max c 1 * R)).subset ?_
    intro b hb
    have h1 : Linv b ∈ closedBall (0 : ℝ × ℝ) R := hR hb
    rw [mem_closedBall, dist_zero_right] at h1 ⊢
    have hb' : ‖b‖ ≤ max c 1 * ‖Linv b‖ := by
      rw [hLinv]
      simp only [Prod.norm_def, Real.norm_eq_abs, abs_div, abs_of_pos hc]
      have m1 : 1 ≤ max c 1 := le_max_right _ _
      have m2 : c ≤ max c 1 := le_max_left _ _
      apply max_le
      · calc |b.1| = c * (|b.1| / c) := by field_simp
          _ ≤ max c 1 * max (|b.1| / c) |b.2| :=
            mul_le_mul m2 (le_max_left _ _) (by positivity) (by positivity)
      · calc |b.2| = 1 * |b.2| := (one_mul _).symm
          _ ≤ max c 1 * max (|b.1| / c) |b.2| :=
            mul_le_mul m1 (le_max_right _ _) (abs_nonneg _) (by positivity)
    have hR0 : 0 ≤ R := (norm_nonneg _).trans h1
    nlinarith [le_max_right c 1]
  -- homeomorphisms of the graph parametrization
  let φ : W' ≃ₜ W :=
    { toFun := fun b => ⟨Linv b, b.2⟩
      invFun := fun b => ⟨ι b, show Linv (ι b) ∈ W by rw [Lι]; exact b.2⟩
      left_inv := fun b => Subtype.ext (ιL b)
      right_inv := fun b => Subtype.ext (Lι b)
      continuous_toFun := continuous_induced_rng.2 (Linv.continuous.comp continuous_subtype_val)
      continuous_invFun := continuous_induced_rng.2
        ((continuous_const.mul (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val)) }
  have hdiff : σ '' N \ σ '' K = σ '' (N \ K) :=
    (image_diff (smul_right_injective E3 hc.ne') N K).symm
  let ψ : (N \ K : Set E3) ≃ₜ (σ '' N \ σ '' K : Set E3) :=
    { toFun := fun x => ⟨σ x, by rw [hdiff]; exact mem_image_of_mem σ x.2⟩
      invFun := fun y => ⟨c⁻¹ • (y : E3), by
        have hy : (y : E3) ∈ σ '' (N \ K) := by rw [← hdiff]; exact y.2
        obtain ⟨x, hx, hxy⟩ := hy
        rw [← hxy, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
        exact hx⟩
      left_inv := fun x => Subtype.ext (by simp [σ, smul_smul, inv_mul_cancel₀ hc.ne'])
      right_inv := fun y => Subtype.ext (by simp [σ, smul_smul, mul_inv_cancel₀ hc.ne'])
      continuous_toFun := continuous_induced_rng.2 ((continuous_const_smul c).comp continuous_subtype_val)
      continuous_invFun := continuous_induced_rng.2
        ((continuous_const_smul c⁻¹).comp continuous_subtype_val) }
  -- derivative of `u'`
  have hdiffAt (b : ℝ × ℝ) (hb : b ∈ W') : DifferentiableAt ℝ u (Linv b) :=
    (hu.differentiableOn one_ne_zero).differentiableAt (hWo.mem_nhds hb)
  have hfd (b : ℝ × ℝ) (hb : b ∈ W') :
      fderiv ℝ u' b = c • (fderiv ℝ u (Linv b)).comp Linv :=
    (((hdiffAt b hb).hasFDerivAt.comp b Linv.hasFDerivAt).const_mul c).fderiv
  have hgrad (b : ℝ × ℝ) (hb : b ∈ W') :
      helicoidGradNorm (c * p) u' b = helicoidGradNorm p u (Linv b) := by
    unfold helicoidGradNorm
    rw [hfd b hb]
    congr 1
    have e1 : Linv (1, 0) = c⁻¹ • ((1 : ℝ), (0 : ℝ)) := by rw [hLinv]; simp [div_eq_inv_mul]
    have e2 : Linv (0, 1) = ((0 : ℝ), (1 : ℝ)) := by rw [hLinv]; simp
    have hb1 : b.1 = c * (Linv b).1 := by rw [hLinv]; simp [mul_div_cancel₀ b.1 hc.ne']
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, e1, e2, map_smul,
      smul_eq_mul]
    rw [hb1]
    rw [show c * (c⁻¹ * (fderiv ℝ u (Linv b)) (1, 0)) = (fderiv ℝ u (Linv b)) (1, 0) by
      rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]]
    rw [show (c * (Linv b).1) ^ 2 + (c * p) ^ 2 = c ^ 2 * ((Linv b).1 ^ 2 + p ^ 2) by ring,
      show (c * (fderiv ℝ u (Linv b)) (0, 1)) ^ 2 = c ^ 2 * (fderiv ℝ u (Linv b)) (0, 1) ^ 2 by ring,
      mul_div_mul_left _ _ (pow_ne_zero 2 hc.ne')]
  refine ⟨σ '' K, W', u', hK.image (continuous_const_smul c), image_mono hKN, hWo', hWc',
    contDiffOn_const.mul (hu.comp Linv.contDiff.contDiffOn (fun b hb => hb)),
    ⟨φ.trans (e.trans ψ), fun b => ?_⟩, ?_⟩
  · change c • (e (φ b) : E3) = _
    rw [he]
    change c • (helicoidMap p (Linv b) + u (Linv b) • helicoidNormal p (Linv b)) = _
    rw [smul_add, helicoidMap_smul, smul_smul, ← helicoidNormal_smul c p hc (Linv b)]
    have := ιL b
    simp only [ι] at this
    rw [this]
  · -- decay
    have hL : Tendsto Linv (cobounded (ℝ × ℝ) ⊓ 𝓟 W') (cobounded (ℝ × ℝ) ⊓ 𝓟 W) := by
      refine Tendsto.inf ?_ (tendsto_principal_principal.mpr fun b hb => hb)
      rw [← tendsto_norm_atTop_iff_cobounded]
      have hb0 : Tendsto (fun b : ℝ × ℝ => min c⁻¹ 1 * ‖b‖) (cobounded (ℝ × ℝ)) atTop :=
        (tendsto_norm_cobounded_atTop).const_mul_atTop (lt_min (inv_pos.mpr hc) one_pos)
      refine tendsto_atTop_mono (fun b => ?_) hb0
      rw [hLinv]
      simp only [Prod.norm_def, Real.norm_eq_abs, abs_div, abs_of_pos hc]
      rw [mul_max_of_nonneg _ _ (le_min (inv_pos.mpr hc).le zero_le_one)]
      apply max_le_max
      · rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
      · exact mul_le_of_le_one_left (abs_nonneg _) (min_le_right _ _)
    have hcomp := (hdec.comp hL).const_mul (max c 1)
    rw [mul_zero] at hcomp
    refine squeeze_zero' (Eventually.of_forall fun b => add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) ?_ hcomp
    filter_upwards [inf_le_right (a := cobounded (ℝ × ℝ)) (mem_principal_self W')] with b hb
    rw [hgrad b hb]
    simp only [Function.comp, u', abs_mul, abs_of_pos hc]
    have g0 : 0 ≤ helicoidGradNorm p u (Linv b) := Real.sqrt_nonneg _
    nlinarith [le_max_left c 1, le_max_right c 1, abs_nonneg (u (Linv b))]

/-- `y ↦ c U(y/c)`, the isometry conjugate to `U` by the homothety of ratio `c > 0`. -/
def conjScale (U : E3 ≃ᵢ E3) (c : ℝ) (hc : 0 < c) : E3 ≃ᵢ E3 where
  toFun y := c • U (c⁻¹ • y)
  invFun y := c • U.symm (c⁻¹ • y)
  left_inv y := by simp [smul_smul, hc.ne']
  right_inv y := by simp [smul_smul, hc.ne']
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    rw [dist_smul₀, U.dist_eq, dist_smul₀, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hc,
      ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

theorem conjScale_image_smul (U : E3 ≃ᵢ E3) (c : ℝ) (hc : 0 < c) (A : Set E3) :
    conjScale U c hc '' ((fun x => c • x) '' A) = (fun x => c • x) '' (U '' A) := by
  rw [image_image, image_image]
  congr 1
  funext a
  change c • U (c⁻¹ • c • a) = c • U a
  rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

theorem conjScale_symm_image_smul (U : E3 ≃ᵢ E3) (c : ℝ) (hc : 0 < c) (A : Set E3) :
    (conjScale U c hc).symm '' ((fun x => c • x) '' A) = (fun x => c • x) '' (U.symm '' A) := by
  rw [image_image, image_image]
  congr 1
  funext a
  change c • U.symm (c⁻¹ • c • a) = c • U.symm a
  rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

theorem x3Axis_smul (c : ℝ) (hc : 0 < c) : (fun x => c • x) '' x3Axis = x3Axis := by
  ext x
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨c * t, by
      change coordinateToEuclidean ![0, 0, c * t] = c • coordinateToEuclidean ![0, 0, t]
      rw [← map_smul]; congr 1; funext j; fin_cases j <;> simp⟩
  · rintro ⟨t, rfl⟩
    refine ⟨coordinateToEuclidean ![0, 0, t / c], ⟨t / c, rfl⟩, ?_⟩
    change c • coordinateToEuclidean ![0, 0, t / c] = coordinateToEuclidean ![0, 0, t]
    rw [← map_smul]; congr 1; funext j; fin_cases j <;> simp [mul_div_cancel₀ t hc.ne']

theorem graphEnd_isometry {M H : Set E3} (V : E3 ≃ᵢ E3) (h : HasC1GraphEnd M H) :
    HasC1GraphEnd (V '' M) (V '' H) := by
  obtain ⟨U, p, hp, rfl, hg⟩ := h
  refine ⟨U.trans V, p, hp, by rw [image_image]; rfl, ?_⟩
  have : (U.trans V).symm '' (V '' M) = U.symm '' M := by
    rw [image_image]; congr 1; funext x; simp
  rwa [this]

theorem graphEnd_smul' {M H : Set E3} {c : ℝ} (hc : 0 < c) (h : HasC1GraphEnd M H) :
    HasC1GraphEnd ((fun x => c • x) '' M) ((fun x => c • x) '' H) := by
  obtain ⟨U, p, hp, rfl, hg⟩ := h
  refine ⟨conjScale U c hc, c * p, mul_ne_zero hc.ne' hp, ?_, ?_⟩
  · rw [← helicoidSurface_smul c p hc, conjScale_image_smul]
  · rw [conjScale_symm_image_smul]
    exact graphEnd_smul hc hg

theorem helicoidAxis_isometry {H Z : Set E3} (V : E3 ≃ᵢ E3) (h : IsHelicoidWithAxis H Z) :
    IsHelicoidWithAxis (V '' H) (V '' Z) := by
  obtain ⟨U, p, hp, rfl, rfl⟩ := h
  exact ⟨U.trans V, p, hp, by rw [image_image]; rfl, by rw [image_image]; rfl⟩

theorem helicoidAxis_smul {H Z : Set E3} {c : ℝ} (hc : 0 < c) (h : IsHelicoidWithAxis H Z) :
    IsHelicoidWithAxis ((fun x => c • x) '' H) ((fun x => c • x) '' Z) := by
  obtain ⟨U, p, hp, rfl, rfl⟩ := h
  refine ⟨conjScale U c hc, c * p, mul_ne_zero hc.ne' hp, ?_, ?_⟩
  · rw [← helicoidSurface_smul c p hc, conjScale_image_smul]
  · conv_rhs => rw [← x3Axis_smul c hc]
    rw [conjScale_image_smul]

theorem line_isometry {ℓ : Set E3} {v : E3} (V : E3 ≃ᵢ E3) (h : IsLineWithDirection ℓ v) :
    IsLineWithDirection (V '' ℓ) (V.toRealAffineIsometryEquiv.linearIsometryEquiv v) := by
  obtain ⟨hv, a, rfl⟩ := h
  let A := V.toRealAffineIsometryEquiv
  refine ⟨fun h0 => hv (A.linearIsometryEquiv.map_eq_zero_iff.mp h0), V a, ?_⟩
  rw [← range_comp]
  congr 1
  funext t
  have := A.map_vadd a (t • v)
  change V (a + t • v) = V a + t • A.linearIsometryEquiv v
  rw [add_comm a, ← map_smul]
  exact this.trans (add_comm _ _)

theorem line_smul {ℓ : Set E3} {v : E3} {c : ℝ} (hc : 0 < c) (h : IsLineWithDirection ℓ v) :
    IsLineWithDirection ((fun x => c • x) '' ℓ) (c • v) := by
  obtain ⟨hv, a, rfl⟩ := h
  refine ⟨smul_ne_zero hc.ne' hv, c • a, ?_⟩
  rw [← range_comp]
  congr 1
  funext t
  simp [smul_add, smul_smul, mul_comm]

theorem embedded_isometry {M : Set E3} (V : E3 ≃ᵢ E3) (h : IsEmbeddedMinimalPuncturedTorus M) :
    IsEmbeddedMinimalPuncturedTorus (V '' M) := by
  obtain ⟨s, rfl⟩ := h
  obtain ⟨F, hF⟩ := frame_of_isometry V.symm
  refine ⟨s.transport F, ?_⟩
  change range (coordinateToEuclidean ∘ (F.homeo ∘ s.position)) = V '' range (coordinateToEuclidean ∘ s.position)
  rw [← range_comp]
  congr 1
  funext q
  exact hF (s.position q)

theorem embedded_smul {M : Set E3} {c : ℝ} (hc : 0 < c) (h : IsEmbeddedMinimalPuncturedTorus M) :
    IsEmbeddedMinimalPuncturedTorus ((fun x => c • x) '' M) := by
  obtain ⟨s, rfl⟩ := h
  exact ⟨s.scale c hc, s.scale_image c hc⟩

theorem classC_isometry {M : Set E3} (V : E3 ≃ᵢ E3) (h : InClassC M) : InClassC (V '' M) := by
  obtain ⟨hs, H, Z, ℓ, w, v, hHZ, hg, hZ, hZw, hℓ, hℓM, hvw⟩ := h
  let L := V.toRealAffineIsometryEquiv.linearIsometryEquiv
  refine ⟨embedded_isometry V hs, V '' H, V '' Z, V '' ℓ, L w, L v, helicoidAxis_isometry V hHZ,
    graphEnd_isometry V hg, image_mono hZ, line_isometry V hZw, line_isometry V hℓ, image_mono hℓM, ?_⟩
  rw [LinearIsometryEquiv.inner_map_map]; exact hvw

theorem classC_smul {M : Set E3} {c : ℝ} (hc : 0 < c) (h : InClassC M) :
    InClassC ((fun x => c • x) '' M) := by
  obtain ⟨hs, H, Z, ℓ, w, v, hHZ, hg, hZ, hZw, hℓ, hℓM, hvw⟩ := h
  refine ⟨embedded_smul hc hs, _, _, _, c • w, c • v, helicoidAxis_smul hc hHZ, graphEnd_smul' hc hg,
    image_mono hZ, line_smul hc hZw, line_smul hc hℓ, image_mono hℓM, ?_⟩
  rw [inner_smul_left, inner_smul_right, hvw]; simp

/-- Lemma `lem:class-invariance`: `𝓒` is invariant under similarities. -/
theorem classC_similarity {M : Set E3} {c : ℝ} (hc : 0 < c) (V : E3 ≃ᵢ E3) (h : InClassC M) :
    InClassC ((fun x => c • V x) '' M) := by
  have := classC_smul hc (classC_isometry V h)
  rwa [image_image] at this

/-- The surface of a member of Lean's `OriginalSmoothHelicoid`. -/
def ofSmooth (σ : OriginalSmoothHelicoid) : PaperSurface where
  carrier := σ.carrier
  modelTorus := σ.modelTorus
  topologicalType := σ.topologicalType
  position := σ.position
  closedEmbedding := σ.closedEmbedding
  smooth := σ.smooth
  immersion := σ.immersion
  minimal := σ.minimal

theorem tube_to_paper (v : Fin 3 → ℝ) (s r θ : ℝ)
    (h : coordinateToTube v = helicoidTubeMap ((s, r), θ)) :
    coordinateToEuclidean v = helicoidMap 1 (r, θ) + s • helicoidNormal 1 (r, θ) := by
  have h0 := congrArg (fun x : HelicoidTubeCoordinates => x.1.1) h
  have h1 := congrArg (fun x : HelicoidTubeCoordinates => x.1.2) h
  have h2 := congrArg (fun x : HelicoidTubeCoordinates => x.2) h
  simp only [coordinateToTube, helicoidTubeMap, helicoidNormalMap, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.proj_apply] at h0 h1 h2
  have hQ : Real.sqrt (r ^ 2 + 1 ^ 2) = helicoidQ r := by rw [helicoidQ]; congr 1; ring
  unfold helicoidMap helicoidNormal
  simp only
  rw [hQ, ← map_smul, ← map_smul, ← map_add]
  congr 1
  funext j
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero]; rw [h0]; ring
  · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero]; rw [h1]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; rw [h2, helicoidAngle]; ring

/-- A surface of Lean's `C¹` class, normalized by `x ↦ α R_π x` (a similarity), belongs to `𝓒`
in the sense of Definition `defn:class` (with `H = H₁` and `U = id`). -/
theorem normalized_classC (σ : OriginalSmoothHelicoid) (hg : σ.HasManuscriptGraph) :
    ∃ (P : PaperSurface) (c : ℝ) (V : E3 ≃ᵢ E3), 0 < c ∧
      P.image = (fun x => c • V x) '' σ.image ∧ InClassC P.image := by
  classical
  set α := σ.axes.pitch with hαdef
  have hα : α ≠ 0 := σ.axes.pitch_ne
  set N := axisSpatialNormalization σ.axes.pitch_ne ![0, 0, 0] with hNdef
  have hN (v : Fin 3 → ℝ) : N v = ![-(α * v 0), -(α * v 1), α * v 2] := by
    rw [hNdef, axisSpatialNormalization_apply]
    funext j; fin_cases j <;> simp [hαdef]
  have habs : 0 < |α| := abs_pos.mpr hα
  set ε := α / |α| with hεdef
  have hε : ε * ε = 1 := by
    rw [hεdef, div_mul_div_comm, ← sq, ← sq, sq_abs, div_self (pow_ne_zero 2 hα)]
  have hεα : |α| * ε = α := by rw [hεdef, mul_div_cancel₀ α habs.ne']
  let Llin : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v => ![-(ε * v 0), -(ε * v 1), ε * v 2]
      map_add' := fun x y => by funext j; fin_cases j <;> simp <;> ring
      map_smul' := fun k x => by funext j; fin_cases j <;> simp <;> ring }
  have hinv : ∀ v, Llin (Llin v) = v := fun v => by
    funext j
    fin_cases j
    · show -(ε * -(ε * v 0)) = v 0; linear_combination v 0 * hε
    · show -(ε * -(ε * v 1)) = v 1; linear_combination v 1 * hε
    · show ε * (ε * v 2) = v 2; linear_combination v 2 * hε
  let L₀ : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) := (LinearEquiv.ofInvolutive Llin hinv).toContinuousLinearEquiv
  have hL₀ (v : Fin 3 → ℝ) : L₀ v = ![-(ε * v 0), -(ε * v 1), ε * v 2] := rfl
  have orth : ∀ u v, L₀ u ⬝ᵥ L₀ v = u ⬝ᵥ v := by
    intro u v
    simp only [hL₀, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    linear_combination (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * hε
  let F₀ : HelicoidSpatialFrame := ⟨L₀, orth, 0⟩
  let P := ((ofSmooth σ).transport F₀).scale |α| habs
  have hPpos (x : σ.carrier) : P.position x = N (σ.position x) := by
    show |α| • ((0 : Fin 3 → ℝ) + L₀ (σ.position x)) = N (σ.position x)
    rw [hN, hL₀, zero_add]
    funext j
    fin_cases j
    · show |α| * -(ε * σ.position x 0) = -(α * σ.position x 0)
      linear_combination -(σ.position x 0) * hεα
    · show |α| * -(ε * σ.position x 1) = -(α * σ.position x 1)
      linear_combination -(σ.position x 1) * hεα
    · show |α| * (ε * σ.position x 2) = α * σ.position x 2
      linear_combination (σ.position x 2) * hεα
  have himgP : P.image = (fun x => |α| • F₀.isometry x) '' σ.image := by
    rw [PaperSurface.scale_image, ← image_image (fun x => |α| • x) F₀.isometry]
    congr 1
    change range (coordinateToEuclidean ∘ (F₀.homeo ∘ σ.position)) =
      F₀.isometry '' range (coordinateToEuclidean ∘ σ.position)
    rw [← range_comp]
    rfl
  refine ⟨P, |α|, F₀.isometry, habs, himgP, ?_⟩
  -- the graph end
  let X'' : σ.carrier → E3 := coordinateToEuclidean ∘ P.position
  have hX''v (x : σ.carrier) : X'' x = coordinateToEuclidean (N (σ.position x)) := by
    show coordinateToEuclidean (P.position x) = _
    rw [hPpos]
  have hX'' : IsClosedEmbedding X'' :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph.isClosedEmbedding).comp
      P.closedEmbedding
  have Ycont : Continuous (coordinateToTube ∘ N ∘ σ.position) :=
    coordinateToTube.continuous.comp (N.continuous.comp σ.closedEmbedding.continuous)
  have tails := homeomorphic_punctured_surface_connected_tails (0 : PeriodTorus σ.modelTorus)
    σ.topologicalType
  obtain ⟨S, hSc, R, -, E, u, hu, hform, hdec⟩ :=
    HasCompactComplementC1Graph.round_exterior hg Ycont tails
  let K := X'' '' Sᶜ
  let W := exteriorPlaneBase R
  have hWc : Wᶜ = closedBall (0 : ℝ × ℝ) R := by
    ext b; simp [W, exteriorPlaneBase, not_lt, mem_closedBall, dist_zero_right]
  let φ := hX''.isEmbedding.toHomeomorph
  have hφ (y : σ.carrier) : (φ y : E3) = X'' y := rfl
  have notK (y : σ.carrier) (hy : y ∈ S) : X'' y ∉ K := by
    rintro ⟨y', hy', he⟩
    exact hy' (hX''.injective he ▸ hy)
  let e : W ≃ₜ (P.image \ K : Set E3) :=
    { toFun := fun b => ⟨X'' (E.symm b), ⟨_, rfl⟩, notK _ (E.symm b).2⟩
      invFun := fun z => E ⟨φ.symm ⟨z.1, z.2.1⟩, by
        by_contra hn
        apply z.2.2
        refine ⟨_, hn, ?_⟩
        rw [← hφ, φ.apply_symm_apply]⟩
      left_inv := fun b => by
        have h1 : (⟨X'' (E.symm b), ⟨_, rfl⟩⟩ : range X'') = φ (E.symm b) := rfl
        simp only [h1, φ.symm_apply_apply]
        exact E.apply_symm_apply b
      right_inv := fun z => by
        apply Subtype.ext
        simp only [Homeomorph.symm_apply_apply]
        rw [← hφ, φ.apply_symm_apply]
      continuous_toFun := continuous_induced_rng.2
        (hX''.continuous.comp (continuous_subtype_val.comp E.symm.continuous))
      continuous_invFun := E.continuous.comp (continuous_induced_rng.2
        (φ.symm.continuous.comp (continuous_induced_rng.2 continuous_subtype_val))) }
  have hext (b : W) : extendOpenScalar u b.1 = u b := by
    simp [extendOpenScalar]
  have hstd : HasC1GraphEndOverStandard P.image 1 := by
    refine ⟨K, W, extendOpenScalar u, hSc.image hX''.continuous, ?_, exteriorPlaneBase_isOpen R,
      by rw [hWc]; exact isCompact_closedBall _ _, hu, ⟨e, fun b => ?_⟩, ?_⟩
    · rintro _ ⟨y, -, rfl⟩; exact ⟨y, rfl⟩
    · change X'' (E.symm b) = _
      rw [hX''v, hext]
      exact tube_to_paper _ (u b) b.1.1 b.1.2 (hform b).2
    · rw [← Filter.subtype_coe_map_comap, tendsto_map'_iff]
      refine hdec.congr fun b => ?_
      simp only [Function.comp, hext]
      congr 1
      unfold helicoidGradNorm helicoidGraphGradientNorm
      rw [helicoidQ, Real.sq_sqrt (by positivity)]
      congr 3
      ring
  -- axis and line
  have hZ : x3Axis ⊆ P.image := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨q, hq⟩ := σ.axes.vertical (t / α)
    refine ⟨q, ?_⟩
    change X'' q = _
    rw [hX''v, hq, hN]
    congr 1
    funext j; fin_cases j <;> simp [mul_div_cancel₀ t hα]
  set Pt := σ.axes.horizontalPoint
  set d := σ.axes.horizontalDirection
  have hD : coordinateToEuclidean (N ![d.re, d.im, 0]) ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : E3 => WithLp.ofLp x 0) h
    have h1 := congrArg (fun x : E3 => WithLp.ofLp x 1) h
    simp [hN, hα] at h0 h1
    have u1 : ‖d‖ = 1 := σ.axes.unit
    have hd0 : d = 0 := Complex.ext h0 h1
    rw [hd0, norm_zero] at u1
    exact zero_ne_one u1
  have hline : IsLineWithDirection (range fun t : ℝ => coordinateToEuclidean (N Pt) +
      t • coordinateToEuclidean (N ![d.re, d.im, 0])) (coordinateToEuclidean (N ![d.re, d.im, 0])) :=
    ⟨hD, _, rfl⟩
  have hlineM : (range fun t : ℝ => coordinateToEuclidean (N Pt) +
      t • coordinateToEuclidean (N ![d.re, d.im, 0])) ⊆ P.image := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨q, hq⟩ := σ.axes.horizontal t
    refine ⟨q, ?_⟩
    change X'' q = _
    rw [hX''v, hq]
    show coordinateToEuclidean (N (Pt + t • ![d.re, d.im, 0])) =
      coordinateToEuclidean (N Pt) + t • coordinateToEuclidean (N ![d.re, d.im, 0])
    rw [← map_smul, ← map_add]
    congr 1
    rw [hN, hN, hN]
    funext j; fin_cases j <;> simp <;> ring
  refine ⟨⟨P, rfl⟩, helicoidSurface 1, x3Axis, _, e3, _,
    ⟨IsometryEquiv.refl E3, 1, one_ne_zero, (image_id _).symm, (image_id _).symm⟩,
    ⟨IsometryEquiv.refl E3, 1, one_ne_zero, (image_id _).symm, by
      rw [show (IsometryEquiv.refl E3).symm '' P.image = P.image from image_id _]; exact hstd⟩,
    hZ, x3Axis_vertical, hline, hlineM, ?_⟩
  rw [inner_e3, ofLp_coord, hN]
  simp

/-- Theorem 1.5 (`thm:class`)(1), clause `M₀ ∈ 𝓒` (with Lean's model surface). -/
theorem model_in_classC : InClassC leanModelSurface := by
  obtain ⟨-, ⟨s, U, hsU⟩, -⟩ := manuscript_theorem_one_one
  obtain ⟨P, c, V, hc, hP, hC⟩ := normalized_classC s.1 s.2
  have r₁ : (spatialSimilaritySetoid E3).r P.image s.1.image := by
    apply (spatialSimilaritySetoid E3).iseqv.symm
    exact (spatial_similarity_iff_positive_scale_isometry _ _).mpr ⟨c, V, hc, hP.symm⟩
  have r₂ := (spatialSimilaritySetoid E3).iseqv.trans r₁
    ((spatialSimilaritySetoid E3).iseqv.trans (isometric_rel s.1.image U) (Quotient.exact hsU))
  obtain ⟨k, f, hk, e⟩ := (spatial_similarity_iff_positive_scale_isometry _ _).mp r₂
  rw [leanModelSurface, ← e]
  exact classC_similarity hk f hC

theorem theorem_1_5_part_1 : Theorem15Part1 := by
  have hemb : IsClosedEmbedding certifiedTorusImmersion := manuscript_theorem_one_one.2.2.1
  let x₁ := certifiedTorusImmersion onePt
  have hM0 : paperM0 = (IsometryEquiv.addRight (-x₁)) '' leanModelSurface := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨certifiedTorusImmersion q, ⟨q, rfl⟩, by simp [paperX0, x₁, sub_eq_add_neg]⟩
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      exact ⟨q, by simp [paperX0, x₁, sub_eq_add_neg]⟩
  have hC : InClassC paperM0 := by rw [hM0]; exact classC_isometry _ model_in_classC
  let p := certifiedClosedParameters
  have ht := p.height_pos
  have hg := actual_global_conformal_harmonic_immersion ht p.abscissa_mem one_ne_zero
    p.vertical_closed p.horizontal_closed
  refine ⟨hC, fun M hM => classC_similar hM hC, ?_, sub_self _, ?_, fun z hz => ?_, fun z hz => ?_, ?_⟩
  · exact (Homeomorph.subRight x₁).isClosedEmbedding.comp hemb
  · exact hg.2.1.sub analyticOnNhd_const
  · have e : fderiv ℝ X0global z =
        fderiv ℝ (actualGlobalImmersion t0 a0 1 ht) z := fderiv_sub_const _
    rw [e]
    exact ((hg.2.2.2 z hz).2.1)
  · simp [paperX0, certifiedTorusImmersion, onePt, rhombicAxisPoint, X0global, map_sub]
    exact actualTorusImmersion_projection _ _ _ _ _ z
  · intro z hz hm hp j
    obtain ⟨hf, hper, hd, hu⟩ := actualGlobalImmersion_scalar_conditions ht p.abscissa_mem one_ne_zero
      p.vertical_closed p.horizontal_closed j
    have h2 := (rhombicGlobalRealPrimitive_hasFDerivAt ht hf hper hd hu hz).sub_const
      (actualGlobalImmersion t0 a0 1 ht 1 j)
    have hwa : (rhombicPeriodPair t0 ht).weierstrassP (a0 : ℂ) =
        ((Real.pi / t0 : ℝ) : ℂ) - thetaZeta t0 1 := by
      have hl := thetaG_eq_weierstrassP_of_pos ht ht a0
        (real_not_mem_rhombic_lattice_of_pos ht p.abscissa_mem.1 (by linarith [p.abscissa_mem.2]))
      have hz0 := p.vertical_closed
      rw [hl] at hz0
      rw [thetaZeta_one]
      linear_combination hz0
    have hcoef : coordinateData t0 a0 1 ht z j = Phi0 z j := by
      rw [coordinateData_eq_original ht p.abscissa_mem hz hm hp, hwa]
      fin_cases j <;> simp [Phi0, g1, dh0, certifiedPeriodPair] <;> ring
    rw [← hcoef]
    exact h2

theorem theorem_1_5_part_3 : Theorem15Part3 := by
  let p := certifiedClosedParameters
  obtain ⟨hbt, hba⟩ := certifiedClosedParameters_bounds
  have hT := ellipticVerticalUpper_location
  have hdom : p.t ∈ Ioo (0 : ℝ) ellipticVerticalUpper := by
    refine ⟨p.height_pos, ?_⟩
    have h1 := hbt.2
    norm_num [rootTUpper] at h1
    linarith [hT.1]
  have ha : p.a = verticalA p.t := verticalA_unique hdom p.abscissa_mem p.vertical_closed
  have hzero : originalPeriodAlong p.t = 0 := by
    rw [originalPeriodAlong_eq_actual hdom]
    change thetaHorizontalPeriod p.t (verticalA p.t) = 0
    rw [← ha]
    exact p.horizontal_closed
  obtain ⟨t, ht, hu⟩ := existsUnique_originalPeriodAlong_zero_full_domain
  have htp : p.t = t := hu _ ⟨hdom, hzero⟩
  refine ⟨p.t, p.a, p.height_pos, fun s => ⟨fun hs => (hu s hs).trans htp.symm, ?_⟩, p.abscissa_mem,
    fun a ha01 => ?_, ?_, ?_, rfl, rfl⟩
  · rintro rfl; exact ⟨hdom, hzero⟩
  · have hl := thetaG_eq_weierstrassP_of_pos p.height_pos p.height_pos a
      (real_not_mem_rhombic_lattice_of_pos p.height_pos ha01.1 (by linarith [ha01.2]))
    rw [thetaZeta_one]
    constructor
    · intro h
      have hz : thetaG p.t a = 0 := by rw [hl, h]; ring
      exact (verticalA_unique hdom ha01 hz).trans ha.symm
    · rintro rfl
      have hz := p.vertical_closed
      rw [hl] at hz
      linear_combination hz
  · have h1 := hbt; norm_num [rootTLower, rootTUpper] at h1 ⊢; exact h1
  · have h1 := hba; norm_num [rootALower, rootAUpper] at h1 ⊢; exact h1

end TwoAxisHelicoid.Paper
