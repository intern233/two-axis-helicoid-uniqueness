import TwoAxisHelicoid.CM2Cor213SheetUniq
import TwoAxisHelicoid.CM2Cor213LocalSheets

/-!
# CM II Corollary 2.13 & Proposition 4.15: single-step continuous Harnack sheet lift

Proves the single-step Harnack sheet propagation theorem shared by both two-surface lifting
(CM II Corollary 2.13) and single-surface multi-sheet lifting (CM II Proposition 4.15):

* `cm2HarnackStepFactor`: explicit per-step separation growth factor
  `max (12 * minimalGraphSeparationHarnackConstant) 1`.
* `cm2_lift_single_step`: advances a continuous matched sheet `L_prev` over a continuous step
  `q₁_prev → q₁_next` of intrinsic length `< r / 80`, preserving `(5 * r, r)` sheet disjointness,
  controlling intrinsic travel via `cm2_uniformTangentGraph_riemannianEDist_tight`, and proving
  continuity of `L_next` by sequential compactness + `cm2_uniformTangentGraph_normal_line_unique`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
section CM2Cor213LiftStep

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Per-step Harnack separation growth factor `max (12 * minimalGraphSeparationHarnackConstant) 1`. -/
def cm2HarnackStepFactor : ℝ :=
  max (12 * minimalGraphSeparationHarnackConstant) 1

theorem cm2HarnackStepFactor_ge_one : 1 ≤ cm2HarnackStepFactor :=
  le_max_right _ _

theorem cm2HarnackStepFactor_pos : 0 < cm2HarnackStepFactor :=
  lt_of_lt_of_le zero_lt_one cm2HarnackStepFactor_ge_one

private theorem cm2_lift_single_step_point
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace ℂ M₁] [IsManifold 𝓘(ℝ,ℂ) ∞ M₁] [T2Space M₁]
    [TopologicalSpace M₂] [ChartedSpace ℂ M₂] [IsManifold 𝓘(ℝ,ℂ) ∞ M₂] [T2Space M₂]
    (g₁ : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M₁)
    {Y₁ : M₁ → Fin 3 → ℝ} {Y₂ : M₂ → Fin 3 → ℝ}
    {N₁ : M₁ → SurfaceEuclideanSpace} {N₂ : M₂ → SurfaceEuclideanSpace}
    (embedded₁ : IsEmbedding Y₁) (embedded₂ : IsEmbedding Y₂)
    (smoothY₁ : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y₁)
    (isometric₁ : ∀ (q : M₁) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y₁) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y₁) q w⟫ =
        g₁.inner q v w)
    (regular₁ : ∀ q, RegularImmersionChart Y₁ (chartAt ℂ q))
    (regular₂ : ∀ q, RegularImmersionChart Y₂ (chartAt ℂ q))
    (minimal₁ : ∀ q, coordinateMeanCurvature (Y₁ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (minimal₂ : ∀ q, coordinateMeanCurvature (Y₂ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (unit₁ : ∀ q, ‖N₁ q‖ = 1) (unit₂ : ∀ q, ‖N₂ q‖ = 1)
    (perpendicular₁ : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y₁ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N₁ q⟫ = 0)
    (perpendicular₂ : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y₂ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N₂ q⟫ = 0)
    {B r step_e ρ_k : ℝ} (hB : 0 ≤ B) (hr : 0 < r) (hsmall : 200 * B * (5 * r) ≤ 1)
    (hstepR : step_e ≤ r / 80)
    (hρ0 : 0 ≤ ρ_k) (hρMax : 120 * (cm2HarnackStepFactor * ρ_k) ≤ r)
    {q₁p q₁n : M₁} {q₂p : M₂}
    (hdistStep : riemannianEDistOf g₁ q₁p q₁n < ENNReal.ofReal (r / 80))
    (hXstep : ‖coordinateToEuclidean (Y₁ q₁n) - coordinateToEuclidean (Y₁ q₁p)‖ ≤ step_e)
    (hclosePrev : ‖coordinateToEuclidean (Y₂ q₂p) - coordinateToEuclidean (Y₁ q₁p)‖ ≤ ρ_k)
    (S₁ : Set M₁) (S₂ : Set M₂)
    (hq₁pIn : q₁p ∈ S₁) (hq₁nIn : q₁n ∈ S₁) (hq₂pIn : q₂p ∈ S₂)
    (G₁ : ∀ q ∈ S₁, UniformTangentGraph Y₁ N₁ q B (5 * r))
    (G₂ : ∀ q ∈ S₂, UniformTangentGraph Y₂ N₂ q B (5 * r))
    (hS₂ball : ∀ b ∈ ball (0 : normalReferencePlane (N₂ q₂p)) (r / 2),
      (G₂ q₂p hq₂pIn).parameter b ∈ S₂)
    (hdisjOfNotOn : ∀ q₁ (hq₁ : q₁ ∈ S₁), ∀ q₂ (hq₂ : q₂ ∈ S₂),
      ‖coordinateToEuclidean (Y₂ q₂) - coordinateToEuclidean (Y₁ q₁)‖ ≤ r / 2 →
      (∀ a ∈ ball (0 : normalReferencePlane (N₁ q₁)) (5 * r), Y₁ ((G₁ q₁ hq₁).parameter a) ≠ Y₂ q₂) →
      ∀ a ∈ ball (0 : normalReferencePlane (N₁ q₁)) (5 * r),
      ∀ b ∈ ball (0 : normalReferencePlane (N₂ q₂)) r,
        Y₁ ((G₁ q₁ hq₁).parameter a) ≠ Y₂ ((G₂ q₂ hq₂).parameter b))
    (hdisjPrev : ∀ a ∈ ball (0 : normalReferencePlane (N₁ q₁p)) (5 * r),
      ∀ b ∈ ball (0 : normalReferencePlane (N₂ q₂p)) r,
        Y₁ ((G₁ q₁p hq₁pIn).parameter a) ≠ Y₂ ((G₂ q₂p hq₂pIn).parameter b)) :
    ∃ b' ∈ ball (0 : normalReferencePlane (N₂ q₂p)) (r / 2),
    ∃ t' : ℝ, t' ≠ 0 ∧ |t'| ≤ cm2HarnackStepFactor * ρ_k ∧
      ‖b'‖ ≤ step_e + ρ_k + cm2HarnackStepFactor * ρ_k ∧
      coordinateToEuclidean (Y₂ ((G₂ q₂p hq₂pIn).parameter b')) =
        coordinateToEuclidean (Y₁ q₁n) + t' • N₁ q₁n ∧
      (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ‖N₁ q₁n - σ • N₂ q₂p‖ ≤ 1 / 2) := by
  set C_H := minimalGraphSeparationHarnackConstant
  set C_s := cm2HarnackStepFactor
  have hCs1 : 1 ≤ C_s := cm2HarnackStepFactor_ge_one
  have h12CH : 12 * C_H ≤ C_s := le_max_left _ _
  have hsmall1 : 200 * B * r ≤ 1 := by linarith
  have hρ_le_r120 : ρ_k ≤ r / 120 := by nlinarith
  have h60ρ : 60 * ρ_k ≤ r := by linarith
  let G₁p := (G₁ q₁p hq₁pIn).restrict (show r ≤ 5 * r by linarith)
  let G₂p := (G₂ q₂p hq₂pIn).restrict (show r ≤ 5 * r by linarith)
  have hdisj1 : ∀ a ∈ ball (0 : normalReferencePlane (N₁ q₁p)) r,
      ∀ b ∈ ball (0 : normalReferencePlane (N₂ q₂p)) r,
        Y₁ (G₁p.parameter a) ≠ Y₂ (G₂p.parameter b) := fun a ha b hb =>
    hdisjPrev a (ball_subset_ball (by linarith) ha) b hb
  obtain ⟨_, _, _, hstep⟩ := cm2_sheet_harnack_step g₁ G₁p G₂p embedded₁ embedded₂
    smoothY₁ isometric₁ regular₁ regular₂ minimal₁ minimal₂ perpendicular₁ perpendicular₂
    (unit₁ q₁p) (unit₂ q₂p) hB hr hsmall1 hdisj1 h60ρ hclosePrev
  have hdist72 : riemannianEDistOf g₁ q₁p q₁n < ENNReal.ofReal (r / 72) :=
    lt_of_lt_of_le hdistStep (ENNReal.ofReal_le_ofReal (by linarith))
  obtain ⟨b_star, hb_star_r, h_star, hh_star_pos, hh_star_abs, hhit_star⟩ := hstep q₁n hdist72
  have hh_star_ne : h_star ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hh_star_pos; exact lt_irrefl 0 hh_star_pos
  have h3CHρ : 3 * C_H * ρ_k ≤ C_s * ρ_k / 4 := by nlinarith
  have hh_star_le : |h_star| ≤ C_s * ρ_k / 4 := by linarith
  have hb_star_norm : ‖b_star‖ ≤ step_e + ρ_k + C_s * ρ_k / 4 := by
    have hp := G₂p.projection b_star hb_star_r
    have h1 : ‖b_star‖ ≤ ‖coordinateToEuclidean (Y₂ (G₂p.parameter b_star)) -
        coordinateToEuclidean (Y₂ q₂p)‖ := by
      simpa only [hp] using (normalReferencePlane (N₂ q₂p)).norm_orthogonalProjectionOnto_apply_le
        (coordinateToEuclidean (Y₂ (G₂p.parameter b_star)) - coordinateToEuclidean (Y₂ q₂p))
    have h2 : ‖coordinateToEuclidean (Y₂ (G₂p.parameter b_star)) -
        coordinateToEuclidean (Y₁ q₁n)‖ = |h_star| := by
      rw [hhit_star, add_sub_cancel_left, norm_smul, unit₁ q₁p, mul_one, Real.norm_eq_abs]
    have htri1 := norm_sub_le_norm_sub_add_norm_sub
      (coordinateToEuclidean (Y₂ (G₂p.parameter b_star)))
      (coordinateToEuclidean (Y₁ q₁n))
      (coordinateToEuclidean (Y₁ q₁p))
    have htri2 := norm_sub_le_norm_sub_add_norm_sub
      (coordinateToEuclidean (Y₂ (G₂p.parameter b_star)))
      (coordinateToEuclidean (Y₁ q₁p))
      (coordinateToEuclidean (Y₂ q₂p))
    have hcl := hclosePrev; rw [norm_sub_rev] at hcl
    linarith
  have hb_star_half : b_star ∈ ball (0 : normalReferencePlane (N₂ q₂p)) (r / 2) := by
    rw [mem_ball_zero_iff]; linarith
  let q₂_star : M₂ := (G₂ q₂p hq₂pIn).parameter b_star
  have hq₂_star_in : q₂_star ∈ S₂ := hS₂ball b_star hb_star_half
  have hcloseStar : ‖coordinateToEuclidean (Y₂ q₂_star) - coordinateToEuclidean (Y₁ q₁n)‖ ≤
      C_s * ρ_k / 4 := by
    change ‖coordinateToEuclidean (Y₂ (G₂p.parameter b_star)) - coordinateToEuclidean (Y₁ q₁n)‖ ≤ _
    rw [hhit_star, add_sub_cancel_left, norm_smul, unit₁ q₁p, mul_one, Real.norm_eq_abs]
    exact hh_star_le
  have hNchange : ‖N₁ q₁n - N₁ q₁p‖ ≤ 1 / 50 := by
    obtain ⟨a₁, ha₁, hq₁eq⟩ := cm2_intrinsic_ball_on_sheet g₁ embedded₁ smoothY₁ isometric₁ regular₁
      G₁p (unit₁ q₁p) (by positivity) (by linarith : r / 80 ≤ r) hdistStep
    rw [← hq₁eq]
    have hnc := G₁p.normal_change a₁ (ball_subset_ball (by linarith) ha₁)
    have ha1lt : ‖a₁‖ < r / 80 := mem_ball_zero_iff.mp ha₁
    nlinarith
  have hnotOnNext : ∀ a ∈ ball (0 : normalReferencePlane (N₁ q₁n)) (5 * r),
      Y₁ ((G₁ q₁n hq₁nIn).parameter a) ≠ Y₂ q₂_star := by
    intro a ha heq
    have h1 : coordinateToEuclidean (Y₁ ((G₁ q₁n hq₁nIn).parameter 0)) =
        coordinateToEuclidean (Y₁ q₁n) + (0 : ℝ) • N₁ q₁p := by
      rw [(G₁ q₁n hq₁nIn).center, zero_smul, add_zero]
    have h2 : coordinateToEuclidean (Y₁ ((G₁ q₁n hq₁nIn).parameter a)) =
        coordinateToEuclidean (Y₁ q₁n) + h_star • N₁ q₁p := by
      rw [heq]; exact hhit_star
    have hnearN : ‖N₁ q₁p - (1 : ℝ) • N₁ q₁n‖ ≤ 1 / 2 := by
      rw [one_smul, norm_sub_rev]; linarith
    have huniq := cm2_uniformTangentGraph_normal_line_unique (G₁ q₁n hq₁nIn)
      embedded₁ regular₁ perpendicular₁ (unit₁ q₁n) hB hsmall (unit₁ q₁p)
      (Or.inl rfl) hnearN (mem_ball_self (by positivity)) ha h1 h2
    exact hh_star_ne huniq.1.symm
  have hdisjStar5 := hdisjOfNotOn q₁n hq₁nIn q₂_star hq₂_star_in (by linarith) hnotOnNext
  let G₁n := (G₁ q₁n hq₁nIn).restrict (show r ≤ 5 * r by linarith)
  let G₂s := (G₂ q₂_star hq₂_star_in).restrict (show r ≤ 5 * r by linarith)
  have hdisjStar1 : ∀ a ∈ ball (0 : normalReferencePlane (N₁ q₁n)) r,
      ∀ b ∈ ball (0 : normalReferencePlane (N₂ q₂_star)) r,
        Y₁ (G₁n.parameter a) ≠ Y₂ (G₂s.parameter b) := fun a ha b hb =>
    hdisjStar5 a (ball_subset_ball (by linarith) ha) b hb
  obtain ⟨_, _, ⟨b₀, hb₀r, t', ht'pos, ht'abs, hhit'⟩, _⟩ := cm2_sheet_harnack_step g₁ G₁n G₂s
    embedded₁ embedded₂ smoothY₁ isometric₁ regular₁ regular₂ minimal₁ minimal₂
    perpendicular₁ perpendicular₂ (unit₁ q₁n) (unit₂ q₂_star) hB hr hsmall1 hdisjStar1
    (by linarith : 60 * (C_s * ρ_k / 4) ≤ r) hcloseStar
  have ht'ne : t' ≠ 0 := by intro h0; rw [h0, mul_zero] at ht'pos; exact lt_irrefl 0 ht'pos
  have ht'le : |t'| ≤ C_s * ρ_k := by
    have hnn : 0 ≤ C_s * ρ_k := mul_nonneg (by linarith) hρ0
    linarith
  have hb₀norm : ‖b₀‖ < r / 20 := by
    have hp := G₂s.projection b₀ hb₀r
    have h1 : ‖b₀‖ ≤ ‖coordinateToEuclidean (Y₂ (G₂s.parameter b₀)) -
        coordinateToEuclidean (Y₂ q₂_star)‖ := by
      simpa only [hp] using (normalReferencePlane (N₂ q₂_star)).norm_orthogonalProjectionOnto_apply_le
        (coordinateToEuclidean (Y₂ (G₂s.parameter b₀)) - coordinateToEuclidean (Y₂ q₂_star))
    have h2 : ‖coordinateToEuclidean (Y₂ (G₂s.parameter b₀)) -
        coordinateToEuclidean (Y₁ q₁n)‖ = |t'| := by
      rw [hhit', add_sub_cancel_left, norm_smul, unit₁ q₁n, mul_one, Real.norm_eq_abs]
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (coordinateToEuclidean (Y₂ (G₂s.parameter b₀)))
      (coordinateToEuclidean (Y₁ q₁n))
      (coordinateToEuclidean (Y₂ q₂_star))
    rw [norm_sub_rev (coordinateToEuclidean (Y₁ q₁n)) (coordinateToEuclidean (Y₂ q₂_star))] at htri
    linarith
  have hstarDistPrev : ‖coordinateToEuclidean (Y₂ q₂_star) - coordinateToEuclidean (Y₂ q₂p)‖ ≤
      r / 10 := by
    have htr := (G₂ q₂p hq₂pIn).travel b_star (ball_subset_ball (by linarith) hb_star_half)
    rw [dist_eq_norm] at htr
    linarith
  let G₂pHalf := (G₂ q₂p hq₂pIn).restrict (show r / 2 ≤ 5 * r by linarith)
  let G₂s20 := G₂s.restrict (show r / 20 ≤ r by linarith)
  have hmeetStar : ∃ a ∈ ball (0 : normalReferencePlane (N₂ q₂p)) (r / 2),
      ∃ b ∈ ball (0 : normalReferencePlane (N₂ q₂_star)) (r / 20),
        G₂pHalf.parameter a = G₂s20.parameter b :=
    ⟨b_star, hb_star_half, 0, mem_ball_self (by positivity), by rw [G₂s20.center]; rfl⟩
  have hsubPrev := cm2_uniformTangentGraph_sheet_subset G₂pHalf G₂s20
    embedded₂ regular₂ (unit₂ q₂p) hstarDistPrev (by linarith) hmeetStar
  obtain ⟨b', hb'half, hb'eq⟩ := hsubPrev b₀ (mem_ball_zero_iff.mpr hb₀norm)
  have hhit_b' : coordinateToEuclidean (Y₂ ((G₂ q₂p hq₂pIn).parameter b')) =
      coordinateToEuclidean (Y₁ q₁n) + t' • N₁ q₁n := by
    change coordinateToEuclidean (Y₂ (G₂pHalf.parameter b')) = _
    rw [hb'eq]
    exact hhit'
  have hb'norm : ‖b'‖ ≤ step_e + ρ_k + C_s * ρ_k := by
    have hp := (G₂ q₂p hq₂pIn).projection b' (ball_subset_ball (by linarith) hb'half)
    have h1 : ‖b'‖ ≤ ‖coordinateToEuclidean (Y₂ ((G₂ q₂p hq₂pIn).parameter b')) -
        coordinateToEuclidean (Y₂ q₂p)‖ := by
      simpa only [hp] using (normalReferencePlane (N₂ q₂p)).norm_orthogonalProjectionOnto_apply_le
        (coordinateToEuclidean (Y₂ ((G₂ q₂p hq₂pIn).parameter b')) - coordinateToEuclidean (Y₂ q₂p))
    have h2 : ‖coordinateToEuclidean (Y₂ ((G₂ q₂p hq₂pIn).parameter b')) -
        coordinateToEuclidean (Y₁ q₁n)‖ = |t'| := by
      rw [hhit_b', add_sub_cancel_left, norm_smul, unit₁ q₁n, mul_one, Real.norm_eq_abs]
    have htri1 := norm_sub_le_norm_sub_add_norm_sub
      (coordinateToEuclidean (Y₂ ((G₂ q₂p hq₂pIn).parameter b')))
      (coordinateToEuclidean (Y₁ q₁n))
      (coordinateToEuclidean (Y₁ q₁p))
    have htri2 := norm_sub_le_norm_sub_add_norm_sub
      (coordinateToEuclidean (Y₂ ((G₂ q₂p hq₂pIn).parameter b')))
      (coordinateToEuclidean (Y₁ q₁p))
      (coordinateToEuclidean (Y₂ q₂p))
    have hcl := hclosePrev; rw [norm_sub_rev] at hcl
    linarith
  have htilt := uniformTangentGraph_sheet_tilt G₁p G₂p embedded₁ embedded₂ regular₁ regular₂
    perpendicular₁ perpendicular₂ (unit₁ q₁p) (unit₂ q₂p) hB hdisj1
    (τ := r / 5) (by positivity) (by linarith) (by linarith) (by linarith) hclosePrev
  have hTle : ‖N₁ q₁p - ⟪N₁ q₁p, N₂ q₂p⟫ • N₂ q₂p‖ ≤ 1 / 6 := by
    by_contra hgt
    have h1 : 1 / 6 < ‖N₁ q₁p - ⟪N₁ q₁p, N₂ q₂p⟫ • N₂ q₂p‖ := lt_of_not_ge hgt
    have h2 := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < r / 5)
    nlinarith
  obtain ⟨σ, hσ, hσsq⟩ := unit_normal_sign_near (unit₁ q₁p) (unit₂ q₂p)
  have hnearPrev : ‖N₁ q₁p - σ • N₂ q₂p‖ ≤ 1 / 4 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hTle 2
    nlinarith [norm_nonneg (N₁ q₁p - σ • N₂ q₂p)]
  have hnearNext : ‖N₁ q₁n - σ • N₂ q₂p‖ ≤ 1 / 2 := by
    have htri := norm_sub_le_norm_sub_add_norm_sub (N₁ q₁n) (N₁ q₁p) (σ • N₂ q₂p)
    linarith
  exact ⟨b', hb'half, t', ht'ne, ht'le, hb'norm, hhit_b', σ, hσ, hnearNext⟩

private theorem cm2_lift_single_step_cont
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace ℂ M₁] [T2Space M₁]
    [TopologicalSpace M₂] [ChartedSpace ℂ M₂] [T2Space M₂]
    {Y₁ : M₁ → Fin 3 → ℝ} {Y₂ : M₂ → Fin 3 → ℝ}
    {N₁ : M₁ → SurfaceEuclideanSpace} {N₂ : M₂ → SurfaceEuclideanSpace}
    (embedded₁ : IsEmbedding Y₁) (embedded₂ : IsEmbedding Y₂)
    (regular₂ : ∀ q, RegularImmersionChart Y₂ (chartAt ℂ q))
    (continuousN₁ : Continuous N₁)
    (unit₁ : ∀ q, ‖N₁ q‖ = 1) (unit₂ : ∀ q, ‖N₂ q‖ = 1)
    (perpendicular₂ : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y₂ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N₂ q⟫ = 0)
    {B r step_e ρ_k : ℝ} (hB : 0 ≤ B) (hr : 0 < r) (hsmall : 200 * B * (5 * r) ≤ 1)
    (hstepR : step_e ≤ r / 80) (hρ0 : 0 ≤ ρ_k) (hρMax : 120 * (cm2HarnackStepFactor * ρ_k) ≤ r)
    {U : Set ℂ} (openU : IsOpen U)
    {q₁_next : ℂ → M₁} {L_prev L_next : ℂ → M₂}
    (hcontNext₁ : ContinuousOn q₁_next U) (hcontLprev : ContinuousOn L_prev U)
    (S₂ : Set M₂) (hLprevIn : ∀ w ∈ U, L_prev w ∈ S₂)
    (G₂ : ∀ q ∈ S₂, UniformTangentGraph Y₂ N₂ q B (5 * r))
    (hLnextSpec : ∀ w (hw : w ∈ U),
      ∃ b' ∈ ball (0 : normalReferencePlane (N₂ (L_prev w))) (r / 2),
      ∃ t' : ℝ, L_next w = (G₂ (L_prev w) (hLprevIn w hw)).parameter b' ∧
        t' ≠ 0 ∧ |t'| ≤ cm2HarnackStepFactor * ρ_k ∧
        ‖b'‖ ≤ step_e + ρ_k + cm2HarnackStepFactor * ρ_k ∧
        coordinateToEuclidean (Y₂ (L_next w)) =
          coordinateToEuclidean (Y₁ (q₁_next w)) + t' • N₁ (q₁_next w) ∧
        (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ‖N₁ (q₁_next w) - σ • N₂ (L_prev w)‖ ≤ 1 / 2)) :
    ContinuousOn L_next U := by
  classical
  set C_s := cm2HarnackStepFactor
  have hCs1 : 1 ≤ C_s := cm2HarnackStepFactor_ge_one
  have hρ_le_r120 : ρ_k ≤ r / 120 := by nlinarith
  intro w₀ hw₀
  have hcontAt : ContinuousAt L_next w₀ := by
    obtain ⟨b₀, hb₀half, t₀, hL₀, _, _, hb₀n, hhit₀, σ₀, hσ₀, hnear₀⟩ := hLnextSpec w₀ hw₀
    let G₂₀ := (G₂ (L_prev w₀) (hLprevIn w₀ hw₀)).restrict (show r / 2 ≤ 5 * r by linarith)
    let K₂₀ := normalReferencePlane (N₂ (L_prev w₀))
    have hopen12 : IsOpen (G₂₀.parameter '' ball (0 : K₂₀) (r / 12)) :=
      (G₂₀.restrict (show r / 12 ≤ r / 2 by linarith)).parameter_image_isOpen embedded₂ regular₂
        (unit₂ (L_prev w₀))
    have hprevAt : ContinuousAt L_prev w₀ := hcontLprev.continuousAt (openU.mem_nhds hw₀)
    have hnextAt : ContinuousAt q₁_next w₀ := hcontNext₁.continuousAt (openU.mem_nhds hw₀)
    have hnearSheet : ∀ᶠ w in 𝓝 w₀,
        w ∈ U ∧ L_prev w ∈ G₂₀.parameter '' ball (0 : K₂₀) (r / 12) ∧
        ‖coordinateToEuclidean (Y₂ (L_prev w)) - coordinateToEuclidean (Y₂ (L_prev w₀))‖ < r / 12 := by
      have h1 : ∀ᶠ w in 𝓝 w₀, L_prev w ∈ G₂₀.parameter '' ball (0 : K₂₀) (r / 12) :=
        hprevAt.eventually (hopen12.mem_nhds ⟨0, mem_ball_self (by positivity), G₂₀.center⟩)
      have h2 : ∀ᶠ w in 𝓝 w₀,
          ‖coordinateToEuclidean (Y₂ (L_prev w)) - coordinateToEuclidean (Y₂ (L_prev w₀))‖ < r / 12 := by
        have hc := (coordinateToEuclidean.continuous.comp embedded₂.continuous).continuousAt.comp hprevAt
        filter_upwards [hc.eventually (isOpen_ball.mem_nhds (mem_ball_self (by positivity : (0 : ℝ) < r / 12)))]
          with w hw
        rwa [dist_eq_norm] at hw
      filter_upwards [openU.mem_nhds hw₀, h1, h2] with w hw1 hw2 hw3
      exact ⟨hw1, hw2, hw3⟩
    have hparamNear : ∀ᶠ w in 𝓝 w₀,
        ∃ b ∈ closedBall (0 : K₂₀) (r / 4), ∃ t ∈ Icc (-(C_s * ρ_k)) (C_s * ρ_k),
          L_next w = G₂₀.parameter b ∧
          coordinateToEuclidean (Y₂ (G₂₀.parameter b)) =
            coordinateToEuclidean (Y₁ (q₁_next w)) + t • N₁ (q₁_next w) := by
      filter_upwards [hnearSheet] with w ⟨hw, ⟨a_m, ha_m, ham_eq⟩, hcl⟩
      obtain ⟨b', hb'half, t', hLw, _, ht'le, hb'n, hhitw, _⟩ := hLnextSpec w hw
      have hb'12 : b' ∈ ball (0 : normalReferencePlane (N₂ (L_prev w))) (r / 12) := by
        rw [mem_ball_zero_iff]; linarith
      let G₂w12 := (G₂ (L_prev w) (hLprevIn w hw)).restrict (show r / 12 ≤ 5 * r by linarith)
      have hmeet : ∃ a ∈ ball (0 : K₂₀) (r / 2),
          ∃ b ∈ ball (0 : normalReferencePlane (N₂ (L_prev w))) (r / 12),
            G₂₀.parameter a = G₂w12.parameter b :=
        ⟨a_m, ball_subset_ball (by linarith) ha_m, 0, mem_ball_self (by positivity),
          by rw [G₂w12.center]; exact ham_eq⟩
      have hsub := cm2_uniformTangentGraph_sheet_subset G₂₀ G₂w12
        embedded₂ regular₂ (unit₂ (L_prev w₀)) hcl.le (by linarith) hmeet
      obtain ⟨b_w, hb_w_half, hbw_eq⟩ := hsub b' hb'12
      have hLwEq : L_next w = G₂₀.parameter b_w := hLw.trans hbw_eq.symm
      have hbwNorm : ‖b_w‖ ≤ r / 4 := by
        have hp := G₂₀.projection b_w hb_w_half
        have h1 : ‖b_w‖ ≤ ‖coordinateToEuclidean (Y₂ (G₂₀.parameter b_w)) -
            coordinateToEuclidean (Y₂ (L_prev w₀))‖ := by
          simpa only [hp] using (normalReferencePlane (N₂ (L_prev w₀))).norm_orthogonalProjectionOnto_apply_le
            (coordinateToEuclidean (Y₂ (G₂₀.parameter b_w)) - coordinateToEuclidean (Y₂ (L_prev w₀)))
        have h2 : ‖coordinateToEuclidean (Y₂ (G₂₀.parameter b_w)) -
            coordinateToEuclidean (Y₂ (L_prev w))‖ ≤ 4 * ‖b'‖ := by
          rw [← hLwEq, hLw]
          have htr := (G₂ (L_prev w) (hLprevIn w hw)).travel b' (ball_subset_ball (by linarith) hb'half)
          rwa [dist_eq_norm] at htr
        have htri := norm_sub_le_norm_sub_add_norm_sub
          (coordinateToEuclidean (Y₂ (G₂₀.parameter b_w)))
          (coordinateToEuclidean (Y₂ (L_prev w)))
          (coordinateToEuclidean (Y₂ (L_prev w₀)))
        linarith
      refine ⟨b_w, mem_closedBall_zero_iff.mpr hbwNorm, t', abs_le.mp ht'le, hLwEq, ?_⟩
      rw [← hLwEq]; exact hhitw
    rw [ContinuousAt, tendsto_iff_seq_tendsto]
    intro u hu
    have hcomp : IsCompact (closedBall (0 : K₂₀) (r / 4) ×ˢ Icc (-(C_s * ρ_k)) (C_s * ρ_k)) :=
      (isCompact_closedBall (0 : K₂₀) (r / 4)).prod isCompact_Icc
    by_contra hnotTend
    rw [tendsto_atTop_nhds] at hnotTend
    push Not at hnotTend
    obtain ⟨V, hVmem, hVopen, hmissed⟩ := hnotTend
    have hev := hu.eventually hparamNear
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N₀, hN₀⟩ := hev
    have hexist : ∀ k : ℕ, ∃ m ≥ k, L_next (u m) ∉ V := fun k => hmissed k
    let φ : ℕ → ℕ := Nat.rec (hexist N₀).choose fun _ prev => (hexist (prev + 1)).choose
    have hφStrict : StrictMono φ := strictMono_nat_of_lt_succ fun n => by
      have h := (hexist (φ n + 1)).choose_spec.1
      change φ n < (hexist (φ n + 1)).choose
      omega
    have hφGe : ∀ n, N₀ ≤ φ n := fun n => by
      induction n with
      | zero => exact (hexist N₀).choose_spec.1
      | succ k ih => exact ih.trans (le_of_lt (hφStrict (Nat.lt_succ_self k)))
    have hφMiss : ∀ n, L_next (u (φ n)) ∉ V := fun n => by
      cases n with
      | zero => exact (hexist N₀).choose_spec.2
      | succ k => exact (hexist (φ k + 1)).choose_spec.2
    let bseq : ℕ → K₂₀ := fun n => (hN₀ (φ n) (hφGe n)).choose
    let tseq : ℕ → ℝ := fun n => (hN₀ (φ n) (hφGe n)).choose_spec.2.choose
    have hmemPair : ∀ n, (bseq n, tseq n) ∈
        closedBall (0 : K₂₀) (r / 4) ×ˢ Icc (-(C_s * ρ_k)) (C_s * ρ_k) := fun n =>
      ⟨(hN₀ (φ n) (hφGe n)).choose_spec.1, (hN₀ (φ n) (hφGe n)).choose_spec.2.choose_spec.1⟩
    obtain ⟨⟨b_lim, t_lim⟩, hlimMem, ψ, hψStrict, hψTend⟩ := hcomp.tendsto_subseq hmemPair
    have hbTend : Tendsto (bseq ∘ ψ) atTop (𝓝 b_lim) := (continuous_fst.tendsto _).comp hψTend
    have htTend : Tendsto (tseq ∘ ψ) atTop (𝓝 t_lim) := (continuous_snd.tendsto _).comp hψTend
    have huSub : Tendsto (fun n => u (φ (ψ n))) atTop (𝓝 w₀) :=
      hu.comp (hφStrict.comp hψStrict).tendsto_atTop
    have hbLimHalf : b_lim ∈ ball (0 : K₂₀) (r / 2) := by
      rw [mem_ball_zero_iff]
      have hle := mem_closedBall_zero_iff.mp hlimMem.1
      linarith
    have hLHS : Tendsto (fun n => coordinateToEuclidean (Y₂ (G₂₀.parameter (bseq (ψ n)))))
        atTop (𝓝 (coordinateToEuclidean (Y₂ (G₂₀.parameter b_lim)))) := by
      have hc : ContinuousAt (fun b => coordinateToEuclidean (Y₂ (G₂₀.parameter b))) b_lim :=
        (coordinateToEuclidean.continuous.comp embedded₂.continuous).continuousAt.comp
          ((G₂₀.continuous b_lim hbLimHalf).continuousAt (isOpen_ball.mem_nhds hbLimHalf))
      exact hc.tendsto.comp hbTend
    have hRHS : Tendsto (fun n => coordinateToEuclidean (Y₁ (q₁_next (u (φ (ψ n))))) +
          tseq (ψ n) • N₁ (q₁_next (u (φ (ψ n))))) atTop
        (𝓝 (coordinateToEuclidean (Y₁ (q₁_next w₀)) + t_lim • N₁ (q₁_next w₀))) := by
      have hY1 : Tendsto (fun n => coordinateToEuclidean (Y₁ (q₁_next (u (φ (ψ n)))))) atTop
          (𝓝 (coordinateToEuclidean (Y₁ (q₁_next w₀)))) :=
        ((coordinateToEuclidean.continuous.comp embedded₁.continuous).continuousAt.comp hnextAt).tendsto.comp huSub
      have hN1 : Tendsto (fun n => N₁ (q₁_next (u (φ (ψ n))))) atTop (𝓝 (N₁ (q₁_next w₀))) :=
        (continuousN₁.continuousAt.comp hnextAt).tendsto.comp huSub
      exact hY1.add (htTend.smul hN1)
    have hEqSeq : ∀ n, coordinateToEuclidean (Y₂ (G₂₀.parameter (bseq (ψ n)))) =
        coordinateToEuclidean (Y₁ (q₁_next (u (φ (ψ n))))) +
          tseq (ψ n) • N₁ (q₁_next (u (φ (ψ n)))) := fun n =>
      (hN₀ (φ (ψ n)) (hφGe (ψ n))).choose_spec.2.choose_spec.2.2
    have hlimHit : coordinateToEuclidean (Y₂ (G₂₀.parameter b_lim)) =
        coordinateToEuclidean (Y₁ (q₁_next w₀)) + t_lim • N₁ (q₁_next w₀) :=
      tendsto_nhds_unique (hLHS.congr hEqSeq) hRHS
    have hhit₀' : coordinateToEuclidean (Y₂ (G₂₀.parameter b₀)) =
        coordinateToEuclidean (Y₁ (q₁_next w₀)) + t₀ • N₁ (q₁_next w₀) := by
      change coordinateToEuclidean (Y₂ ((G₂ (L_prev w₀) (hLprevIn w₀ hw₀)).parameter b₀)) = _
      rw [← hL₀]; exact hhit₀
    have hbEq : b_lim = b₀ :=
      (cm2_uniformTangentGraph_normal_line_unique G₂₀ embedded₂ regular₂ perpendicular₂
        (unit₂ (L_prev w₀)) hB (by linarith) (unit₁ (q₁_next w₀)) hσ₀ hnear₀
        hbLimHalf hb₀half hlimHit hhit₀').2
    have hLsubTend : Tendsto (fun n => L_next (u (φ (ψ n)))) atTop (𝓝 (L_next w₀)) := by
      have heqN : ∀ n, L_next (u (φ (ψ n))) = G₂₀.parameter (bseq (ψ n)) := fun n =>
        (hN₀ (φ (ψ n)) (hφGe (ψ n))).choose_spec.2.choose_spec.2.1
      have hcG : ContinuousAt G₂₀.parameter b_lim :=
        (G₂₀.continuous b_lim hbLimHalf).continuousAt (isOpen_ball.mem_nhds hbLimHalf)
      have ht : Tendsto (fun n => G₂₀.parameter (bseq (ψ n))) atTop (𝓝 (G₂₀.parameter b_lim)) :=
        hcG.tendsto.comp hbTend
      rw [hbEq] at ht
      have heq0 : G₂₀.parameter b₀ = L_next w₀ := hL₀.symm
      rw [heq0] at ht
      exact ht.congr fun n => (heqN n).symm
    obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (hLsubTend.eventually (hVopen.mem_nhds hVmem))
    exact hφMiss (ψ m) (hm m le_rfl)
  exact hcontAt.continuousWithinAt

/-- **Single-step continuous Harnack sheet lift**: advances a continuous matched sheet `L_prev`
on an open set `U ⊆ ℂ` from `q₁_prev` to `q₁_next` across an intrinsic step `< r / 80` (with
Euclidean displacement `≤ step_e ≤ r / 80`), producing a continuous `L_next : ℂ → M₂` on `U`
satisfying `‖Y₂ (L_next w) - Y₁ (q₁_next w)‖ ≤ cm2HarnackStepFactor * ρ_k`, disjoint
`(5 * r, r)`-sheets, and tight intrinsic travel
`dist_{g₂}(L_prev w, L_next w) ≤ (11 / 10) * (step_e + ρ_k + cm2HarnackStepFactor * ρ_k)`. -/
theorem cm2_lift_single_step
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace ℂ M₁] [IsManifold 𝓘(ℝ,ℂ) ∞ M₁] [T2Space M₁]
    [TopologicalSpace M₂] [ChartedSpace ℂ M₂] [IsManifold 𝓘(ℝ,ℂ) ∞ M₂] [T2Space M₂]
    (g₁ : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M₁) (g₂ : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M₂)
    {Y₁ : M₁ → Fin 3 → ℝ} {Y₂ : M₂ → Fin 3 → ℝ}
    {N₁ : M₁ → SurfaceEuclideanSpace} {N₂ : M₂ → SurfaceEuclideanSpace}
    (embedded₁ : IsEmbedding Y₁) (embedded₂ : IsEmbedding Y₂)
    (smoothY₁ : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y₁)
    (smoothY₂ : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y₂)
    (isometric₁ : ∀ (q : M₁) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y₁) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y₁) q w⟫ =
        g₁.inner q v w)
    (isometric₂ : ∀ (q : M₂) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y₂) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y₂) q w⟫ =
        g₂.inner q v w)
    (regular₁ : ∀ q, RegularImmersionChart Y₁ (chartAt ℂ q))
    (regular₂ : ∀ q, RegularImmersionChart Y₂ (chartAt ℂ q))
    (minimal₁ : ∀ q, coordinateMeanCurvature (Y₁ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (minimal₂ : ∀ q, coordinateMeanCurvature (Y₂ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (continuousN₁ : Continuous N₁)
    (unit₁ : ∀ q, ‖N₁ q‖ = 1) (unit₂ : ∀ q, ‖N₂ q‖ = 1)
    (perpendicular₁ : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y₁ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N₁ q⟫ = 0)
    (perpendicular₂ : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y₂ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N₂ q⟫ = 0)
    {B r step_e ρ_k : ℝ} (hB : 0 ≤ B) (hr : 0 < r) (hsmall : 200 * B * (5 * r) ≤ 1)
    (_hstep0 : 0 ≤ step_e) (hstepR : step_e ≤ r / 80)
    (hρ0 : 0 ≤ ρ_k) (hρMax : 120 * (cm2HarnackStepFactor * ρ_k) ≤ r)
    {U : Set ℂ} (openU : IsOpen U)
    {q₁_prev q₁_next : ℂ → M₁} {L_prev : ℂ → M₂}
    (hcontNext₁ : ContinuousOn q₁_next U) (hcontLprev : ContinuousOn L_prev U)
    (hdistStep : ∀ w ∈ U, riemannianEDistOf g₁ (q₁_prev w) (q₁_next w) < ENNReal.ofReal (r / 80))
    (hXstep : ∀ w ∈ U, ‖coordinateToEuclidean (Y₁ (q₁_next w)) -
      coordinateToEuclidean (Y₁ (q₁_prev w))‖ ≤ step_e)
    (hclosePrev : ∀ w ∈ U, ‖coordinateToEuclidean (Y₂ (L_prev w)) -
      coordinateToEuclidean (Y₁ (q₁_prev w))‖ ≤ ρ_k)
    (S₁ : Set M₁) (S₂ : Set M₂)
    (hq₁PrevIn : ∀ w ∈ U, q₁_prev w ∈ S₁) (hq₁NextIn : ∀ w ∈ U, q₁_next w ∈ S₁)
    (hLprevIn : ∀ w ∈ U, L_prev w ∈ S₂)
    (G₁ : ∀ q ∈ S₁, UniformTangentGraph Y₁ N₁ q B (5 * r))
    (G₂ : ∀ q ∈ S₂, UniformTangentGraph Y₂ N₂ q B (5 * r))
    (hS₂ball : ∀ w (hw : w ∈ U), ∀ b ∈ ball (0 : normalReferencePlane (N₂ (L_prev w))) (r / 2),
      (G₂ (L_prev w) (hLprevIn w hw)).parameter b ∈ S₂)
    (hdisjOfNotOn : ∀ q₁ (hq₁ : q₁ ∈ S₁), ∀ q₂ (hq₂ : q₂ ∈ S₂),
      ‖coordinateToEuclidean (Y₂ q₂) - coordinateToEuclidean (Y₁ q₁)‖ ≤ r / 2 →
      (∀ a ∈ ball (0 : normalReferencePlane (N₁ q₁)) (5 * r), Y₁ ((G₁ q₁ hq₁).parameter a) ≠ Y₂ q₂) →
      ∀ a ∈ ball (0 : normalReferencePlane (N₁ q₁)) (5 * r),
      ∀ b ∈ ball (0 : normalReferencePlane (N₂ q₂)) r,
        Y₁ ((G₁ q₁ hq₁).parameter a) ≠ Y₂ ((G₂ q₂ hq₂).parameter b))
    (hdisjPrev : ∀ w (hw : w ∈ U),
      ∀ a ∈ ball (0 : normalReferencePlane (N₁ (q₁_prev w))) (5 * r),
      ∀ b ∈ ball (0 : normalReferencePlane (N₂ (L_prev w))) r,
        Y₁ ((G₁ (q₁_prev w) (hq₁PrevIn w hw)).parameter a) ≠
          Y₂ ((G₂ (L_prev w) (hLprevIn w hw)).parameter b)) :
    ∃ L_next : ℂ → M₂,
      ContinuousOn L_next U ∧
      (∀ w ∈ U, L_next w ∈ S₂) ∧
      (∀ w ∈ U, riemannianEDistOf g₂ (L_prev w) (L_next w) ≤
        ENNReal.ofReal ((11 / 10) * (step_e + ρ_k + cm2HarnackStepFactor * ρ_k))) ∧
      (∀ w ∈ U, ‖coordinateToEuclidean (Y₂ (L_next w)) -
        coordinateToEuclidean (Y₁ (q₁_next w))‖ ≤ cm2HarnackStepFactor * ρ_k) ∧
      (∀ w (hw : w ∈ U), ∀ (hq : L_next w ∈ S₂),
        ∀ a ∈ ball (0 : normalReferencePlane (N₁ (q₁_next w))) (5 * r),
        ∀ b ∈ ball (0 : normalReferencePlane (N₂ (L_next w))) r,
          Y₁ ((G₁ (q₁_next w) (hq₁NextIn w hw)).parameter a) ≠ Y₂ ((G₂ (L_next w) hq).parameter b)) := by
  classical
  have hpoint : ∀ w (hw : w ∈ U),
      ∃ b' ∈ ball (0 : normalReferencePlane (N₂ (L_prev w))) (r / 2),
      ∃ t' : ℝ, t' ≠ 0 ∧ |t'| ≤ cm2HarnackStepFactor * ρ_k ∧
        ‖b'‖ ≤ step_e + ρ_k + cm2HarnackStepFactor * ρ_k ∧
        coordinateToEuclidean (Y₂ ((G₂ (L_prev w) (hLprevIn w hw)).parameter b')) =
          coordinateToEuclidean (Y₁ (q₁_next w)) + t' • N₁ (q₁_next w) ∧
        (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ‖N₁ (q₁_next w) - σ • N₂ (L_prev w)‖ ≤ 1 / 2) :=
    fun w hw => cm2_lift_single_step_point g₁ embedded₁ embedded₂ smoothY₁ isometric₁
      regular₁ regular₂ minimal₁ minimal₂ unit₁ unit₂ perpendicular₁ perpendicular₂
      hB hr hsmall hstepR hρ0 hρMax (hdistStep w hw) (hXstep w hw) (hclosePrev w hw)
      S₁ S₂ (hq₁PrevIn w hw) (hq₁NextIn w hw) (hLprevIn w hw) G₁ G₂ (hS₂ball w hw)
      hdisjOfNotOn (hdisjPrev w hw)
  let L_next : ℂ → M₂ := fun w =>
    if hw : w ∈ U then (G₂ (L_prev w) (hLprevIn w hw)).parameter (hpoint w hw).choose else L_prev w
  have hLnextSpec : ∀ w (hw : w ∈ U),
      ∃ b' ∈ ball (0 : normalReferencePlane (N₂ (L_prev w))) (r / 2),
      ∃ t' : ℝ, L_next w = (G₂ (L_prev w) (hLprevIn w hw)).parameter b' ∧
        t' ≠ 0 ∧ |t'| ≤ cm2HarnackStepFactor * ρ_k ∧
        ‖b'‖ ≤ step_e + ρ_k + cm2HarnackStepFactor * ρ_k ∧
        coordinateToEuclidean (Y₂ (L_next w)) =
          coordinateToEuclidean (Y₁ (q₁_next w)) + t' • N₁ (q₁_next w) ∧
        (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ‖N₁ (q₁_next w) - σ • N₂ (L_prev w)‖ ≤ 1 / 2) := by
    intro w hw
    obtain ⟨hb', t', ht'ne, ht'le, hb'n, hhit, hσ⟩ := (hpoint w hw).choose_spec
    refine ⟨(hpoint w hw).choose, hb', t', ?_, ht'ne, ht'le, hb'n, ?_, hσ⟩
    · simp only [L_next, hw, ↓reduceDIte]
    · simp only [L_next, hw, ↓reduceDIte]; exact hhit
  have hLnextIn : ∀ w ∈ U, L_next w ∈ S₂ := fun w hw => by
    obtain ⟨b', hb', _, hEq, _⟩ := hLnextSpec w hw
    rw [hEq]; exact hS₂ball w hw b' hb'
  have hLnextDist : ∀ w ∈ U, riemannianEDistOf g₂ (L_prev w) (L_next w) ≤
      ENNReal.ofReal ((11 / 10) * (step_e + ρ_k + cm2HarnackStepFactor * ρ_k)) := fun w hw => by
    obtain ⟨b', hb', _, hEq, _, _, hb'n, _⟩ := hLnextSpec w hw
    rw [hEq]
    have htight := cm2_uniformTangentGraph_riemannianEDist_tight g₂ embedded₂ smoothY₂ isometric₂
      regular₂ perpendicular₂ (G₂ (L_prev w) (hLprevIn w hw)) (unit₂ (L_prev w)) hB hsmall
      (ball_subset_ball (by linarith) hb')
    exact htight.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hLnextClose : ∀ w ∈ U, ‖coordinateToEuclidean (Y₂ (L_next w)) -
      coordinateToEuclidean (Y₁ (q₁_next w))‖ ≤ cm2HarnackStepFactor * ρ_k := fun w hw => by
    obtain ⟨_, _, t', _, _, ht'le, _, hhit, _⟩ := hLnextSpec w hw
    rw [hhit, add_sub_cancel_left, norm_smul, unit₁ (q₁_next w), mul_one, Real.norm_eq_abs]
    exact ht'le
  have hLnextDisj : ∀ w (hw : w ∈ U), ∀ (hq : L_next w ∈ S₂),
      ∀ a ∈ ball (0 : normalReferencePlane (N₁ (q₁_next w))) (5 * r),
      ∀ b ∈ ball (0 : normalReferencePlane (N₂ (L_next w))) r,
        Y₁ ((G₁ (q₁_next w) (hq₁NextIn w hw)).parameter a) ≠ Y₂ ((G₂ (L_next w) hq).parameter b) := by
    intro w hw hq
    obtain ⟨_, _, t', _, ht'ne, _, _, hhit, _⟩ := hLnextSpec w hw
    apply hdisjOfNotOn (q₁_next w) (hq₁NextIn w hw) (L_next w) hq
      ((hLnextClose w hw).trans (by linarith))
    intro a ha heq
    have hhit' : coordinateToEuclidean (Y₁ ((G₁ (q₁_next w) (hq₁NextIn w hw)).parameter a)) =
        coordinateToEuclidean (Y₁ (q₁_next w)) + t' • N₁ (q₁_next w) := by
      rw [heq]; exact hhit
    have hnot := normal_hit_not_on_sheet (G₁ (q₁_next w) (hq₁NextIn w hw)) (unit₁ (q₁_next w))
      ht'ne hhit'
    exact hnot ⟨a, ha, rfl⟩
  have hLnextCont : ContinuousOn L_next U :=
    cm2_lift_single_step_cont embedded₁ embedded₂ regular₂ continuousN₁ unit₁ unit₂ perpendicular₂
      hB hr hsmall hstepR hρ0 hρMax openU hcontNext₁ hcontLprev S₂ hLprevIn G₂ hLnextSpec
  exact ⟨L_next, hLnextCont, hLnextIn, hLnextDist, hLnextClose, hLnextDisj⟩

end CM2Cor213LiftStep
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm2HarnackStepFactor_ge_one
#print axioms TwoAxisHelicoid.cm2_lift_single_step
