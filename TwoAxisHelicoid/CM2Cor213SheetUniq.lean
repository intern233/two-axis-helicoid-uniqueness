import TwoAxisHelicoid.SheetDichotomy
import TwoAxisHelicoid.SurfaceSheetSeparation

/-!
# CM II Corollary 2.13 & Theorem 0.4: clopen sheet inclusion and normal-line uniqueness

Lightweight standalone sheet lemmas imported by both `CM2Cor213SheetPropagation` and
`CM2Cor213LocalSheets`:

* `cm2_uniformTangentGraph_sheet_subset`: if `G₁` (radius `R₁`) and `G₂` (radius `r₂`) meet with
  `4 * r₂ + ‖Y p₂ - Y p₁‖ < R₁`, then the entire `r₂`-sheet of `G₂` lies in the `R₁`-sheet of `G₁`.
* `cm2_uniformTangentGraph_normal_line_unique`: a line in a unit direction `n` within `1 / 2` of
  `± N₂ p₂` meets a curvature-scale sheet `G₂` (`200 * B * r ≤ 1`) in at most one point.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
section CM2Cor213SheetUniq

open Set Function Metric Filter Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- **Clopen sheet inclusion**: if two sheets `G₁` (radius `R₁`) and `G₂` (radius `r₂`) of the
same embedded surface meet and `4 * r₂ + ‖Y p₂ - Y p₁‖ < R₁`, then the entire `r₂`-sheet of `G₂`
is contained in the `R₁`-sheet of `G₁`. -/
theorem cm2_uniformTangentGraph_sheet_subset
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    {N : M → SurfaceEuclideanSpace} {p₁ p₂ : M} {B R₁ r₂ ρ : ℝ}
    (G₁ : UniformTangentGraph Y N p₁ B R₁) (G₂ : UniformTangentGraph Y N p₂ B r₂)
    (embedded : IsEmbedding Y) (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (unit₁ : ‖N p₁‖ = 1)
    (close : ‖coordinateToEuclidean (Y p₂) - coordinateToEuclidean (Y p₁)‖ ≤ ρ)
    (fits : 4 * r₂ + ρ < R₁)
    (meet : ∃ a ∈ ball (0 : normalReferencePlane (N p₁)) R₁,
      ∃ b ∈ ball (0 : normalReferencePlane (N p₂)) r₂, G₁.parameter a = G₂.parameter b) :
    ∀ b ∈ ball (0 : normalReferencePlane (N p₂)) r₂,
      G₂.parameter b ∈ G₁.parameter '' ball (0 : normalReferencePlane (N p₁)) R₁ := by
  obtain ⟨a₀, ha₀, b₀, hb₀, h₀⟩ := meet
  let K₁ := normalReferencePlane (N p₁)
  let K₂ := normalReferencePlane (N p₂)
  let P₁ := K₁.orthogonalProjectionOnto
  let W := G₁.parameter '' ball (0 : K₁) R₁
  have Wopen : IsOpen W := G₁.parameter_image_isOpen embedded regular unit₁
  have Yc : Continuous Y := embedded.continuous
  let α : K₂ → K₁ := fun b =>
    P₁ (coordinateToEuclidean (Y (G₂.parameter b)) - coordinateToEuclidean (Y p₁))
  have αcont : ContinuousOn α (ball (0 : K₂) r₂) :=
    P₁.continuous.comp_continuousOn
      ((coordinateToEuclidean.continuous.comp_continuousOn
        (Yc.comp_continuousOn G₂.continuous)).sub continuousOn_const)
  have αball : ∀ b ∈ ball (0 : K₂) r₂, α b ∈ ball (0 : K₁) R₁ := by
    intro b hb
    rw [mem_ball_zero_iff]
    have t := G₂.travel b hb
    rw [dist_eq_norm] at t
    have hb' : ‖b‖ < r₂ := mem_ball_zero_iff.mp hb
    calc ‖α b‖ ≤ ‖coordinateToEuclidean (Y (G₂.parameter b)) - coordinateToEuclidean (Y p₁)‖ :=
          K₁.norm_orthogonalProjectionOnto_apply_le _
      _ ≤ ‖coordinateToEuclidean (Y (G₂.parameter b)) - coordinateToEuclidean (Y p₂)‖ +
          ‖coordinateToEuclidean (Y p₂) - coordinateToEuclidean (Y p₁)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < R₁ := by linarith
  let Fz : K₂ → SurfaceEuclideanSpace := fun b =>
    coordinateToEuclidean (Y (G₁.parameter (α b))) - coordinateToEuclidean (Y (G₂.parameter b))
  have Fzcont : ContinuousOn Fz (ball (0 : K₂) r₂) :=
    (coordinateToEuclidean.continuous.comp_continuousOn
      (Yc.comp_continuousOn (G₁.continuous.comp αcont (fun b hb => αball b hb)))).sub
      (coordinateToEuclidean.continuous.comp_continuousOn (Yc.comp_continuousOn G₂.continuous))
  have memW : ∀ b ∈ ball (0 : K₂) r₂, G₂.parameter b ∈ W ↔ Fz b = 0 := by
    intro b hb
    constructor
    · rintro ⟨a, ha, hab⟩
      have hα : α b = a := by
        show P₁ (coordinateToEuclidean (Y (G₂.parameter b)) - coordinateToEuclidean (Y p₁)) = a
        rw [← hab]
        exact G₁.projection a ha
      show coordinateToEuclidean (Y (G₁.parameter (α b))) -
        coordinateToEuclidean (Y (G₂.parameter b)) = 0
      rw [hα, hab, sub_self]
    · intro h
      have h' : coordinateToEuclidean (Y (G₁.parameter (α b))) =
          coordinateToEuclidean (Y (G₂.parameter b)) := sub_eq_zero.mp h
      have hY : Y (G₁.parameter (α b)) = Y (G₂.parameter b) := by
        have := congrArg surfaceCartesianEquiv h'
        rwa [surfaceCartesian_toEuclidean, surfaceCartesian_toEuclidean] at this
      exact ⟨α b, αball b hb, embedded.injective hY⟩
  let u := ball (0 : K₂) r₂ ∩ G₂.parameter ⁻¹' W
  have uopen : IsOpen u := G₂.continuous.isOpen_inter_preimage isOpen_ball Wopen
  have hu : (ball (0 : K₂) r₂ ∩ u).Nonempty := ⟨b₀, hb₀, hb₀, ⟨a₀, ha₀, h₀⟩⟩
  have closed : closure u ∩ ball (0 : K₂) r₂ ⊆ u := by
    rintro b ⟨hcl, hb⟩
    have hcont : ContinuousAt Fz b := (Fzcont b hb).continuousAt (isOpen_ball.mem_nhds hb)
    have himg : Fz b ∈ closure (Fz '' u) := hcont.continuousWithinAt.mem_closure_image hcl
    have hsub : Fz '' u ⊆ {0} := by
      rintro _ ⟨b', hb', rfl⟩
      exact (memW b' hb'.1).mp hb'.2
    have h0 : Fz b ∈ ({0} : Set SurfaceEuclideanSpace) := by
      have := closure_mono hsub himg
      rwa [closure_singleton] at this
    exact ⟨hb, (memW b hb).mpr h0⟩
  have all := (convex_ball (0 : K₂) r₂).isPreconnected.subset_of_closure_inter_subset uopen hu closed
  intro b hb
  exact (all hb).2

/-- **Unique normal-line intersection on a curvature-scale sheet**: a line in a unit direction `n`
within `1/2` of `± N₂ p₂` meets a curvature-scale sheet `G₂` (`200 * B * r ≤ 1`) at most once. -/
theorem cm2_uniformTangentGraph_normal_line_unique
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace ℂ M₂] {Y₂ : M₂ → Fin 3 → ℝ}
    {N₂ : M₂ → SurfaceEuclideanSpace} {p₂ : M₂} {B r : ℝ}
    (G₂ : UniformTangentGraph Y₂ N₂ p₂ B r)
    (embedded₂ : IsEmbedding Y₂) (regular₂ : ∀ q, RegularImmersionChart Y₂ (chartAt ℂ q))
    (perpendicular₂ : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y₂ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N₂ q⟫ = 0)
    (unit₂ : ‖N₂ p₂‖ = 1) (Bp : 0 ≤ B) (small : 200 * B * r ≤ 1)
    {n x₀ : SurfaceEuclideanSpace} (unitN : ‖n‖ = 1)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (near : ‖n - σ • N₂ p₂‖ ≤ 1 / 2)
    {b₁ b₂ : normalReferencePlane (N₂ p₂)}
    (hb₁ : b₁ ∈ ball (0 : normalReferencePlane (N₂ p₂)) r)
    (hb₂ : b₂ ∈ ball (0 : normalReferencePlane (N₂ p₂)) r)
    {t₁ t₂ : ℝ}
    (h₁ : coordinateToEuclidean (Y₂ (G₂.parameter b₁)) = x₀ + t₁ • n)
    (h₂ : coordinateToEuclidean (Y₂ (G₂.parameter b₂)) = x₀ + t₂ • n) :
    t₁ = t₂ ∧ b₁ = b₂ := by
  let K₂ := normalReferencePlane (N₂ p₂)
  let h : K₂ → ℝ := fun b =>
    ⟪N₂ p₂, coordinateToEuclidean (Y₂ (G₂.parameter b)) - coordinateToEuclidean (Y₂ p₂)⟫
  let seg : ℝ → K₂ := fun s => b₁ + s • (b₂ - b₁)
  have hsegBall : ∀ s ∈ Icc (0 : ℝ) 1, seg s ∈ ball (0 : K₂) r := by
    intro s hs
    have hconv : seg s = (1 - s) • b₁ + s • b₂ := by simp only [seg]; module
    rw [hconv]
    exact (convex_ball (0 : K₂) r) hb₁ hb₂ (by linarith [hs.2]) hs.1 (by ring)
  have hsegDeriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (h ∘ seg)
        ⟪fderiv ℝ ((coordinateToEuclidean ∘ Y₂) ∘ G₂.parameter) (seg s) (b₂ - b₁), N₂ p₂⟫ s := by
    intro s hs
    have hX := (G₂.smooth (seg s) (hsegBall s hs)).differentiableAt (by simp)
    have hline : HasDerivAt seg (b₂ - b₁) s := by
      have hf : HasFDerivAt seg ((ContinuousLinearMap.id ℝ ℝ).smulRight (b₂ - b₁)) s :=
        (((ContinuousLinearMap.id ℝ ℝ).smulRight (b₂ - b₁)).hasFDerivAt).const_add b₁
      simpa only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]
        using hf.hasDerivAt
    have hcomp := hX.hasFDerivAt.comp_hasDerivAt s hline
    have hsub := hcomp.sub_const (coordinateToEuclidean (Y₂ p₂))
    have hinner := (innerSL ℝ (N₂ p₂)).hasFDerivAt.comp_hasDerivAt s hsub
    exact hinner.congr_deriv ((innerSL_apply_apply (𝕜 := ℝ) (N₂ p₂) _).trans (real_inner_comm _ (N₂ p₂)))
  have hslope : ∀ s ∈ Icc (0 : ℝ) 1,
      |⟪fderiv ℝ ((coordinateToEuclidean ∘ Y₂) ∘ G₂.parameter) (seg s) (b₂ - b₁), N₂ p₂⟫| ≤
        (8 * B * r) * ‖b₂ - b₁‖ := by
    intro s hs
    have hb := hsegBall s hs
    let q := G₂.parameter (seg s)
    have hperp : ⟪fderiv ℝ ((coordinateToEuclidean ∘ Y₂) ∘ G₂.parameter) (seg s) (b₂ - b₁),
        N₂ q⟫ = 0 := by
      let e := chartAt ℂ q
      have hsrc : q ∈ e.source := mem_chart_source ℂ q
      have hYsm : ContDiffAt ℝ ∞ (Y₂ ∘ G₂.parameter) (seg s) := by
        have heq : Y₂ ∘ G₂.parameter = surfaceCartesianEquiv ∘ ((coordinateToEuclidean ∘ Y₂) ∘ G₂.parameter) := by
          funext a; exact (surfaceCartesian_toEuclidean _).symm
        rw [heq]
        exact surfaceCartesianEquiv.contDiff.contDiffAt.comp _ (G₂.smooth (seg s) hb)
      have hψ := embedded_surface_parameter_chart_smooth embedded₂ (regular₂ q) hsrc hYsm
      have hcont : ContinuousAt G₂.parameter (seg s) :=
        (G₂.continuous (seg s) hb).continuousAt (isOpen_ball.mem_nhds hb)
      have hfac : ((coordinateToEuclidean ∘ Y₂) ∘ G₂.parameter) =ᶠ[𝓝 (seg s)]
          (coordinateToEuclidean ∘ (Y₂ ∘ e.symm)) ∘ (e ∘ G₂.parameter) := by
        filter_upwards [hcont.eventually (e.open_source.mem_nhds hsrc)] with a ha
        show coordinateToEuclidean (Y₂ (G₂.parameter a)) = coordinateToEuclidean (Y₂ (e.symm (e (G₂.parameter a))))
        rw [e.left_inv ha]
      have hdZ := coordinateToEuclidean.hasFDerivAt.comp (e q)
        (((regular₂ q (e q) (e.map_source hsrc)).1).differentiableAt (by simp)).hasFDerivAt
      have hdψ := (hψ.differentiableAt (by simp)).hasFDerivAt
      have hd := (hdZ.comp (seg s) hdψ).congr_of_eventuallyEq hfac
      rw [hd.fderiv]
      exact perpendicular₂ q (fderiv ℝ (e ∘ G₂.parameter) (seg s) (b₂ - b₁))
    have hrew : ⟪fderiv ℝ ((coordinateToEuclidean ∘ Y₂) ∘ G₂.parameter) (seg s) (b₂ - b₁), N₂ p₂⟫ =
        ⟪fderiv ℝ ((coordinateToEuclidean ∘ Y₂) ∘ G₂.parameter) (seg s) (b₂ - b₁), N₂ p₂ - N₂ q⟫ := by
      rw [inner_sub_right, hperp, sub_zero]
    rw [hrew]
    have hcs := abs_real_inner_le_norm
      (fderiv ℝ ((coordinateToEuclidean ∘ Y₂) ∘ G₂.parameter) (seg s) (b₂ - b₁)) (N₂ p₂ - N₂ q)
    have hsp := G₂.speed (seg s) hb (b₂ - b₁)
    have hnm : ‖N₂ p₂ - N₂ q‖ ≤ 4 * B * r := by
      rw [norm_sub_rev]
      have h1 := G₂.normal_change (seg s) hb
      have h2 : ‖seg s‖ ≤ r := (mem_ball_zero_iff.mp hb).le
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    calc |⟪fderiv ℝ ((coordinateToEuclidean ∘ Y₂) ∘ G₂.parameter) (seg s) (b₂ - b₁), N₂ p₂ - N₂ q⟫|
        ≤ ‖fderiv ℝ ((coordinateToEuclidean ∘ Y₂) ∘ G₂.parameter) (seg s) (b₂ - b₁)‖ * ‖N₂ p₂ - N₂ q‖ := hcs
      _ ≤ (2 * ‖b₂ - b₁‖) * (4 * B * r) := mul_le_mul hsp hnm (norm_nonneg _) (by positivity)
      _ = (8 * B * r) * ‖b₂ - b₁‖ := by ring
  have hheightDiff : |h b₂ - h b₁| ≤ (8 * B * r) * ‖b₂ - b₁‖ := by
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs => (hsegDeriv s hs).hasDerivWithinAt)
      (C := (8 * B * r) * ‖b₂ - b₁‖)
      (fun s hs => by simpa only [Real.norm_eq_abs] using hslope s ⟨hs.1, hs.2.le⟩)
      1 (right_mem_Icc.mpr zero_le_one)
    simpa only [Function.comp_apply, seg, one_smul, add_sub_cancel, zero_smul, add_zero, sub_zero,
      mul_one, Real.norm_eq_abs] using hmv
  have hdiffX : coordinateToEuclidean (Y₂ (G₂.parameter b₂)) -
      coordinateToEuclidean (Y₂ (G₂.parameter b₁)) = (t₂ - t₁) • n := by
    rw [h₂, h₁, sub_smul]; abel
  have hprojNorm : ‖b₂ - b₁‖ ≤ |t₂ - t₁| := by
    have hp1 := G₂.projection b₁ hb₁
    have hp2 := G₂.projection b₂ hb₂
    have hsub : b₂ - b₁ = K₂.orthogonalProjectionOnto
        (coordinateToEuclidean (Y₂ (G₂.parameter b₂)) -
          coordinateToEuclidean (Y₂ (G₂.parameter b₁))) := by
      calc b₂ - b₁
          = K₂.orthogonalProjectionOnto
              (coordinateToEuclidean (Y₂ (G₂.parameter b₂)) - coordinateToEuclidean (Y₂ p₂)) -
            K₂.orthogonalProjectionOnto
              (coordinateToEuclidean (Y₂ (G₂.parameter b₁)) - coordinateToEuclidean (Y₂ p₂)) := by
            rw [hp1, hp2]
        _ = K₂.orthogonalProjectionOnto
              ((coordinateToEuclidean (Y₂ (G₂.parameter b₂)) - coordinateToEuclidean (Y₂ p₂)) -
                (coordinateToEuclidean (Y₂ (G₂.parameter b₁)) - coordinateToEuclidean (Y₂ p₂))) :=
            (map_sub _ _ _).symm
        _ = K₂.orthogonalProjectionOnto
              (coordinateToEuclidean (Y₂ (G₂.parameter b₂)) -
                coordinateToEuclidean (Y₂ (G₂.parameter b₁))) := by
            congr 1; abel
    rw [hsub, hdiffX]
    calc ‖K₂.orthogonalProjectionOnto ((t₂ - t₁) • n)‖
        ≤ ‖(t₂ - t₁) • n‖ := K₂.norm_orthogonalProjectionOnto_apply_le _
      _ = |t₂ - t₁| := by rw [norm_smul, unitN, mul_one, Real.norm_eq_abs]
  have hinnerEq : h b₂ - h b₁ = (t₂ - t₁) * ⟪n, N₂ p₂⟫ := by
    dsimp only [h]
    rw [← inner_sub_right]
    have : coordinateToEuclidean (Y₂ (G₂.parameter b₂)) - coordinateToEuclidean (Y₂ p₂) -
        (coordinateToEuclidean (Y₂ (G₂.parameter b₁)) - coordinateToEuclidean (Y₂ p₂)) =
        (t₂ - t₁) • n := by
      rw [← hdiffX]; abel
    rw [this, inner_smul_right, real_inner_comm]
  have hcos : 1 / 2 ≤ |⟪n, N₂ p₂⟫| := by
    have hsq : ‖n - σ • N₂ p₂‖ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) near 2
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hexp : ‖n - σ • N₂ p₂‖ ^ 2 = 2 - 2 * σ * ⟪n, N₂ p₂⟫ := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, unitN, unit₂, Real.norm_eq_abs, mul_one,
        sq_abs, hσ2]
      ring
    have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    have h1 : 7 / 8 ≤ σ * ⟪n, N₂ p₂⟫ := by linarith
    have h2 : |σ * ⟪n, N₂ p₂⟫| = |⟪n, N₂ p₂⟫| := by rw [abs_mul, hσabs, one_mul]
    have h3 : σ * ⟪n, N₂ p₂⟫ ≤ |σ * ⟪n, N₂ p₂⟫| := le_abs_self _
    linarith
  have htEq : t₁ = t₂ := by
    rw [hinnerEq, abs_mul] at hheightDiff
    have h1 : (1 / 2) * |t₂ - t₁| ≤ |t₂ - t₁| * |⟪n, N₂ p₂⟫| := by nlinarith [abs_nonneg (t₂ - t₁)]
    have h2 : (8 * B * r) * ‖b₂ - b₁‖ ≤ (8 * B * r) * |t₂ - t₁| :=
      mul_le_mul_of_nonneg_left hprojNorm (by
        have hr0 : 0 ≤ r := le_of_lt (lt_of_le_of_lt (norm_nonneg b₁) (mem_ball_zero_iff.mp hb₁))
        positivity)
    have habs0 : |t₂ - t₁| = 0 := by
      by_contra hne
      have hpos : 0 < |t₂ - t₁| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
      nlinarith
    linarith [abs_eq_zero.mp habs0]
  refine ⟨htEq, ?_⟩
  subst htEq
  have hYeq : Y₂ (G₂.parameter b₁) = Y₂ (G₂.parameter b₂) := by
    have hE : coordinateToEuclidean (Y₂ (G₂.parameter b₁)) =
        coordinateToEuclidean (Y₂ (G₂.parameter b₂)) := h₁.trans h₂.symm
    have := congrArg surfaceCartesianEquiv hE
    rwa [surfaceCartesian_toEuclidean, surfaceCartesian_toEuclidean] at this
  exact G₂.injective hb₁ hb₂ (embedded₂.injective hYeq)

end CM2Cor213SheetUniq
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm2_uniformTangentGraph_sheet_subset
#print axioms TwoAxisHelicoid.cm2_uniformTangentGraph_normal_line_unique
