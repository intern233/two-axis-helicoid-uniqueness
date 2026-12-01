import TwoAxisHelicoid.OtherHalfDiskData
import TwoAxisHelicoid.OtherHalfLemmaA
import TwoAxisHelicoid.OtherHalfThinGraph
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Node D5 (Theorem 1.4 Helpers): Slab vertical bound, sheet charts, signed push-offs, outer collar

Self-contained geometric helpers for Theorem 1.4 (`OtherHalfThm14`):
1. `otherHalf_slab_vertical_bound_from_ref`: tilted-slab vertical control relative to a basepoint.
2. `otherHalf_closed_disk_interior_homeo_univ`: `closedBall 0 1 ≃ₜ closure S` yields `S ≃ₜ ℂ`.
3. `otherHalf_sheet_open_chart_and_pushoff`: given a conformal Green-disk chart `(W, F, Ψ, N)` and
   a continuous polar graph sheet `h` over an open rectangle `R_big ⊇ K_rect` where the signed unit
   normal `N'` has strict vertical sign `0 < sgn_v * N' 2`, proves that `f '' R_rect` is OPEN and
   PRECONNECTED in `ℂ` with `closure (f '' R_rect) ⊆ f '' K_rect ⊆ ball 0 1`, and gives a UNIFORM
   push-off scale `s₀ > 0` pushing EVERY point of `f '' K_rect` strictly to the `sgn_v` side of `h`
   via `HasStrictFDerivAt.to_localInverse`!
4. `otherHalf_outer_collar_connection`: constructs a connected outer annulus collar
   `{r_ann < ‖w‖ < 1} ⊆ U_out` in `ball 0 1` and connects every exiting ray inside `U_out` into it.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Tilted-slab vertical bound from a reference point -/

theorem otherHalf_slab_vertical_bound_from_ref {V_s c_s P P₀ : 𝔼} {H θ : ℝ}
    (hP : |⟪V_s, P - c_s⟫| ≤ H) (hP₀ : |⟪V_s, P₀ - c_s⟫| ≤ H)
    (hV : ‖verticalUnit - V_s‖ ≤ θ) :
    |P 2 - P₀ 2| ≤ 2 * H + θ * (‖P‖ + ‖P₀‖) := by
  have h1 : P 2 - P₀ 2 = ⟪verticalUnit, P - P₀⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_three, verticalUnit, PiLp.sub_apply, star_trivial]
    change P 2 - P₀ 2 = (P 0 - P₀ 0) * 0 + (P 1 - P₀ 1) * 0 + (P 2 - P₀ 2) * 1
    ring
  have h2 : ⟪verticalUnit, P - P₀⟫ = ⟪V_s, (P - c_s) - (P₀ - c_s)⟫ + ⟪verticalUnit - V_s, P - P₀⟫ := by
    have hsub : (P - c_s) - (P₀ - c_s) = P - P₀ := by abel
    rw [hsub, inner_sub_left]; ring
  rw [h1, h2]
  have hA : |⟪V_s, (P - c_s) - (P₀ - c_s)⟫| ≤ 2 * H := by
    rw [inner_sub_right]
    exact (abs_sub _ _).trans (by linarith)
  have hB : |⟪verticalUnit - V_s, P - P₀⟫| ≤ θ * (‖P‖ + ‖P₀‖) := by
    have hcs : |⟪verticalUnit - V_s, P - P₀⟫| ≤ ‖verticalUnit - V_s‖ * ‖P - P₀‖ :=
      abs_real_inner_le_norm _ _
    have htri : ‖P - P₀‖ ≤ ‖P‖ + ‖P₀‖ := norm_sub_le P P₀
    have hθ : 0 ≤ θ := (norm_nonneg _).trans hV
    exact hcs.trans ((mul_le_mul_of_nonneg_left htri (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hV (by positivity)))
  exact (abs_add_le _ _).trans (add_le_add hA hB)

/-! ### 2. Open disk homeomorphism `S ≃ₜ ℂ` from `closedBall 0 1 ≃ₜ closure S` -/

theorem otherHalf_closed_disk_interior_homeo_univ {M : Type*} [TopologicalSpace M]
    {S : Set M} (D : closedBall (0:ℂ) 1 ≃ₜ closure S)
    (hD : ∀ z : closedBall (0:ℂ) 1, z.1 ∈ ball (0:ℂ) 1 ↔ (D z).1 ∈ S) :
    Nonempty (S ≃ₜ ℂ) := by
  let e1 : ball (0:ℂ) 1 ≃ₜ S :=
    { toFun := fun z => ⟨(D ⟨z.1, ball_subset_closedBall z.2⟩).1, (hD ⟨z.1, ball_subset_closedBall z.2⟩).mp z.2⟩
      invFun := fun q =>
        ⟨(D.symm ⟨q.1, subset_closure q.2⟩).1,
          (hD (D.symm ⟨q.1, subset_closure q.2⟩)).mpr (by simpa only [Homeomorph.apply_symm_apply] using q.2)⟩
      left_inv := fun z => by
        apply Subtype.ext
        change (D.symm ⟨(D ⟨z.1, ball_subset_closedBall z.2⟩).1, _⟩).1 = z.1
        simp only [Subtype.coe_eta, Homeomorph.symm_apply_apply]
      right_inv := fun q => by
        apply Subtype.ext
        change (D ⟨(D.symm ⟨q.1, subset_closure q.2⟩).1, _⟩).1 = q.1
        simp only [Subtype.coe_eta, Homeomorph.apply_symm_apply]
      continuous_toFun :=
        (continuous_subtype_val.comp (D.continuous.comp (continuous_inclusion ball_subset_closedBall))).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.comp (D.symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _ }
  let e2 : ball (0:ℂ) 1 ≃ₜ ℂ :=
    { toFun := fun z => z.1 / ((1 - ‖z.1‖ : ℝ) : ℂ)
      invFun := fun w =>
        ⟨w / ((1 + ‖w‖ : ℝ) : ℂ), by
          rw [mem_ball_zero_iff, norm_div, Complex.norm_real,
            Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1 + ‖w‖)]
          exact (div_lt_one (by positivity)).mpr (by linarith)⟩
      left_inv := fun z => by
        apply Subtype.ext
        have hlt : ‖z.1‖ < 1 := mem_ball_zero_iff.mp z.2
        have h1 : 0 < 1 - ‖z.1‖ := sub_pos.mpr hlt
        have hn : ‖z.1 / ((1 - ‖z.1‖ : ℝ) : ℂ)‖ = ‖z.1‖ / (1 - ‖z.1‖) := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h1.le]
        have hden : (1 : ℝ) + ‖z.1 / ((1 - ‖z.1‖ : ℝ) : ℂ)‖ = 1 / (1 - ‖z.1‖) := by
          rw [hn]; field_simp [h1.ne']; ring
        change (z.1 / ((1 - ‖z.1‖ : ℝ) : ℂ)) / ((1 + ‖z.1 / ((1 - ‖z.1‖ : ℝ) : ℂ)‖ : ℝ) : ℂ) = z.1
        rw [hden]
        have hc : ((1 - ‖z.1‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
        push_cast at hc ⊢; field_simp [hc]
      right_inv := fun w => by
        have h1 : 0 < 1 + ‖w‖ := by positivity
        have hn : ‖w / ((1 + ‖w‖ : ℝ) : ℂ)‖ = ‖w‖ / (1 + ‖w‖) := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h1.le]
        have hden : (1 : ℝ) - ‖w / ((1 + ‖w‖ : ℝ) : ℂ)‖ = 1 / (1 + ‖w‖) := by
          rw [hn]; field_simp [h1.ne']; ring
        change (w / ((1 + ‖w‖ : ℝ) : ℂ)) / ((1 - ‖w / ((1 + ‖w‖ : ℝ) : ℂ)‖ : ℝ) : ℂ) = w
        rw [hden]
        have hc : ((1 + ‖w‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1.ne'
        push_cast at hc ⊢; field_simp [hc]
      continuous_toFun :=
        continuous_subtype_val.div
          (Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val.norm))
          fun z => Complex.ofReal_ne_zero.mpr (sub_pos.mpr (mem_ball_zero_iff.mp z.2)).ne'
      continuous_invFun :=
        (continuous_id.div
          (Complex.continuous_ofReal.comp (continuous_const.add continuous_norm))
          fun w => Complex.ofReal_ne_zero.mpr (by positivity : (0:ℝ) < 1 + ‖w‖).ne').subtype_mk fun w => by
            change w / ((1 + ‖w‖ : ℝ) : ℂ) ∈ ball (0:ℂ) 1
            rw [mem_ball_zero_iff, norm_div, Complex.norm_real,
              Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1 + ‖w‖)]
            exact (div_lt_one (by positivity)).mpr (by linarith) }
  exact ⟨e1.symm.trans e2⟩

/-! ### 3. Sheet openness in conformal disk chart & uniform signed push-off lemma -/

private lemma otherHalf_horiz_fderiv_equiv {L : ℂ →L[ℝ] (Fin 3 → ℝ)} {N : 𝔼}
    (hLinj : Injective L) (hNort : ∀ v : ℂ, ⟪N, coordinateToEuclidean (L v)⟫ = 0)
    (hN2 : N 2 ≠ 0) :
    ∃ E : ℂ ≃L[ℝ] ℂ, (E : ℂ →L[ℝ] ℂ) = (spatialGraphProjection 0 1).comp L := by
  let A : ℂ →L[ℝ] ℂ := (spatialGraphProjection 0 1).comp L
  have hAinj : Injective A := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv0 : L v 0 = 0 := by
      have := congrArg Complex.re hv; simpa [A, spatialGraphProjection] using this
    have hv1 : L v 1 = 0 := by
      have := congrArg Complex.im hv; simpa [A, spatialGraphProjection] using this
    have h0 := hNort v
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
    simp only [dotProduct, Fin.sum_univ_three, star_trivial] at h0
    change L v 0 * N 0 + L v 1 * N 1 + L v 2 * N 2 = 0 at h0
    rw [hv0, hv1, zero_mul, zero_mul, zero_add, zero_add] at h0
    have hv2 : L v 2 = 0 := (mul_eq_zero.mp h0).resolve_right hN2
    have hLv0 : L v = 0 := by ext i; fin_cases i <;> assumption
    exact hLinj (hLv0.trans (map_zero L).symm)
  have hAbij : Bijective A.toLinearMap :=
    ⟨hAinj, LinearMap.injective_iff_surjective.mp hAinj⟩
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap hAbij).toContinuousLinearEquiv, by ext z; rfl⟩

/-- Key 3-line linear algebra identity: for a unit normal `n ∈ 𝔼` (`‖n‖ = 1`, `n 2 ≠ 0`) to a
smooth surface graph `z ↦ (z.re, z.im, h_cart z)` with tangent differential `D_h`, pushing along
`n` changes `P 2 - h_cart (Π P)` at rate `(n 2)⁻¹`! -/
private lemma otherHalf_pushoff_height_rate {n : 𝔼} {L : ℂ →L[ℝ] (Fin 3 → ℝ)} {E : ℂ ≃L[ℝ] ℂ}
    (hn1 : ‖n‖ = 1) (hn2 : n 2 ≠ 0)
    (hort : ∀ v : ℂ, ⟪n, coordinateToEuclidean (L v)⟫ = 0)
    (hE : (E : ℂ →L[ℝ] ℂ) = (spatialGraphProjection 0 1).comp L) :
    n 2 - L (E.symm (spatialGraphProjection 0 1 (surfaceCartesianEquiv n))) 2 = (n 2)⁻¹ := by
  let v : ℂ := E.symm (spatialGraphProjection 0 1 (surfaceCartesianEquiv n))
  have hproj : spatialGraphProjection 0 1 (L v) = spatialGraphProjection 0 1 (surfaceCartesianEquiv n) := by
    have h1 : (E : ℂ →L[ℝ] ℂ) v = spatialGraphProjection 0 1 (surfaceCartesianEquiv n) :=
      E.apply_symm_apply _
    simpa [hE] using h1
  have hL0 : L v 0 = n 0 := by
    have := congrArg Complex.re hproj; simpa [spatialGraphProjection, surfaceCartesianEquiv] using this
  have hL1 : L v 1 = n 1 := by
    have := congrArg Complex.im hproj; simpa [spatialGraphProjection, surfaceCartesianEquiv] using this
  have h0 := hort v
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
  simp only [dotProduct, Fin.sum_univ_three, star_trivial] at h0
  change L v 0 * n 0 + L v 1 * n 1 + L v 2 * n 2 = 0 at h0
  rw [hL0, hL1] at h0
  have hsq : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    have hns := congrArg (fun t : ℝ => t ^ 2) hn1
    rw [one_pow, EuclideanSpace.norm_sq_eq] at hns
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hns
    exact hns
  have hmul : n 2 * (n 2 - L v 2) = 1 := by nlinarith
  field_simp [hn2]
  linarith

/-- **Main sheet openness + uniform signed push-off lemma for Theorem 1.4.** -/
theorem otherHalf_sheet_open_chart_and_pushoff
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {W : TopologicalSpace.Opens M} (F : W ≃ₜ ball (0:ℂ) 1)
    {Ψ : ℂ → Fin 3 → ℝ} {N : ℂ → 𝔼}
    (hΨsm : ContDiffOn ℝ ∞ Ψ (ball (0:ℂ) 1))
    (hNsm : ContDiffOn ℝ ∞ N (ball (0:ℂ) 1))
    (hΨprop : ∀ w (hw : w ∈ ball (0:ℂ) 1),
      Ψ w = Y (F.symm ⟨w, hw⟩).1 ∧
      Injective (fderiv ℝ Ψ w) ∧
      ‖N w‖ = 1 ∧
      (∀ v : ℂ, ⟪N w, coordinateToEuclidean (fderiv ℝ Ψ w v)⟫ = 0) ∧
      TubeUnitNormalAt Y (F.symm ⟨w, hw⟩).1 (N w))
    {r_lo r_hi φ_lo φ_hi δ_r δ_φ : ℝ}
    (hr_lo : 0 < r_lo) (hδr_pos : 0 < δ_r) (hδφ_pos : 0 < δ_φ)
    {h : ℝ × ℝ → ℝ} {α : ℝ × ℝ → M}
    (hα_cont : ContinuousOn α (Ioo (r_lo - δ_r) (r_hi + δ_r) ×ˢ Ioo (φ_lo - δ_φ) (φ_hi + δ_φ)))
    (hα_W : ∀ x ∈ Ioo (r_lo - δ_r) (r_hi + δ_r) ×ˢ Ioo (φ_lo - δ_φ) (φ_hi + δ_φ), α x ∈ (W : Set M))
    (hα_Y : ∀ x ∈ Ioo (r_lo - δ_r) (r_hi + δ_r) ×ˢ Ioo (φ_lo - δ_φ) (φ_hi + δ_φ),
      Y (α x) = otherHalfBandMap (x.1, x.2, h x))
    (sign sgn_v : ℝ) (hsign : sign = 1 ∨ sign = -1) (hsgn_v : sgn_v = 1 ∨ sgn_v = -1)
    (hN_sign : ∀ (x : ℝ × ℝ), x ∈ Icc r_lo r_hi ×ˢ Icc φ_lo φ_hi →
      ∀ (hW : α x ∈ (W : Set M)), 0 < sgn_v * ((sign • N (F ⟨α x, hW⟩).1) 2)) :
    let R_big : Set (ℝ × ℝ) := Ioo (r_lo - δ_r) (r_hi + δ_r) ×ˢ Ioo (φ_lo - δ_φ) (φ_hi + δ_φ)
    let K_rect : Set (ℝ × ℝ) := Icc r_lo r_hi ×ˢ Icc φ_lo φ_hi
    let R_rect : Set (ℝ × ℝ) := Ioo r_lo r_hi ×ˢ Ioo φ_lo φ_hi
    let f : ℝ × ℝ → ℂ := fun x => if hx : x ∈ R_big then (F ⟨α x, hα_W x hx⟩).1 else 0
    IsOpen (f '' R_rect) ∧
    IsPreconnected (f '' R_rect) ∧
    closure (f '' R_rect) ⊆ f '' K_rect ∧
    f '' K_rect ⊆ ball (0:ℂ) 1 ∧
    ∃ s₀ > 0, ∀ w ∈ f '' K_rect, ∀ s ∈ Ioo (0:ℝ) s₀,
      ∃ x' ∈ R_big,
        coordinateToEuclidean (Ψ w) + s • (sign • N w) =
          coordinateToEuclidean (otherHalfBandMap (x'.1, x'.2, (coordinateToEuclidean (Ψ w) + s • (sign • N w)) 2)) ∧
        0 < sgn_v * ((coordinateToEuclidean (Ψ w) + s • (sign • N w)) 2 - h x') := by
  classical
  intro R_big K_rect R_rect f
  have hK_sub : K_rect ⊆ R_big := fun x hx =>
    ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩
  have hR_sub_K : R_rect ⊆ K_rect := fun x hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩
  have hR_sub : R_rect ⊆ R_big := hR_sub_K.trans hK_sub
  have hf_eq : ∀ x (hx : x ∈ R_big), f x = (F ⟨α x, hα_W x hx⟩).1 := fun x hx => by
    dsimp only [f]; simp only [hx, ↓reduceDIte]
  have hf_ball : ∀ x ∈ R_big, f x ∈ ball (0:ℂ) 1 := fun x hx => by
    rw [hf_eq x hx]; exact (F ⟨α x, hα_W x hx⟩).2
  have hf_cont : ContinuousOn f R_big := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hα_dom : Continuous (fun x : R_big => (⟨α x.1, hα_W x.1 x.2⟩ : W)) :=
      (continuousOn_iff_continuous_domRestrict.mp hα_cont).subtype_mk _
    have h1 : Continuous (fun x : R_big => (F ⟨α x.1, hα_W x.1 x.2⟩).1) :=
      continuous_subtype_val.comp (F.continuous.comp hα_dom)
    refine h1.congr fun x => (hf_eq x.1 x.2).symm
  have hf_Ψ : ∀ x ∈ R_big, Ψ (f x) = otherHalfBandMap (x.1, x.2, h x) := fun x hx => by
    have hb := hf_ball x hx
    rw [(hΨprop (f x) hb).1]
    have hsub : (F.symm ⟨f x, hb⟩ : W) = ⟨α x, hα_W x hx⟩ := by
      have hfeq : (⟨f x, hb⟩ : ball (0:ℂ) 1) = F ⟨α x, hα_W x hx⟩ := Subtype.ext (hf_eq x hx)
      rw [hfeq, Homeomorph.symm_apply_apply]
    rw [congrArg Subtype.val hsub]
    exact hα_Y x hx
  have hf_preconn : IsPreconnected (f '' R_rect) :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image f (hf_cont.mono hR_sub)
  have hf_K_comp : IsCompact (f '' K_rect) :=
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hf_cont.mono hK_sub)
  have hf_cl : closure (f '' R_rect) ⊆ f '' K_rect :=
    closure_minimal (image_mono hR_sub_K) hf_K_comp.isClosed
  have hf_K_ball : f '' K_rect ⊆ ball (0:ℂ) 1 := by
    rintro _ ⟨x, hx, rfl⟩; exact hf_ball x (hK_sub hx)
  -- Local inverse-function-theorem + `HasStrictFDerivAt` package at every `x₀ ∈ K_rect`!
  let N' : ℂ → 𝔼 := fun w => sign • N w
  have hsign_abs : |sign| = 1 := by rcases hsign with rfl | rfl <;> norm_num
  have hsgn_abs : |sgn_v| = 1 := by rcases hsgn_v with rfl | rfl <;> norm_num
  have hloc : ∀ x₀ ∈ K_rect,
      (x₀ ∈ R_rect → ∃ U : Set ℂ, IsOpen U ∧ f x₀ ∈ U ∧ U ⊆ f '' R_rect) ∧
      ∃ r_w > 0, ∃ s_w > 0, ∀ w ∈ ball (f x₀) r_w ∩ (f '' K_rect), ∀ s ∈ Ioo (0:ℝ) s_w,
        ∃ x' ∈ R_big,
          coordinateToEuclidean (Ψ w) + s • N' w =
            coordinateToEuclidean (otherHalfBandMap (x'.1, x'.2, (coordinateToEuclidean (Ψ w) + s • N' w) 2)) ∧
          0 < sgn_v * ((coordinateToEuclidean (Ψ w) + s • N' w) 2 - h x') := by
    intro x₀ hx₀
    let w₀ : ℂ := f x₀
    have hw₀_ball : w₀ ∈ ball (0:ℂ) 1 := hf_ball x₀ (hK_sub hx₀)
    obtain ⟨_, hΨinj0, hN1_0, hNort0, _⟩ := hΨprop w₀ hw₀_ball
    have hN'1_0 : ‖N' w₀‖ = 1 := by
      dsimp only [N']; rw [norm_smul, Real.norm_eq_abs, hsign_abs, one_mul, hN1_0]
    have hN'ort0 : ∀ v : ℂ, ⟪N' w₀, coordinateToEuclidean (fderiv ℝ Ψ w₀ v)⟫ = 0 := fun v => by
      dsimp only [N']; rw [real_inner_smul_left, hNort0 v, mul_zero]
    have hN'2_pos : 0 < sgn_v * (N' w₀ 2) := by
      have h1 := hN_sign x₀ hx₀ (hα_W x₀ (hK_sub hx₀))
      simpa only [w₀, N', hf_eq x₀ (hK_sub hx₀)] using h1
    have hN'2_ne : N' w₀ 2 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hN'2_pos; exact lt_irrefl 0 hN'2_pos
    have hN2_ne : N w₀ 2 ≠ 0 := fun h0 => hN'2_ne (by show sign * N w₀ 2 = 0; rw [h0, mul_zero])
    obtain ⟨E, hE⟩ := otherHalf_horiz_fderiv_equiv hΨinj0 hNort0 hN2_ne
    let projC : ℂ → ℂ := fun w => spatialGraphProjection 0 1 (Ψ w)
    have hΨsm0 : ContDiffAt ℝ ∞ Ψ w₀ := hΨsm.contDiffAt (isOpen_ball.mem_nhds hw₀_ball)
    have hN'sm0 : ContDiffAt ℝ ∞ N' w₀ :=
      (contDiffAt_const (c := sign)).smul (hNsm.contDiffAt (isOpen_ball.mem_nhds hw₀_ball))
    have hprojC_strict : HasStrictFDerivAt projC (E : ℂ →L[ℝ] ℂ) w₀ := by
      rw [hE]
      exact (spatialGraphProjection 0 1).hasStrictFDerivAt.comp w₀ (hΨsm0.hasStrictFDerivAt (by simp))
    let e := hprojC_strict.toOpenPartialHomeomorph projC
    have hw₀_src : w₀ ∈ e.source := hprojC_strict.mem_toOpenPartialHomeomorph_source
    let z₀ : ℂ := projC w₀
    have hz₀_eq : z₀ = (x₀.1 : ℂ) * Complex.exp ((x₀.2 : ℂ) * I) := by
      dsimp only [z₀, projC, w₀]
      rw [hf_Ψ x₀ (hK_sub hx₀), spatialGraphProjection_otherHalfBandMap]
    have hz₀_tgt : z₀ ∈ e.target := e.map_source hw₀_src
    have he_inv_strict : HasStrictFDerivAt e.symm (E.symm : ℂ →L[ℝ] ℂ) z₀ :=
      hprojC_strict.to_localInverse
    -- Local polar inverse `invPolar` near `z₀` mapping `ball z₀ η` into `R_big`.
    let invPolar : ℂ → ℝ × ℝ := fun z =>
      (‖z‖, x₀.2 + Complex.arg (z * Complex.exp (-(x₀.2 : ℂ) * I)))
    have hrot_z0 : z₀ * Complex.exp (-(x₀.2 : ℂ) * I) = (x₀.1 : ℂ) := by
      rw [hz₀_eq, mul_assoc, ← Complex.exp_add]
      have h0 : (x₀.2 : ℂ) * I + -(x₀.2 : ℂ) * I = 0 := by ring
      rw [h0, Complex.exp_zero, mul_one]
    have hx₀1_pos : 0 < x₀.1 := lt_of_lt_of_le hr_lo hx₀.1.1
    have hrot_slit0 : z₀ * Complex.exp (-(x₀.2 : ℂ) * I) ∈ slitPlane := by
      rw [hrot_z0]; exact Complex.ofReal_mem_slitPlane.mpr hx₀1_pos
    have hinv_z0 : invPolar z₀ = x₀ := by
      ext
      · dsimp [invPolar]; rw [hz₀_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx₀1_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      · dsimp [invPolar]; rw [hrot_z0, Complex.arg_ofReal_of_nonneg hx₀1_pos.le, add_zero]
    have hinv_cont : ContinuousAt invPolar z₀ := by
      have hrot_cont : ContinuousAt (fun z : ℂ => z * Complex.exp (-(x₀.2 : ℂ) * I)) z₀ :=
        (continuous_id.mul continuous_const).continuousAt
      have harg_cont : ContinuousAt (fun z : ℂ => Complex.arg (z * Complex.exp (-(x₀.2 : ℂ) * I))) z₀ :=
        ContinuousAt.comp (g := Complex.arg) (f := fun z : ℂ => z * Complex.exp (-(x₀.2 : ℂ) * I))
          (Complex.continuousAt_arg hrot_slit0) hrot_cont
      exact continuous_norm.continuousAt.prodMk (continuousAt_const.add harg_cont)
    have hinv_polar_id : ∀ z : ℂ, z * Complex.exp (-(x₀.2 : ℂ) * I) ∈ slitPlane →
        ∀ t : ℝ, spatialGraphProjection 0 1 (otherHalfBandMap ((invPolar z).1, (invPolar z).2, t)) = z := by
      intro z hz t
      rw [spatialGraphProjection_otherHalfBandMap]
      dsimp only [invPolar]
      have hre : ((x₀.2 + Complex.arg (z * Complex.exp (-(x₀.2 : ℂ) * I)) : ℝ) : ℂ) * I =
          (Complex.arg (z * Complex.exp (-(x₀.2 : ℂ) * I)) : ℂ) * I + (x₀.2 : ℂ) * I := by
        push_cast; ring
      rw [hre, Complex.exp_add, ← mul_assoc]
      have hnorm : (‖z‖ : ℂ) = (‖z * Complex.exp (-(x₀.2 : ℂ) * I)‖ : ℂ) := by
        rw [norm_mul, show -(x₀.2 : ℂ) * I = ((-x₀.2 : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [hnorm, Complex.norm_mul_exp_arg_mul_I, mul_assoc, ← Complex.exp_add]
      have h0 : -(x₀.2 : ℂ) * I + (x₀.2 : ℂ) * I = 0 := by ring
      rw [h0, Complex.exp_zero, mul_one]
    -- Choose `η > 0` so `ball z₀ η` stays in `e.target`, `slitPlane`, `invPolar⁻¹(R_big)`, and `(f ∘ invPolar)⁻¹(e.source)`.
    have hRbig_open : IsOpen R_big := isOpen_Ioo.prod isOpen_Ioo
    have hf_cont_x0 : ContinuousAt f x₀ := hf_cont.continuousAt (hRbig_open.mem_nhds (hK_sub hx₀))
    have hf_inv_cont : ContinuousAt (f ∘ invPolar) z₀ := by
      have h1 : ContinuousAt f (invPolar z₀) := by rwa [hinv_z0]
      exact h1.comp hinv_cont
    have hnhd_z0 : {z : ℂ | z ∈ e.target ∧ z * Complex.exp (-(x₀.2 : ℂ) * I) ∈ slitPlane ∧
        invPolar z ∈ R_big ∧ f (invPolar z) ∈ e.source} ∈ 𝓝 z₀ := by
      refine Filter.inter_mem (e.open_target.mem_nhds hz₀_tgt) ?_
      refine Filter.inter_mem (((continuous_id.mul continuous_const).continuousAt).preimage_mem_nhds
        (Complex.isOpen_slitPlane.mem_nhds hrot_slit0)) ?_
      refine Filter.inter_mem (hinv_cont.preimage_mem_nhds (hRbig_open.mem_nhds (by rw [hinv_z0]; exact hK_sub hx₀))) ?_
      exact hf_inv_cont.preimage_mem_nhds (e.open_source.mem_nhds (by simpa [hinv_z0] using hw₀_src))
    obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhds_iff.mp hnhd_z0
    have hesymm_eq : ∀ z ∈ ball z₀ η, e.symm z = f (invPolar z) := by
      intro z hz
      obtain ⟨_, hslit, hRb, hsrc⟩ := hη_sub hz
      have h1 : e (f (invPolar z)) = z := by
        change projC (f (invPolar z)) = z
        dsimp only [projC]
        rw [hf_Ψ (invPolar z) hRb]
        exact hinv_polar_id z hslit _
      calc e.symm z = e.symm (e (f (invPolar z))) := by rw [h1]
        _ = f (invPolar z) := e.left_inv hsrc
    -- Part (a): Openness if `x₀ ∈ R_rect`.
    refine ⟨fun hx₀R => ?_, ?_⟩
    · have hRrect_open : IsOpen R_rect := isOpen_Ioo.prod isOpen_Ioo
      have hnhdR : {z : ℂ | z ∈ ball z₀ η ∧ invPolar z ∈ R_rect} ∈ 𝓝 z₀ :=
        Filter.inter_mem (isOpen_ball.mem_nhds (mem_ball_self hη_pos))
          (hinv_cont.preimage_mem_nhds (hRrect_open.mem_nhds (by rwa [hinv_z0])))
      obtain ⟨η', hη'_pos, hη'_sub⟩ := Metric.mem_nhds_iff.mp hnhdR
      refine ⟨e.source ∩ e ⁻¹' ball z₀ η',
        e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball,
        ⟨hw₀_src, by show e w₀ ∈ ball z₀ η'; exact mem_ball_self hη'_pos⟩, ?_⟩
      intro w ⟨hw_src, hw_ball⟩
      obtain ⟨hw_η, hw_R⟩ := hη'_sub hw_ball
      have heq : w = f (invPolar (e w)) := by
        rw [← hesymm_eq (e w) hw_η, e.left_inv hw_src]
      exact ⟨invPolar (e w), hw_R, heq.symm⟩
    · -- Part (b): `HasStrictFDerivAt` on `G(w, s) = (Ψ w + s N' w)₂ - h_cart (Π (Ψ w + s N' w))`!
      let proj2 : 𝔼 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
      let proj2c : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)
      let projE : 𝔼 →L[ℝ] ℂ := (spatialGraphProjection 0 1).comp surfaceCartesianEquiv.toContinuousLinearMap
      let h_cart : ℂ → ℝ := fun z => Ψ (e.symm z) 2
      have hh_cart_strict : HasStrictFDerivAt h_cart
          ((proj2c.comp (fderiv ℝ Ψ w₀)).comp (E.symm : ℂ →L[ℝ] ℂ)) z₀ := by
        have h2 : e.symm z₀ = w₀ := e.left_inv hw₀_src
        have h1 : HasStrictFDerivAt (fun w => Ψ w 2) (proj2c.comp (fderiv ℝ Ψ w₀)) (e.symm z₀) := by
          rw [h2]; exact proj2c.hasStrictFDerivAt.comp w₀ (hΨsm0.hasStrictFDerivAt (by simp))
        exact h1.comp z₀ he_inv_strict
      let P_fn : ℂ × ℝ → 𝔼 := fun p => coordinateToEuclidean (Ψ p.1) + p.2 • N' p.1
      have hP1 : HasStrictFDerivAt (fun p : ℂ × ℝ => coordinateToEuclidean (Ψ p.1))
          ((coordinateToEuclidean.toContinuousLinearMap.comp (fderiv ℝ Ψ w₀)).comp
            (ContinuousLinearMap.fst ℝ ℂ ℝ)) (w₀, 0) :=
        (coordinateToEuclidean.hasStrictFDerivAt.comp w₀ (hΨsm0.hasStrictFDerivAt (by simp))).comp
          (w₀, 0) (ContinuousLinearMap.fst ℝ ℂ ℝ).hasStrictFDerivAt
      have hP2 : HasStrictFDerivAt (fun p : ℂ × ℝ => p.2 • N' p.1)
          ((0 : ℝ) • ((fderiv ℝ N' w₀).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) +
            (ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight (N' w₀)) (w₀, 0) :=
        (ContinuousLinearMap.snd ℝ ℂ ℝ).hasStrictFDerivAt.smul
          ((hN'sm0.hasStrictFDerivAt (by simp)).comp (w₀, 0) (ContinuousLinearMap.fst ℝ ℂ ℝ).hasStrictFDerivAt)
      have hP_strict : HasStrictFDerivAt P_fn _ (w₀, 0) := hP1.add hP2
      let G : ℂ × ℝ → ℝ := fun p => proj2 (P_fn p) - h_cart (projE (P_fn p))
      have hP0 : projE (P_fn (w₀, 0)) = z₀ := by
        change spatialGraphProjection 0 1 (surfaceCartesianEquiv (coordinateToEuclidean (Ψ w₀) + (0:ℝ) • N' w₀)) = _
        rw [zero_smul, add_zero, surfaceCartesian_toEuclidean]
      have hG_strict : HasStrictFDerivAt G _ (w₀, 0) :=
        (proj2.hasStrictFDerivAt.comp (w₀, 0) hP_strict).sub
          ((hP0 ▸ hh_cart_strict).comp (w₀, 0) (projE.hasStrictFDerivAt.comp (w₀, 0) hP_strict))
      -- Compute the `s`-directional derivative `L_G (0, 1) = (N' w₀ 2)⁻¹`!
      set L_G : (ℂ × ℝ) →L[ℝ] ℝ := (proj2.comp
        ((coordinateToEuclidean.toContinuousLinearMap.comp (fderiv ℝ Ψ w₀)).comp (ContinuousLinearMap.fst ℝ ℂ ℝ) +
         ((0 : ℝ) • ((fderiv ℝ N' w₀).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) +
          (ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight (N' w₀)))) -
        (((proj2c.comp (fderiv ℝ Ψ w₀)).comp (E.symm : ℂ →L[ℝ] ℂ)).comp
          (projE.comp
            ((coordinateToEuclidean.toContinuousLinearMap.comp (fderiv ℝ Ψ w₀)).comp (ContinuousLinearMap.fst ℝ ℂ ℝ) +
             ((0 : ℝ) • ((fderiv ℝ N' w₀).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) +
              (ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight (N' w₀)))))
      have hLG_val : L_G (0, 1) = (N' w₀ 2)⁻¹ := by
        have h1 : L_G (0, 1) = N' w₀ 2 -
            fderiv ℝ Ψ w₀ (E.symm (spatialGraphProjection 0 1 (surfaceCartesianEquiv (N' w₀)))) 2 := by
          simp [L_G, proj2, proj2c, projE]
        rw [h1]
        exact otherHalf_pushoff_height_rate hN'1_0 hN'2_ne hN'ort0 hE
      have hrate_pos : 0 < sgn_v * L_G (0, 1) := by
        rw [hLG_val]
        have h1 : 0 < (N' w₀ 2) ^ 2 := sq_pos_of_ne_zero hN'2_ne
        have h2 : sgn_v * (N' w₀ 2)⁻¹ = (sgn_v * N' w₀ 2) / (N' w₀ 2) ^ 2 := by
          field_simp [hN'2_ne]
        rw [h2]; exact div_pos hN'2_pos h1
      have hrate_abs : |L_G (0, 1)| = sgn_v * L_G (0, 1) := by
        rw [← abs_of_pos hrate_pos, abs_mul, hsgn_abs, one_mul]
      -- Extract uniform `(r_w, s_w)` from `HasStrictFDerivAt` + continuity of `projE ∘ P_fn`!
      have hlittle := (Asymptotics.isLittleO_iff.mp hG_strict.isLittleO) (half_pos hrate_pos)
      rw [Metric.eventually_nhds_iff] at hlittle
      obtain ⟨δ₁, hδ₁_pos, hδ₁_le⟩ := hlittle
      have hP_cont : ContinuousAt (fun p : ℂ × ℝ => projE (P_fn p)) (w₀, 0) :=
        projE.continuous.continuousAt.comp hP_strict.continuousAt
      have hnhd_P : {p : ℂ × ℝ | p.1 ∈ e.source ∧ projE (P_fn p) ∈ ball z₀ η} ∈ 𝓝 (w₀, 0) :=
        Filter.inter_mem (continuous_fst.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hw₀_src))
          (hP_cont.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [hP0]; exact mem_ball_self hη_pos)))
      obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.mem_nhds_iff.mp hnhd_P
      let r_w : ℝ := min (δ₁ / 2) (δ₂ / 2)
      have hrw_pos : 0 < r_w := lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos)
      refine ⟨r_w, hrw_pos, r_w, hrw_pos, fun w ⟨hw_ball, _⟩ s hs => ?_⟩
      have hdist_w : dist w w₀ < r_w := mem_ball.mp hw_ball
      have hdist_0 : dist ((w, (0:ℝ)) : ℂ × ℝ) (w₀, 0) < δ₂ := by
        rw [Prod.dist_eq, dist_self]; exact max_lt (hdist_w.trans_le ((min_le_right _ _).trans (by linarith))) hδ₂_pos
      have hdist_s : dist ((w, s) : ℂ × ℝ) (w₀, 0) < δ₂ := by
        rw [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hs.1]
        exact max_lt (hdist_w.trans_le ((min_le_right _ _).trans (by linarith)))
          (hs.2.trans_le ((min_le_right _ _).trans (by linarith)))
      have hdist_pair : dist ((w, s), (w, (0:ℝ))) ((w₀, (0:ℝ)), (w₀, (0:ℝ))) < δ₁ := by
        rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos hs.1]
        have h1 : dist w w₀ < δ₁ := hdist_w.trans_le ((min_le_left _ _).trans (by linarith))
        have h2 : s < δ₁ := hs.2.trans_le ((min_le_left _ _).trans (by linarith))
        exact max_lt (max_lt h1 h2) (max_lt h1 hδ₁_pos)
      have ⟨hw_src, hP0_ball⟩ := hδ₂_sub hdist_0
      have ⟨_, hPs_ball⟩ := hδ₂_sub hdist_s
      have hG0 : G (w, 0) = 0 := by
        dsimp only [G, P_fn, proj2, projE, h_cart]
        rw [zero_smul, add_zero, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          surfaceCartesian_toEuclidean]
        have he_l : e.symm (spatialGraphProjection 0 1 (Ψ w)) = w := e.left_inv hw_src
        rw [he_l]
        exact sub_self (Ψ w 2)
      have herr := hδ₁_le hdist_pair
      have hdiff_eq : ((w, s) : ℂ × ℝ) - (w, (0:ℝ)) = s • ((0, 1) : ℂ × ℝ) := by
        ext <;> simp
      have hnorm_diff : ‖((w, s) : ℂ × ℝ) - (w, (0:ℝ))‖ = s := by
        rw [hdiff_eq, norm_smul, Real.norm_of_nonneg hs.1.le]
        have h01 : ‖((0, 1) : ℂ × ℝ)‖ = 1 := by simp [Prod.norm_def]
        rw [h01, mul_one]
      dsimp only at herr
      rw [hG0, sub_zero, hnorm_diff, hdiff_eq, map_smul, smul_eq_mul, Real.norm_eq_abs] at herr
      -- Deduce `0 < sgn_v * G (w, s)`!
      have hGs_pos : 0 < sgn_v * G (w, s) := by
        have habs : |sgn_v * G (w, s) - s * (sgn_v * L_G (0, 1))| ≤ (sgn_v * L_G (0, 1)) / 2 * s := by
          have hfac : sgn_v * G (w, s) - s * (sgn_v * L_G (0, 1)) = sgn_v * (G (w, s) - s * L_G (0, 1)) := by ring
          rw [hfac, abs_mul, hsgn_abs, one_mul]
          exact herr
        linarith [(abs_le.mp habs).1, mul_pos hrate_pos hs.1]
      -- Extract `x' := invPolar (projE (P_fn (w, s))) ∈ R_big`!
      let z_s : ℂ := projE (P_fn (w, s))
      obtain ⟨_, hz_slit, hx'_Rbig, _⟩ := hη_sub hPs_ball
      refine ⟨invPolar z_s, hx'_Rbig, ?_, ?_⟩
      · have hproj_eq := hinv_polar_id z_s hz_slit (P_fn (w, s) 2)
        change P_fn (w, s) = coordinateToEuclidean (otherHalfBandMap ((invPolar z_s).1, (invPolar z_s).2, P_fn (w, s) 2))
        ext i; fin_cases i
        · have hre := congrArg Complex.re hproj_eq
          simpa [z_s, projE, spatialGraphProjection, surfaceCartesianEquiv] using hre.symm
        · have him := congrArg Complex.im hproj_eq
          simpa [z_s, projE, spatialGraphProjection, surfaceCartesianEquiv] using him.symm
        · rfl
      · have hh_eq : h_cart z_s = h (invPolar z_s) := by
          dsimp only [h_cart]; rw [hesymm_eq z_s hPs_ball, hf_Ψ (invPolar z_s) hx'_Rbig]; rfl
        change 0 < sgn_v * (proj2 (P_fn (w, s)) - h (invPolar z_s))
        rw [← hh_eq]; exact hGs_pos
  -- Assemble global openness (from `(hloc x₀).1`) and uniform `s₀ > 0` (by compactness of `f '' K_rect`)!
  have hopen : IsOpen (f '' R_rect) := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨x₀, hx₀, rfl⟩
    obtain ⟨U, hUopen, hwU, hUsub⟩ := (hloc x₀ (hR_sub_K hx₀)).1 hx₀
    exact Filter.mem_of_superset (hUopen.mem_nhds hwU) hUsub
  have hex_cov : ∀ w : f '' K_rect, ∃ r_w > 0, ∃ s_w > 0,
      ∀ w' ∈ ball w.1 r_w ∩ (f '' K_rect), ∀ s ∈ Ioo (0:ℝ) s_w,
        ∃ x' ∈ R_big,
          coordinateToEuclidean (Ψ w') + s • N' w' =
            coordinateToEuclidean (otherHalfBandMap (x'.1, x'.2, (coordinateToEuclidean (Ψ w') + s • N' w') 2)) ∧
          0 < sgn_v * ((coordinateToEuclidean (Ψ w') + s • N' w') 2 - h x') := fun ⟨w, x₀, hx₀, hwEq⟩ => by
    dsimp only; rw [← hwEq]; exact (hloc x₀ hx₀).2
  choose r_w hrw_pos s_w hsw_pos hstep using hex_cov
  obtain ⟨Fcov, hFcov⟩ := hf_K_comp.elim_finite_subcover
    (fun w : f '' K_rect => ball w.1 (r_w w)) (fun _ => isOpen_ball)
    (fun w hw => mem_iUnion.mpr ⟨⟨w, hw⟩, mem_ball_self (hrw_pos ⟨w, hw⟩)⟩)
  refine ⟨hopen, hf_preconn, hf_cl, hf_K_ball, ?_⟩
  by_cases hFne : Fcov.Nonempty
  · let s₀ : ℝ := Fcov.inf' hFne s_w
    have hs₀_pos : 0 < s₀ := (Finset.lt_inf'_iff _).mpr fun w _ => hsw_pos w
    refine ⟨s₀, hs₀_pos, fun w hw s hs => ?_⟩
    obtain ⟨w₀, hw₀F, hw_ball⟩ := mem_iUnion₂.mp (hFcov hw)
    have hs_lt : s < s_w w₀ := lt_of_lt_of_le hs.2 (Finset.inf'_le (f := s_w) hw₀F)
    exact hstep w₀ w ⟨hw_ball, hw⟩ s ⟨hs.1, hs_lt⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hFne
    refine ⟨1, zero_lt_one, fun w hw _ _ => ?_⟩
    have h1 := hFcov hw
    simp [hFne] at h1

/-! ### 4. Connected outer annulus collar in `ball 0 1` and ray connection -/

theorem otherHalf_outer_collar_connection
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {Y : M → Fin 3 → ℝ} (hY_cont : Continuous Y)
    {W : TopologicalSpace.Opens M} (F : W ≃ₜ ball (0:ℂ) 1)
    {Ψ : ℂ → Fin 3 → ℝ} (hΨ_cont : ContinuousOn Ψ (ball (0:ℂ) 1))
    (hΨ_eq : ∀ w (hw : w ∈ ball (0:ℂ) 1), Ψ w = Y (F.symm ⟨w, hw⟩).1)
    (hW_cl_comp : IsCompact (closure (W : Set M)))
    {r_cut : ℝ} (hFr_out : ∀ q ∈ frontier (W : Set M), r_cut < ‖spatialGraphProjection 0 1 (Y q)‖) :
    let U_out : Set ℂ := {w : ℂ | w ∈ ball (0:ℂ) 1 ∧ r_cut < ‖spatialGraphProjection 0 1 (Ψ w)‖}
    IsOpen U_out ∧
    ∃ r_ann ∈ Ioo (0:ℝ) 1,
      {w : ℂ | r_ann < ‖w‖ ∧ ‖w‖ < 1} ⊆ U_out ∧
      IsPreconnected {w : ℂ | r_ann < ‖w‖ ∧ ‖w‖ < 1} ∧
      ∀ {ρ_start ρ_end : ℝ}, ρ_start < ρ_end → ∀ {β : ℝ → M},
        ContinuousOn β (Icc ρ_start ρ_end) →
        ∀ (hβ_start : β ρ_start ∈ (W : Set M)), β ρ_end ∉ (W : Set M) →
        (∀ ρ ∈ Icc ρ_start ρ_end, r_cut < ‖spatialGraphProjection 0 1 (Y (β ρ))‖) →
        ∀ (w₀ : ℂ), (r_ann < ‖w₀‖ ∧ ‖w₀‖ < 1) →
        (F ⟨β ρ_start, hβ_start⟩).1 ∈ connectedComponentIn U_out w₀ := by
  intro U_out
  have hUout_open : IsOpen U_out := by
    have h1 : IsOpen ((ball (0:ℂ) 1) ∩ (fun w => ‖spatialGraphProjection 0 1 (Ψ w)‖) ⁻¹' Ioi r_cut) :=
      ((spatialGraphProjection 0 1).continuous.comp_continuousOn hΨ_cont).norm.isOpen_inter_preimage
        isOpen_ball isOpen_Ioi
    simpa only [U_out, Set.inter_def, mem_preimage, mem_Ioi] using h1
  -- Compact set `K_in := closure W ∩ {‖Π ∘ Y‖ ≤ r_cut} ⊆ W` maps into `closedBall 0 r_ann` for some `r_ann ∈ (0, 1)`.
  let K_in : Set M := closure (W : Set M) ∩ {q : M | ‖spatialGraphProjection 0 1 (Y q)‖ ≤ r_cut}
  have hKin_comp : IsCompact K_in :=
    hW_cl_comp.of_isClosed_subset
      (isClosed_closure.inter (isClosed_le ((spatialGraphProjection 0 1).continuous.comp hY_cont).norm continuous_const))
      inter_subset_left
  have hKin_subW : K_in ⊆ (W : Set M) := by
    intro q ⟨hqcl, hqle⟩
    change ‖spatialGraphProjection 0 1 (Y q)‖ ≤ r_cut at hqle
    by_contra hnot
    have hfr : q ∈ frontier (W : Set M) := ⟨hqcl, by rwa [W.isOpen.interior_eq]⟩
    linarith [hFr_out q hfr]
  let K_D : Set ℂ := {w : ℂ | ∃ hw : w ∈ ball (0:ℂ) 1, (F.symm ⟨w, hw⟩).1 ∈ K_in}
  have hKD_eq : K_D = (fun q : W => (F q).1) '' (Subtype.val ⁻¹' K_in) := by
    ext w; constructor
    · rintro ⟨hw, hmem⟩
      refine ⟨F.symm ⟨w, hw⟩, hmem, ?_⟩
      change (F (F.symm ⟨w, hw⟩)).1 = w
      simp only [Homeomorph.apply_symm_apply]
    · rintro ⟨q, hqK, rfl⟩
      refine ⟨(F q).2, ?_⟩
      simp only [Subtype.coe_eta, Homeomorph.symm_apply_apply]
      exact hqK
  have hKD_comp : IsCompact K_D := by
    rw [hKD_eq]
    have hpre_comp : IsCompact ((Subtype.val : W → M) ⁻¹' K_in) := by
      have h1 := hKin_comp
      have hmap : Continuous (fun q : K_in => (⟨q.1, hKin_subW q.2⟩ : W)) :=
        continuous_subtype_val.subtype_mk _
      have him : (Subtype.val : W → M) ⁻¹' K_in = (fun q : K_in => (⟨q.1, hKin_subW q.2⟩ : W)) '' univ := by
        ext q; constructor
        · intro hq; exact ⟨⟨q.1, hq⟩, mem_univ _, Subtype.ext rfl⟩
        · rintro ⟨⟨x, hx⟩, -, rfl⟩; exact hx
      rw [him]
      let instCompKin : CompactSpace K_in := isCompact_iff_compactSpace.mp h1
      exact isCompact_univ.image hmap
    exact hpre_comp.image (continuous_subtype_val.comp F.continuous)
  -- Pick `r_ann ∈ (0, 1)` strictly greater than `‖w‖` for all `w ∈ K_D`.
  obtain ⟨r_ann, hr_ann_Ioo, hKD_le⟩ : ∃ r_ann ∈ Ioo (0:ℝ) 1, ∀ w ∈ K_D, ‖w‖ ≤ r_ann := by
    by_cases hne : K_D.Nonempty
    · obtain ⟨w_max, hw_max, hmax⟩ := hKD_comp.exists_isMaxOn hne continuous_norm.continuousOn
      have hlt1 : ‖w_max‖ < 1 := by
        obtain ⟨hw, _⟩ := hw_max; exact mem_ball_zero_iff.mp hw
      refine ⟨max (1 / 2) ((‖w_max‖ + 1) / 2), ⟨lt_max_of_lt_left (by norm_num),
        max_lt (by norm_num) (by linarith)⟩, fun w hw => ?_⟩
      exact (hmax hw).trans (le_trans (by linarith) (le_max_right _ _))
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun w hw => by rw [hne] at hw; exact False.elim hw⟩
  let A_out : Set ℂ := {w : ℂ | r_ann < ‖w‖ ∧ ‖w‖ < 1}
  have hA_sub : A_out ⊆ U_out := by
    intro w ⟨hgt, hlt⟩
    have hw_ball : w ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.mpr hlt
    refine ⟨hw_ball, ?_⟩
    by_contra hle; push Not at hle
    have hw_KD : w ∈ K_D := ⟨hw_ball, subset_closure (F.symm ⟨w, hw_ball⟩).2, by
      change ‖spatialGraphProjection 0 1 (Y (F.symm ⟨w, hw_ball⟩).1)‖ ≤ r_cut
      rwa [← hΨ_eq w hw_ball]⟩
    linarith [hKD_le w hw_KD]
  have hA_preconn : IsPreconnected A_out := by
    have hEq : A_out = (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)) ''
        (Ioo r_ann 1 ×ˢ (univ : Set ℝ)) := by
      ext w; constructor
      · rintro ⟨hgt, hlt⟩
        refine ⟨(‖w‖, Complex.arg w), ⟨⟨hgt, hlt⟩, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I w⟩
      · rintro ⟨⟨r, θ⟩, ⟨⟨hgt, hlt⟩, -⟩, rfl⟩
        have hr0 : 0 ≤ r := (hr_ann_Ioo.1.trans hgt).le
        change r_ann < ‖(r : ℂ) * Complex.exp ((θ : ℂ) * I)‖ ∧ ‖(r : ℂ) * Complex.exp ((θ : ℂ) * I)‖ < 1
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact ⟨hgt, hlt⟩
    rw [hEq]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _
      ((Complex.continuous_ofReal.comp continuous_fst).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))).continuousOn
  refine ⟨hUout_open, r_ann, hr_ann_Ioo, hA_sub, hA_preconn, ?_⟩
  -- Ray connection into `A_out`!
  intro ρ_start ρ_end hρ β hβ_cont hβ_start hβ_end hβ_out w₀ hw₀
  let E_exit : Set ℝ := {ρ : ℝ | ρ ∈ Icc ρ_start ρ_end ∧ β ρ ∉ (W : Set M)}
  have hE_ne : E_exit.Nonempty := ⟨ρ_end, ⟨hρ.le, le_rfl⟩, hβ_end⟩
  have hE_bdd : BddBelow E_exit := ⟨ρ_start, fun _ h => h.1.1⟩
  let ρ_exit : ℝ := sInf E_exit
  have hρ_le_end : ρ_exit ≤ ρ_end := csInf_le hE_bdd ⟨⟨hρ.le, le_rfl⟩, hβ_end⟩
  have hρ_start_lt : ρ_start < ρ_exit := by
    have hnhd : β ⁻¹' (W : Set M) ∈ 𝓝[Icc ρ_start ρ_end] ρ_start :=
      hβ_cont.continuousWithinAt ⟨le_rfl, hρ.le⟩ (W.isOpen.mem_nhds hβ_start)
    rw [Metric.mem_nhdsWithin_iff] at hnhd
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hnhd
    have hle : min ρ_end (ρ_start + δ / 2) ≤ ρ_exit := le_csInf hE_ne fun ρ ⟨hρIcc, hρnot⟩ => by
      by_contra hlt; push Not at hlt
      have hdist : dist ρ ρ_start < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hρIcc.1)]
        linarith [lt_of_lt_of_le hlt (min_le_right _ _)]
      exact hρnot (hδ_sub ⟨hdist, hρIcc⟩)
    exact lt_of_lt_of_le (lt_min hρ (by linarith)) hle
  have hβ_inW : ∀ ρ ∈ Ico ρ_start ρ_exit, β ρ ∈ (W : Set M) := by
    intro ρ hρIco
    by_contra hnot
    exact not_lt_of_ge (csInf_le hE_bdd ⟨⟨hρIco.1, hρIco.2.le.trans hρ_le_end⟩, hnot⟩) hρIco.2
  have hβ_exit_notW : β ρ_exit ∉ (W : Set M) := by
    intro hmem
    have hnhd : β ⁻¹' (W : Set M) ∈ 𝓝[Icc ρ_start ρ_end] ρ_exit :=
      hβ_cont.continuousWithinAt ⟨hρ_start_lt.le, hρ_le_end⟩ (W.isOpen.mem_nhds hmem)
    rw [Metric.mem_nhdsWithin_iff] at hnhd
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hnhd
    obtain ⟨ρ, ⟨hρIcc, hρnot⟩, hρlt⟩ := Real.lt_sInf_add_pos hE_ne hδ_pos
    have hge : ρ_exit ≤ ρ := csInf_le hE_bdd ⟨hρIcc, hρnot⟩
    have hdist : dist ρ ρ_exit < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]; linarith
    exact hρnot (hδ_sub ⟨hdist, hρIcc⟩)
  -- The compact set `C_ann := F.symm '' closedBall 0 r_ann` is closed in `M` and misses `β ρ_exit ∉ W`,
  -- so for `ρ'` slightly `< ρ_exit`, `β ρ' ∉ C_ann`, i.e., `r_ann < ‖F (β ρ')‖ < 1`!
  let C_ann : Set M := (fun z : closedBall (0:ℂ) r_ann =>
    (F.symm ⟨z.1, mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp z.2).trans_lt hr_ann_Ioo.2)⟩).1) '' univ
  have hCann_comp : IsCompact C_ann := by
    let instCompBall : CompactSpace (closedBall (0:ℂ) r_ann) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact isCompact_univ.image (continuous_subtype_val.comp (F.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _)))
  have hCann_subW : C_ann ⊆ (W : Set M) := by
    rintro _ ⟨z, -, rfl⟩; exact (F.symm _).2
  have hβ_exit_notC : β ρ_exit ∉ C_ann := fun h => hβ_exit_notW (hCann_subW h)
  have hnhd_notC : β ⁻¹' C_annᶜ ∈ 𝓝[Icc ρ_start ρ_end] ρ_exit :=
    hβ_cont.continuousWithinAt ⟨hρ_start_lt.le, hρ_le_end⟩ (hCann_comp.isClosed.isOpen_compl.mem_nhds hβ_exit_notC)
  rw [Metric.mem_nhdsWithin_iff] at hnhd_notC
  obtain ⟨δc, hδc_pos, hδc_sub⟩ := hnhd_notC
  let ρ' : ℝ := max ρ_start (ρ_exit - δc / 2)
  have hρ'_ge : ρ_start ≤ ρ' := le_max_left _ _
  have hρ'_lt : ρ' < ρ_exit := max_lt hρ_start_lt (by linarith)
  have hρ'_notC : β ρ' ∉ C_ann := by
    have hdist : dist ρ' ρ_exit < δc := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hρ'_lt.le)]
      linarith [le_max_right ρ_start (ρ_exit - δc / 2)]
    exact hδc_sub ⟨hdist, ⟨hρ'_ge, hρ'_lt.le.trans hρ_le_end⟩⟩
  have hρ'_A : (F ⟨β ρ', hβ_inW ρ' ⟨hρ'_ge, hρ'_lt⟩⟩).1 ∈ A_out := by
    refine ⟨?_, mem_ball_zero_iff.mp (F ⟨β ρ', hβ_inW ρ' ⟨hρ'_ge, hρ'_lt⟩⟩).2⟩
    by_contra hle; push Not at hle
    apply hρ'_notC
    refine ⟨⟨(F ⟨β ρ', hβ_inW ρ' ⟨hρ'_ge, hρ'_lt⟩⟩).1, mem_closedBall_zero_iff.mpr hle⟩, mem_univ _, ?_⟩
    change (F.symm (F ⟨β ρ', hβ_inW ρ' ⟨hρ'_ge, hρ'_lt⟩⟩)).1 = β ρ'
    simp only [Homeomorph.symm_apply_apply]
  -- Path `(F ∘ β) '' [ρ_start, ρ']` joins `(F (β ρ_start)).1` to `(F (β ρ')).1 ∈ A_out` inside `U_out`!
  let γ_ray : ℝ → ℂ := fun ρ => if hρm : ρ ∈ Ico ρ_start ρ_exit then (F ⟨β ρ, hβ_inW ρ hρm⟩).1 else 0
  have hγ_cont : ContinuousOn γ_ray (Icc ρ_start ρ') := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hsubI : Icc ρ_start ρ' ⊆ Ico ρ_start ρ_exit := fun ρ h => ⟨h.1, h.2.trans_lt hρ'_lt⟩
    have hsubE : Icc ρ_start ρ' ⊆ Icc ρ_start ρ_end := fun ρ h => ⟨h.1, h.2.trans (hρ'_lt.le.trans hρ_le_end)⟩
    have h1 : Continuous (fun ρ : Icc ρ_start ρ' => (F ⟨β ρ.1, hβ_inW ρ.1 (hsubI ρ.2)⟩).1) :=
      continuous_subtype_val.comp (F.continuous.comp
        ((continuousOn_iff_continuous_domRestrict.mp (hβ_cont.mono hsubE)).subtype_mk _))
    refine h1.congr fun ρ => ?_
    change (F ⟨β ρ.1, _⟩).1 = if hρm : ρ.1 ∈ Ico ρ_start ρ_exit then (F ⟨β ρ.1, hβ_inW ρ.1 hρm⟩).1 else 0
    simp only [hsubI ρ.2, ↓reduceDIte]
  have hγ_sub : γ_ray '' Icc ρ_start ρ' ⊆ U_out := by
    rintro _ ⟨ρ, hρIcc, rfl⟩
    have hIco : ρ ∈ Ico ρ_start ρ_exit := ⟨hρIcc.1, hρIcc.2.trans_lt hρ'_lt⟩
    have hEq : γ_ray ρ = (F ⟨β ρ, hβ_inW ρ hIco⟩).1 := by dsimp [γ_ray]; simp only [hIco, ↓reduceDIte]
    rw [hEq]
    refine ⟨(F _).2, ?_⟩
    rw [hΨ_eq _ (F _).2]
    simp only [Subtype.coe_eta, Homeomorph.symm_apply_apply]
    exact hβ_out ρ ⟨hρIcc.1, hρIcc.2.trans (hρ'_lt.le.trans hρ_le_end)⟩
  have hstart_eq : γ_ray ρ_start = (F ⟨β ρ_start, hβ_start⟩).1 := by
    dsimp [γ_ray]; simp only [show ρ_start ∈ Ico ρ_start ρ_exit from ⟨le_rfl, hρ_start_lt⟩, ↓reduceDIte]
  have hmid_eq : γ_ray ρ' = (F ⟨β ρ', hβ_inW ρ' ⟨hρ'_ge, hρ'_lt⟩⟩).1 := by
    dsimp [γ_ray]; simp only [show ρ' ∈ Ico ρ_start ρ_exit from ⟨hρ'_ge, hρ'_lt⟩, ↓reduceDIte]
  have h1 : γ_ray ρ' ∈ connectedComponentIn U_out w₀ :=
    hA_preconn.subset_connectedComponentIn hw₀ hA_sub (hmid_eq ▸ hρ'_A)
  have h2 : γ_ray ρ_start ∈ connectedComponentIn U_out (γ_ray ρ') :=
    (isPreconnected_Icc.image γ_ray hγ_cont).subset_connectedComponentIn
      ⟨ρ', ⟨hρ'_ge, le_rfl⟩, rfl⟩ hγ_sub ⟨ρ_start, ⟨le_rfl, hρ'_ge⟩, rfl⟩
  rw [← hstart_eq, connectedComponentIn_eq h1]
  exact h2

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.otherHalf_slab_vertical_bound_from_ref
#print axioms TwoAxisHelicoid.otherHalf_closed_disk_interior_homeo_univ
#print axioms TwoAxisHelicoid.otherHalf_sheet_open_chart_and_pushoff
#print axioms TwoAxisHelicoid.otherHalf_outer_collar_connection
